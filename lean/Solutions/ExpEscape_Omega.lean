import Solutions.ExpEscape_Expansion
import Solutions.ExpEscape_Visits

/-! Lemma 5.3: for an escaping map, the orbit of almost every point accumulates at every point of
the closed singular orbit and at infinity.

The proof differs from the one in the paper, which estimates densities by averages over circles.
Let `Y` be the set of points whose orbit stays in a half-plane `re ≥ -X`. An orbit in `Y` stays
away from `0`. If it accumulates off the singular orbit, then `Y` has full measure as soon as its
starting point is a density point, which is impossible. Otherwise discs of a fixed size can be
pulled back along the orbit (`ExpEscape_Expansion`). Every such disc contains a smaller one that
`Y` does not meet, so the starting point is not a density point of `Y`. Hence `Y` is a null set. -/

open MeasureTheory Filter Topology Set Metric

namespace ExpEscape

/-- Within a fixed distance of every point there is a disc of radius `1/4` on which `z` or `f(z)`
is far to the left. -/
theorem exists_left_disc {lam : ℂ} (hlam : lam ≠ 0) (X : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ,
    ∃ c ∈ closedBall w R, ∀ u ∈ ball c (1 / 4), u.re < -X ∨ (expMap lam u).re < -X := by
  have hl : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set T := Real.log (2 * (|X| + 1) / ‖lam‖) with hT
  have hTX : |X| + 1 = ‖lam‖ * Real.exp T / 2 := by
    rw [hT, Real.exp_log (by positivity)]; field_simp
  refine ⟨max (|T + X + 1|) (2 * Real.pi) + 1, by
    have := le_max_left (|T + X + 1|) (2 * Real.pi)
    linarith [abs_nonneg (T + X + 1)], fun w => ?_⟩
  rcases le_or_gt w.re T with hw | hw
  · refine ⟨w - (|T + X + 1| : ℝ), ?_, fun u hu => Or.inl ?_⟩
    · rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_abs]
      linarith [le_max_left (|T + X + 1|) (2 * Real.pi)]
    · have h1 := (Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 hu).le
      rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, abs_le] at h1
      linarith [h1.2, le_abs_self (T + X + 1)]
  · set θ := Complex.arg (expMap lam w) with hθ
    refine ⟨w + (Real.pi - θ : ℝ) * Complex.I, ?_, fun u hu => Or.inr ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 := Complex.neg_pi_lt_arg (expMap lam w)
      have h2 := Complex.arg_le_pi (expMap lam w)
      have h3 : |Real.pi - θ| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith
      linarith [le_max_right (|T + X + 1|) (2 * Real.pi)]
    · set v := u - (w + (Real.pi - θ : ℝ) * Complex.I) with hv
      have hv4 : ‖v‖ < 1 / 4 := mem_ball_iff_norm.1 hu
      have h1 : expMap lam u = -(‖expMap lam w‖ : ℂ) * Complex.exp v := by
        have h2 : u = w + (Real.pi - θ : ℝ) * Complex.I + v := by rw [hv]; ring
        have h3 : expMap lam u = expMap lam w * Complex.exp (-(θ * Complex.I)) *
            Complex.exp (Real.pi * Complex.I) * Complex.exp v := by
          rw [h2, expMap, expMap, mul_assoc lam, mul_assoc lam, mul_assoc lam, ← Complex.exp_add,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        have h4 : expMap lam w * Complex.exp (-(θ * Complex.I)) = ‖expMap lam w‖ := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (expMap lam w)]
          rw [mul_assoc, ← Complex.exp_add, ← hθ, add_neg_cancel, Complex.exp_zero, mul_one]
        rw [h3, h4, Complex.exp_pi_mul_I]
        ring
      have h5 : 1 / 2 ≤ (Complex.exp v).re := by
        have h6 := (Complex.abs_re_le_norm _).trans
          (Complex.norm_exp_sub_one_le (by linarith : ‖v‖ ≤ 1))
        rw [Complex.sub_re, Complex.one_re, abs_le] at h6
        linarith [h6.1]
      have h7 : ‖expMap lam w‖ = ‖lam‖ * Real.exp w.re := by
        rw [expMap, norm_mul, Complex.norm_exp]
      have h8 : ‖lam‖ * Real.exp T < ‖expMap lam w‖ := by
        rw [h7]; gcongr
      rw [h1, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
      have h9 : 0 < ‖lam‖ * Real.exp T := by positivity
      have h10 : ‖expMap lam w‖ * (1 / 2) ≤ ‖expMap lam w‖ * (Complex.exp v).re := by gcongr
      linarith [le_abs_self X]

/-- A forward invariant set in a half-plane `re ≥ -X` has no density point whose orbit satisfies
the expansion estimate and is unbounded. -/
theorem no_density_point {lam : ℂ} (hlam : lam ≠ 0) {X : ℝ} {Y : Set ℂ}
    (hfY : ∀ y ∈ Y, expMap lam y ∈ Y) (hYX : ∀ y ∈ Y, -X ≤ y.re) {R : ℝ} (hR : 1 ≤ R)
    (hleft : ∀ w : ℂ, ∃ c ∈ closedBall w R, ∀ u ∈ ball c (1 / 4),
      u.re < -X ∨ (expMap lam u).re < -X) {w : ℂ}
    (hdens : ∀ (c : ℕ → ℂ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ k in atTop, w ∈ closedBall (c k) (2592 * R * δ k)) →
      Tendsto (fun k => volume (Y ∩ closedBall (c k) (δ k)) / volume (closedBall (c k) (δ k))) atTop
        (𝓝 1))
    {q : ℝ} {L : ℕ} (hq : 0 < q) (hL : 1 ≤ L)
    (hexp : ∀ k l : ℕ, q * (1 + k / L) ≤ ∏ t ∈ Finset.range k, ‖(expMap lam)^[l + t] w‖ / 2)
    (hlarge : ∀ A : ℝ, ∃ᶠ n in atTop, A ≤ ‖(expMap lam)^[n] w‖) : False := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set S := 2 * (R + 1) with hS
  have hS0 : 0 < S := by positivity
  have hit : ∀ (n : ℕ), ∀ y ∈ Y, (expMap lam)^[n] y ∈ Y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (hfY y hy)
  -- at a time `n` with `|f^n(w)|` large, `Y` misses a disc near `w` of comparable size
  have key : ∀ n : ℕ, max (2 * S / q) (2 * S) ≤ ‖(expMap lam)^[n] w‖ → ∃ (c : ℂ) (δ : ℝ), 0 < δ ∧
      δ * (q * (1 + n / L)) ≤ 1 ∧ w ∈ closedBall c (2592 * R * δ) ∧ Y ∩ closedBall c δ = ∅ := by
    intro n hn
    have hn1 := (le_max_left _ _).trans hn
    have hn2 := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hq] at hn1
    obtain ⟨g, hg, hgc, hgu⟩ := long_branch hlam (S := S) n w fun i hi => by
      obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
      rw [hj, Finset.prod_range_succ, show i + 1 + j = n by omega]
      have h1 : q ≤ ∏ t ∈ Finset.range j, ‖(expMap lam)^[i + 1 + t] w‖ / 2 := by
        refine le_trans ?_ (hexp j (i + 1))
        have : (0 : ℝ) ≤ j / L := by positivity
        nlinarith
      calc S ≤ q * (‖(expMap lam)^[n] w‖ / 2) := by linarith
        _ ≤ _ := by gcongr
    set a := (expMap lam)^[n] w with ha
    have haS : a ∈ ball a S := mem_ball_self hS0
    obtain ⟨hinj, hprod⟩ := branch_props (differentiable_iterate lam n) hg fun u hu => (hgu u hu).1
    have hne : ∀ u ∈ ball a S, deriv g u ≠ 0 := fun u hu h0 => by
      have := hprod u hu
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    set d := ‖deriv g a‖ with hd
    have hd0 : 0 < d := norm_pos_iff.2 (hne a haS)
    obtain ⟨hdist, hquarter⟩ := koebe_disc hS0 hg hinj (hne a haS)
    obtain ⟨c, hc, hcl⟩ := hleft a
    have hSR : S / 2 = R + 1 := by rw [hS]; ring
    have hcS : c ∈ closedBall a (S / 2) := closedBall_subset_closedBall (by linarith) hc
    have hhalf : closedBall a (S / 2) ⊆ ball a S := closedBall_subset_ball (by linarith)
    have hsub : ball c (1 / 4) ⊆ ball a S := by
      intro u hu
      rw [mem_closedBall_iff_norm] at hc
      rw [mem_ball_iff_norm] at hu ⊢
      have := norm_sub_le_norm_sub_add_norm_sub u c a
      linarith
    obtain ⟨-, hq2⟩ := koebe_disc (by norm_num : (0 : ℝ) < 1 / 4) (hg.mono hsub) (hinj.mono hsub)
      (hne c (hhalf hcS))
    refine ⟨g c, d / 216, by positivity, ?_, ?_, ?_⟩
    · -- the image of the disc lies in a disc about `w` of radius `S / ∏`
      obtain ⟨u, hu, hgu'⟩ := hquarter (show g a + (S * d / 8 : ℝ) ∈ ball (g a) (S * d / 4) from by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have : 0 < S * d := by positivity
        linarith)
      have h1 := (hgu u hu).2
      rw [hgu', hgc, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      have h2 : S * d / 8 * (q * (1 + n / L)) ≤ S := le_trans (by gcongr; exact hexp n 1) h1
      have h3 : S * (d / 8 * (q * (1 + n / L))) ≤ S * 1 := by linarith
      have h4 := le_of_mul_le_mul_left h3 hS0
      have h5 : 0 ≤ d * (q * (1 + n / L)) := by positivity
      linarith
    · have h1 := lipschitz_of_deriv isOpen_ball hhalf hg (convex_closedBall a _)
        (fun u hu => (hdist u hu).2) hcS (mem_closedBall_self (by positivity))
      rw [hgc] at h1
      rw [mem_closedBall_iff_norm, norm_sub_rev]
      rw [mem_closedBall_iff_norm] at hc
      calc ‖g c - w‖ ≤ 12 * d * ‖c - a‖ := h1
        _ ≤ 12 * d * R := by gcongr
        _ = 2592 * R * (d / 216) := by ring
    · refine eq_empty_of_forall_notMem fun y ⟨hyY, hy⟩ => ?_
      obtain ⟨u, hu, rfl⟩ := hq2 (show y ∈ ball (g c) (1 / 4 * ‖deriv g c‖ / 4) from by
        rw [mem_closedBall] at hy
        rw [mem_ball]
        have := (hdist c hcS).1
        linarith)
      have h1 := hit n _ hyY
      rw [(hgu u (hsub hu)).1] at h1
      rcases hcl u hu with h2 | h2
      · linarith [hYX u h1]
      · linarith [hYX _ (hfY u h1)]
  obtain ⟨m, hm, hmA⟩ := extraction_of_frequently_atTop (hlarge (max (2 * S / q) (2 * S)))
  choose c δ hδ0 hδ1 hw hempty using fun k => key (m k) (hmA k)
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδ0⟩
    have h1 : Tendsto (fun k => q * (1 + (m k : ℝ) / L)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 ((tendsto_natCast_atTop_atTop.comp
        hm.tendsto_atTop).atTop_div_const hL0)).const_mul_atTop hq
    refine squeeze_zero (fun k => (hδ0 k).le) (fun k => ?_) h1.inv_tendsto_atTop
    have h2 : 0 < q * (1 + (m k : ℝ) / L) := by positivity
    rw [Pi.inv_apply, ← one_div, le_div_iff₀ h2]
    exact hδ1 k
  have h1 := hdens c δ hδ (Eventually.of_forall hw)
  simp only [hempty, measure_empty, ENNReal.zero_div] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- The points whose orbit stays in a half-plane `re ≥ -X` form a null set. -/
theorem null_of_right {lam : ℂ} (h : Escaping lam) (X : ℝ) :
    volume {z : ℂ | ∀ n : ℕ, -X ≤ ((expMap lam)^[n] z).re} = 0 := by
  set Y := {z : ℂ | ∀ n : ℕ, -X ≤ ((expMap lam)^[n] z).re} with hY
  have hYcl : IsClosed Y := by
    rw [hY, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le continuous_const
      (Complex.continuous_re.comp (differentiable_iterate lam n).continuous)
  have hYm := hYcl.measurableSet
  have hYX : ∀ y ∈ Y, -X ≤ y.re := fun y hy => hy 0
  have hfY : ∀ y ∈ Y, expMap lam y ∈ Y := fun y hy n => by
    have := hy (n + 1)
    rwa [Function.iterate_succ_apply] at this
  have hit : ∀ (n : ℕ), ∀ y ∈ Y, (expMap lam)^[n] y ∈ Y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (hfY y hy)
  obtain ⟨R, hR, hleft⟩ := exists_left_disc h.1 X
  by_contra hY0
  have h1 := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hYm.compl
  have h2 := (ae_restrict_iff' hYm).1
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℂ) Y (2592 * R))
  have h2' : ∀ᵐ z : ℂ, z ∈ Y → ∀ (c : ℕ → ℂ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ k in atTop, z ∈ closedBall (c k) (2592 * R * δ k)) →
      Tendsto (fun k => volume (Y ∩ closedBall (c k) (δ k)) / volume (closedBall (c k) (δ k))) atTop
        (𝓝 1) := h2.mono fun x hx hxY c δ hδ hk => hx hxY c δ hδ hk
  have h3 : ∀ᵐ z : ℂ, ∀ i : ℕ, (expMap lam)^[i] z ∈ Y → ∀ (c : ℕ → ℂ) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ k in atTop, (expMap lam)^[i] z ∈ closedBall (c k) (2592 * R * δ k)) →
      Tendsto (fun k => volume (Y ∩ closedBall (c k) (δ k)) / volume (closedBall (c k) (δ k))) atTop
        (𝓝 1) := by
    rw [ae_all_iff]
    intro i
    exact (MeasureTheory.QuasiMeasurePreserving.iterate (expMap_quasiMeasurePreserving h.1) i).ae h2'
  obtain ⟨z, hzY, hz1, hz3⟩ : ∃ z ∈ Y, Tendsto (fun r => volume (Yᶜ ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 (Yᶜ.indicator 1 z)) ∧ ∀ i : ℕ,
      (expMap lam)^[i] z ∈ Y → ∀ (c : ℕ → ℂ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ k in atTop, (expMap lam)^[i] z ∈ closedBall (c k) (2592 * R * δ k)) →
      Tendsto (fun k => volume (Y ∩ closedBall (c k) (δ k)) / volume (closedBall (c k) (δ k))) atTop
        (𝓝 1) := by
    by_contra hcon
    refine hY0 (measure_mono_null ?_
      (ae_iff.1 (h1.and h3)))
    exact fun z hz h' => hcon ⟨z, hz, h'⟩
  rw [indicator_of_notMem (notMem_compl_iff.2 hzY)] at hz1
  have hcl : ∀ ζ : ℂ, ∀ m : ℕ → ℕ, StrictMono m →
      Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ) → ζ ∈ range (orb lam) := by
    intro ζ m hm hlim
    by_contra hζ
    have h4 := full_of_density_point h hYm hfY hz1 hζ hm hlim
    have h5 : ball (-(|X| + 2 : ℝ) : ℂ) 1 ⊆ Yᶜ := by
      intro u hu huY
      have h6 := (Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 hu).le
      rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, abs_le] at h6
      linarith [hYX u huY, h6.2, le_abs_self X]
    exact (measure_ball_pos volume _ one_pos).ne' (measure_mono_null h5 h4)
  have hη : ∀ n, 1 ≤ n → ‖lam‖ * Real.exp (-X) ≤ ‖(expMap lam)^[n] z‖ := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply', expMap, norm_mul, Complex.norm_exp]
    gcongr
    exact hzY n
  obtain ⟨q, L, i₀, hq, hL, hexp⟩ := orbit_expansion h
    (mul_pos (norm_pos_iff.2 h.1) (Real.exp_pos _)) hη hcl
  refine no_density_point h.1 hfY hYX hR hleft (w := (expMap lam)^[i₀] z)
    (hz3 i₀ (hit i₀ z hzY)) hq hL (fun k l => ?_) fun A => ?_
  · have h4 := hexp k (l + i₀) (by omega)
    refine h4.trans (le_of_eq (Finset.prod_congr rfl fun t _ => ?_))
    rw [← Function.iterate_add_apply]
    congr 3
    ring
  · have h4 := frequently_large h hcl A
    rw [frequently_atTop] at h4 ⊢
    intro N
    obtain ⟨n, hn, hA⟩ := h4 (N + i₀)
    refine ⟨n - i₀, by omega, ?_⟩
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- Lemma 5.3. -/
theorem lemma_5_3 (lam : ℂ) (h : Escaping lam) :
    ∀ᵐ z : ℂ, ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} ⊆
      omegaSet (expMap lam) z := by
  have h1 : ∀ᵐ z : ℂ, ∀ X m : ℕ, ¬ ∀ n : ℕ, -(X : ℝ) ≤ ((expMap lam)^[n] ((expMap lam)^[m] z)).re := by
    rw [ae_all_iff]
    intro X
    rw [ae_all_iff]
    intro m
    exact (MeasureTheory.QuasiMeasurePreserving.iterate (expMap_quasiMeasurePreserving h.1) m).ae
      (measure_eq_zero_iff_ae_notMem.1 (null_of_right h X))
  filter_upwards [h1] with z hz
  have hfar : ∀ X : ℝ, ∃ᶠ n in atTop, ((expMap lam)^[n] z).re < -X := by
    intro X
    rw [frequently_atTop]
    intro m
    obtain ⟨X', hX'⟩ := exists_nat_ge X
    have h2 := hz X' m
    push Not at h2
    obtain ⟨n, hn⟩ := h2
    rw [← Function.iterate_add_apply] at hn
    exact ⟨n + m, by omega, by linarith⟩
  -- `0` is an accumulation point
  have hzero : MapClusterPt (0 : ℂ) atTop fun n : ℕ => (expMap lam)^[n] z := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    have hl : 0 < ‖lam‖ := norm_pos_iff.2 h.1
    have h2 := hfar (-Real.log (ε / ‖lam‖))
    rw [frequently_atTop] at h2 ⊢
    intro m
    obtain ⟨n, hn, hnr⟩ := h2 m
    refine ⟨n + 1, by omega, hεs ?_⟩
    rw [neg_neg, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hl] at hnr
    rw [mem_ball_zero_iff, Function.iterate_succ_apply', expMap, norm_mul, Complex.norm_exp]
    linarith
  -- hence so is every point of the singular orbit
  have horb : ∀ i, MapClusterPt (orb lam i) atTop fun n : ℕ => (expMap lam)^[n] z := by
    intro i
    have h2 := hzero.continuousAt_comp (differentiable_iterate lam i).continuous.continuousAt
    have h3 : ((expMap lam)^[i] ∘ fun n : ℕ => (expMap lam)^[n] z) =
        (fun n : ℕ => (expMap lam)^[n] z) ∘ fun n => i + n := by
      ext n
      simp only [Function.comp_apply, ← Function.iterate_add_apply]
    rw [h3] at h2
    exact h2.of_comp (tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id)
  have hclosed : IsClosed (omegaSet (expMap lam) z) := isClosed_setOfPred_clusterPt
  have horb' : ∀ i, ((orb lam i : ℂ) : OnePoint ℂ) ∈ omegaSet (expMap lam) z := fun i =>
    (horb i).continuousAt_comp OnePoint.continuous_coe.continuousAt
  refine union_subset ?_ (singleton_subset_iff.2 ?_)
  · rw [image_subset_iff]
    exact closure_minimal (range_subset_iff.2 horb') (hclosed.preimage OnePoint.continuous_coe)
  · refine hclosed.mem_of_tendsto (f := fun i => ((orb lam i : ℂ) : OnePoint ℂ)) (b := atTop) ?_
      (Eventually.of_forall horb')
    have h2 : Tendsto (orb lam) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1 h.2
    exact OnePoint.tendsto_coe_infty.comp h2

end ExpEscape
