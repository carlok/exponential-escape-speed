import Solutions.ExpEscape_Boxes

/-! The long passage near the singular orbit.

If `re z` is very negative, then `f(z)` is close to `0`, and the orbit of `z` follows the singular
orbit for a long time. We write `f^(n+1)(z) = s_n + exp(T(z))`, where `T` is almost a translation. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- `b_n = log |s_1| + … + log |s_n|`, which is `log |(f^n)'(0)|`. -/
noncomputable def bsum (lam : ℂ) (n : ℕ) : ℝ := ∑ l ∈ Finset.range n, Real.log ‖orb lam (l + 1)‖

theorem bsum_succ (lam : ℂ) (n : ℕ) :
    bsum lam (n + 1) = bsum lam n + Real.log ‖orb lam (n + 1)‖ := by
  unfold bsum; rw [Finset.sum_range_succ]

theorem orb_succ (lam : ℂ) (n : ℕ) : orb lam (n + 1) = lam * Complex.exp (orb lam n) := by
  unfold orb; rw [Function.iterate_succ_apply']; rfl

theorem orb_succ_ne_zero {lam : ℂ} (h : lam ≠ 0) (n : ℕ) : orb lam (n + 1) ≠ 0 := by
  rw [orb_succ]; exact mul_ne_zero h (Complex.exp_ne_zero _)

/-- The partial sums of a positive sequence that finally at least doubles are comparable to their last
term. -/
theorem sum_le_last {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {N : ℕ} (h : ∀ n, N ≤ n → 2 * x n ≤ x (n + 1)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), x j ≤ K * x n := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ n ≤ N, (∑ j ∈ Finset.range (n + 1), x j) / x n ≤ K := by
    obtain ⟨K, hK⟩ := ((Finset.range (N + 1)).image
      fun n => (∑ j ∈ Finset.range (n + 1), x j) / x n).exists_le
    exact ⟨K, fun n hn => hK _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))⟩
  have hsmall : ∀ n ≤ N, ∑ j ∈ Finset.range (n + 1), x j ≤ max K 2 * x n := by
    intro n hn
    rw [← div_le_iff₀ (hx n)]
    exact (hK n hn).trans (le_max_left _ _)
  refine ⟨max K 2, le_trans (by norm_num) (le_max_right _ _), fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact hsmall n hn
  · induction n, hn using Nat.le_induction with
    | base => exact hsmall N le_rfl
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have h2 := h n hn
      have h3 : (2 : ℝ) ≤ max K 2 := le_max_right _ _
      have h4 := hx n
      have h5 := hx (n + 1)
      have h6 : max K 2 * (2 * x n) ≤ max K 2 * x (n + 1) := by gcongr
      have h7 : 2 * x (n + 1) ≤ max K 2 * x (n + 1) := by gcongr
      linarith only [ih, h6, h7]

/-- The sums of `e^{b_j}` are comparable to their last term. -/
theorem exists_bsum_geometric {lam : ℂ} (h : Escaping lam) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), Real.exp (bsum lam j)
      ≤ K * Real.exp (bsum lam n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.2.eventually_ge_atTop 2)
  refine sum_le_last (N := N) (fun n => Real.exp_pos _) fun n hn => ?_
  have h2 : 2 ≤ ‖orb lam (n + 1)‖ := hN (n + 1) (by omega)
  rw [bsum_succ, Real.exp_add, Real.exp_log (zero_lt_two.trans_le h2), mul_comm]
  have := Real.exp_pos (bsum lam n)
  gcongr

set_option maxHeartbeats 1000000 in
/-- The logarithmic form of the passage. Here `D` bounds `|f(z)|` on the half-plane `re z < t`. -/
theorem passage_log {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (n : ℕ)
    (hsmall : 6 * ∑ j ∈ Finset.range n, ‖lam‖ * Real.exp (t + bsum lam j) ≤ 1) :
    ∃ (T : ℂ → ℂ) (c : ℂ), c.re = Real.log ‖lam‖ + bsum lam n ∧
      DifferentiableOn ℂ T {z | z.re < t} ∧
      (∀ z : ℂ, z.re < t → (expMap lam)^[n + 1] z = orb lam n + Complex.exp (T z) ∧
        ‖T z - (z + c)‖ ≤ 3 * ∑ j ∈ Finset.range n, ‖lam‖ * Real.exp (t + bsum lam j) ∧
        ∀ i < n, ‖(expMap lam)^[i + 1] z - orb lam i‖ ≤ 2 * (‖lam‖ * Real.exp (t + bsum lam i))) := by
  induction n with
  | zero =>
    refine ⟨fun z => z + Complex.log lam, Complex.log lam, by simp [bsum, Complex.log_re],
      by fun_prop, fun z _ => ⟨?_, by simp, by simp⟩⟩
    simp only [zero_add, Function.iterate_one]
    rw [Complex.exp_add, Complex.exp_log hlam]
    simp [expMap, orb, mul_comm]
  | succ n ih =>
    have hterm : 0 ≤ ‖lam‖ * Real.exp (t + bsum lam n) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    rw [Finset.sum_range_succ] at hsmall
    obtain ⟨T, c, hc, hT, hall⟩ := ih (by linarith only [hsmall, hterm])
    set W := ∑ j ∈ Finset.range n, ‖lam‖ * Real.exp (t + bsum lam j) with hW
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    set Dn := ‖lam‖ * Real.exp (t + bsum lam n) with hDn
    -- the difference `d = f^(n+1)(z) - s_n = exp (T z)`
    have hd : ∀ z : ℂ, z.re < t → ‖Complex.exp (T z)‖ ≤ 2 * Dn := by
      intro z hz
      obtain ⟨_, h2, _⟩ := hall z hz
      rw [Complex.norm_exp]
      have h3 : (T z).re ≤ t + bsum lam n + Real.log ‖lam‖ + 1 / 2 := by
        have h4 := (Complex.re_le_norm (T z - (z + c))).trans h2
        rw [Complex.sub_re, Complex.add_re, hc] at h4
        linarith only [hterm, hsmall, hz, h4]
      calc Real.exp (T z).re ≤ Real.exp (t + bsum lam n + Real.log ‖lam‖ + 1 / 2) := Real.exp_le_exp.2 h3
        _ = Dn * Real.exp (1 / 2) := by
            rw [Real.exp_add, Real.exp_add _ (Real.log ‖lam‖), Real.exp_log (norm_pos_iff.2 hlam)]
            ring
        _ ≤ Dn * 2 := by
            gcongr
            have h5 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_nat_mul]
              norm_num
              linarith only [Real.exp_one_lt_three]
            exact le_of_sq_le_sq h5 (by norm_num)
        _ = 2 * Dn := by ring
    have hd3 : 2 * Dn ≤ 1 / 3 := by linarith only [hW0, hsmall]
    -- the quotient `E d = (e^d - 1) / d`
    set E : ℂ → ℂ := fun z => (Complex.exp (Complex.exp (T z)) - 1) / Complex.exp (T z) with hE
    have hE1 : ∀ z : ℂ, z.re < t → ‖E z - 1‖ ≤ 2 * Dn := by
      intro z hz
      have h1 := hd z hz
      have hne : Complex.exp (T z) ≠ 0 := Complex.exp_ne_zero _
      have h2 : E z - 1 = (Complex.exp (Complex.exp (T z)) - 1 - Complex.exp (T z)) / Complex.exp (T z) := by
        simp only [hE]; field_simp
      rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
      have h3 := Complex.norm_exp_sub_one_sub_id_le (x := Complex.exp (T z)) (by linarith only [hW0, hsmall, h1])
      rw [sq] at h3
      linarith only [h3, mul_le_mul_of_nonneg_right h1 (norm_nonneg (Complex.exp (T z)))]
    have hEslit : ∀ z : ℂ, z.re < t → E z ∈ Complex.slitPlane := by
      intro z hz
      refine Complex.mem_slitPlane_of_norm_lt_one (z := E z - 1) ?_ |> fun h => by simpa using h
      linarith only [hE1 z hz, hW0, hsmall, hz]
    have hElog : ∀ z : ℂ, z.re < t → ‖Complex.log (E z)‖ ≤ 3 * Dn := by
      intro z hz
      have h1 := Complex.norm_log_one_add_half_le_self (z := E z - 1) (by linarith only [hE1 z hz, hW0, hsmall, hz])
      rw [add_sub_cancel] at h1
      linarith only [hE1 z hz, h1, hz]
    have hs := orb_succ_ne_zero hlam n
    refine ⟨fun z => T z + Complex.log (orb lam (n + 1)) + Complex.log (E z),
      c + Complex.log (orb lam (n + 1)), ?_, ?_, ?_⟩
    · rw [Complex.add_re, hc, Complex.log_re, bsum_succ]; ring
    · have hET : DifferentiableOn ℂ E {z | z.re < t} :=
        (hT.cexp.cexp.sub_const 1).div hT.cexp fun z _ => Complex.exp_ne_zero _
      exact (hT.add_const _).add (hET.clog hEslit)
    · intro z hz
      obtain ⟨h1, h2, h3⟩ := hall z hz
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1]
        have hEne : E z ≠ 0 := Complex.slitPlane_ne_zero (hEslit z hz)
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hs, Complex.exp_log hEne]
        have h4 : Complex.exp (T z) * E z = Complex.exp (Complex.exp (T z)) - 1 := by
          simp only [hE]; field_simp
        calc expMap lam (orb lam n + Complex.exp (T z))
            = lam * Complex.exp (orb lam n) * Complex.exp (Complex.exp (T z)) := by
              unfold expMap; rw [Complex.exp_add]; ring
          _ = orb lam (n + 1) * (1 + Complex.exp (T z) * E z) := by rw [h4, ← orb_succ]; ring
          _ = _ := by ring
      · rw [Finset.sum_range_succ]
        have h4 : T z + Complex.log (orb lam (n + 1)) + Complex.log (E z)
            - (z + (c + Complex.log (orb lam (n + 1)))) = (T z - (z + c)) + Complex.log (E z) := by ring
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        linarith only [hElog z hz, h2, hz]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h3 i hi
        · rw [h1, add_sub_cancel_left]; exact hd z hz

set_option maxHeartbeats 1000000 in
/-- **Landing.** A box far to the left is mapped by `f^(m+2)` almost like a box by `ζ ↦ s_(m+1) + e^ζ`,
and before that its points follow the singular orbit. -/
theorem landing_box {lam : ℂ} (h : Escaping lam) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (m : ℕ) (a : ℂ) (B : Set ℂ) (p : ℝ), MeasurableSet B → 0 ≤ p → p ≤ 1 →
      C * Real.exp (a.re + bsum lam m) ≤ 1 / 2 →
      (∀ a' : ℂ, a'.re = a.re + (Real.log ‖lam‖ + bsum lam (m + 1)) →
        volume (pbox a' ∩ {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B}) ≤ ENNReal.ofReal (2 * Real.pi * p)) →
      volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B})
          ≤ ENNReal.ofReal (2 * Real.pi * (p + 6 * (C * Real.exp (a.re + bsum lam m)))) ∧
      ∀ z ∈ pbox a, ∀ i ≤ m, ‖(expMap lam)^[i + 1] z - orb lam i‖
        ≤ C * Real.exp (a.re + bsum lam m) := by
  obtain ⟨K, hK1, hK⟩ := exists_bsum_geometric h
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  refine ⟨max 1 (6 * ‖lam‖ * Real.exp 3 * K), le_max_left _ _, fun m a B p hB hp0 hp1 hsmall hland => ?_⟩
  set δ := max 1 (6 * ‖lam‖ * Real.exp 3 * K) * Real.exp (a.re + bsum lam m) with hδ
  have hδ0 : 0 < δ := by positivity
  set t := a.re + 3 with ht
  have hsum : 6 * ∑ j ∈ Finset.range (m + 1), ‖lam‖ * Real.exp (t + bsum lam j) ≤ δ := by
    have h1 : ∀ j, ‖lam‖ * Real.exp (t + bsum lam j)
        = ‖lam‖ * Real.exp 3 * Real.exp a.re * Real.exp (bsum lam j) := by
      intro j; rw [ht, Real.exp_add, Real.exp_add]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    calc 6 * (‖lam‖ * Real.exp 3 * Real.exp a.re * ∑ j ∈ Finset.range (m + 1), Real.exp (bsum lam j))
        ≤ 6 * (‖lam‖ * Real.exp 3 * Real.exp a.re * (K * Real.exp (bsum lam m))) := by
          gcongr; exact hK m
      _ = 6 * ‖lam‖ * Real.exp 3 * K * Real.exp (a.re + bsum lam m) := by rw [Real.exp_add]; ring
      _ ≤ δ := by rw [hδ]; gcongr; exact le_max_right _ _
  obtain ⟨T, c, hc, hT, hall⟩ := passage_log h.1 (t := t) (m + 1) (hsum.trans (by linarith only [hsmall, hδ0]))
  have hbox : ∀ z ∈ pbox a, z.re < a.re + 2 := fun z hz => by linarith only [hz.2.1, hsmall, hδ0]
  -- `T` is a translation up to a function with small derivative
  set e : ℂ → ℂ := fun z => T z - (z + c) with he
  have hopen : IsOpen {z : ℂ | z.re < t} := isOpen_lt Complex.continuous_re continuous_const
  have heδ : ∀ z : ℂ, z.re < t → ‖e z‖ ≤ δ / 2 := fun z hz => by linarith only [(hall z hz).2.1, hsum, hz]
  have hed : DifferentiableOn ℂ e {z | z.re < t} := hT.sub (by fun_prop)
  have hder : ∀ z : ℂ, z.re < a.re + 2 → ‖deriv e z‖ ≤ δ / 2 := by
    intro z hz
    have hsub : closedBall z 1 ⊆ {z : ℂ | z.re < t} := by
      intro w hw
      have h1 := (Complex.re_le_norm (w - z)).trans (mem_closedBall_iff_norm.1 hw)
      rw [Complex.sub_re] at h1
      change w.re < t
      linarith only [hz, h1]
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := e) (c := z) one_pos
      ((hed.mono (by rwa [closure_ball z one_ne_zero])).diffContOnCl)
      fun w hw => heδ w (hsub (sphere_subset_closedBall hw))
    simpa using h1
  have hdiffAt : ∀ z : ℂ, z.re < a.re + 2 → DifferentiableAt ℂ e z := fun z hz =>
    hed.differentiableAt (hopen.mem_nhds (by change z.re < t; linarith only [hsmall, hδ0, hz]))
  have hTe : T = fun z => (z + c) + e z := by funext z; simp [he]
  have hTd : ∀ z : ℂ, z.re < a.re + 2 → HasDerivAt T (1 + deriv e z) z := by
    intro z hz
    rw [hTe]
    exact ((hasDerivAt_id z).add_const c).add (hdiffAt z hz).hasDerivAt
  have hinj : InjOn T (pbox a) := by
    intro z hz w hw hzw
    have h1 : ‖e z - e w‖ ≤ δ / 2 * ‖z - w‖ :=
      (convex_halfSpace_re_lt (a.re + 2)).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => hdiffAt x hx) (fun x hx => hder x hx) (hbox w hw) (hbox z hz)
    have h2 : z - w = -(e z - e w) := by
      rw [hTe] at hzw
      have h3 : z + c + e z = w + c + e w := hzw
      linear_combination h3
    have h4 : ‖z - w‖ ≤ δ / 2 * ‖z - w‖ := by
      calc ‖z - w‖ = ‖e z - e w‖ := by rw [h2, norm_neg]
        _ ≤ _ := h1
    have h5 : ‖z - w‖ = 0 := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hsmall, hδ0] : δ / 2 ≤ 1 / 2) (norm_nonneg (z - w))
      linarith only [h4, this, norm_nonneg (z - w)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  have hfm : Measurable ((expMap lam)^[m + 2]) := by
    have : Measurable (expMap lam) := by unfold expMap; fun_prop
    exact this.iterate _
  set S : Set ℂ := pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B} with hS
  have hSm : MeasurableSet S := (measurableSet_pbox a).inter (hfm hB)
  refine ⟨?_, fun z hz i hi => ?_⟩
  swap
  · refine ((hall z (by linarith only [hbox z hz, hsmall, hδ0])).2.2 i (by omega)).trans ?_
    have h1 := Finset.single_le_sum (f := fun j => ‖lam‖ * Real.exp (t + bsum lam j))
      (fun j _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : 0 ≤ ‖lam‖ * Real.exp (t + bsum lam i) := (mul_pos hlam0 (Real.exp_pos _)).le
    linarith only [hδ0, hsum, h1]
  -- the image of `S` under `T`
  set a' : ℂ := a + c with ha'
  set Z : Set ℂ := {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B} with hZ
  set G : Set ℂ := {z : ℂ | z.re ∈ Icc (a'.re - δ / 2) (a'.re + 1 + δ / 2) ∧
    z.im ∈ Icc (a'.im - δ / 2) (a'.im + 2 * Real.pi + δ / 2)} with hG
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have himage : T '' S ⊆ G ∩ Z := by
    rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
    have h1 := heδ z (by linarith only [hbox z hz, hsmall, hδ0])
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (e z)).trans h1)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm (e z)).trans h1)
    have h4 : T z = z + c + e z := by rw [hTe]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h4, ha']; simp only [Complex.add_re, mem_Icc]
      constructor <;> linarith [hz.1, hz.2.1]
    · rw [h4, ha']; simp only [Complex.add_im, mem_Icc]
      constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    · change orb lam (m + 1) + Complex.exp (T z) ∈ B
      rw [← (hall z (by linarith only [hbox z hz, hsmall, hδ0])).1]
      exact hzB
  have hpG : pbox a' ⊆ G := by
    rintro z ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith only [hδ0, h1], by linarith only [hδ0, h2]⟩, by linarith only [hδ0, h3], by linarith only [hδ0, h4]⟩
  have hvolG : volume (G \ pbox a') ≤ ENNReal.ofReal (9 * δ) := by
    rw [measure_sdiff hpG (measurableSet_pbox a').nullMeasurableSet
      (by rw [volume_pbox]; exact ENNReal.ofReal_ne_top), volume_pbox, hG, volume_rect,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith only [hsmall, hδ0]),
      ← ENNReal.ofReal_sub _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [mul_le_mul_of_nonneg_left hpi2.le hδ0.le,
      mul_le_mul_of_nonneg_left (by exact hsmall : δ ≤ 1 / 2) hδ0.le, hδ0]
  have hvolT : volume (T '' S) ≤ ENNReal.ofReal (2 * Real.pi * p + 9 * δ) := by
    calc volume (T '' S) ≤ volume (G ∩ Z) := measure_mono himage
      _ ≤ volume ((pbox a' ∩ Z) ∪ (G \ pbox a')) := by
          refine measure_mono ?_
          rintro z ⟨h1, h2⟩
          by_cases h3 : z ∈ pbox a'
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr ⟨h1, h3⟩
      _ ≤ volume (pbox a' ∩ Z) + volume (G \ pbox a') := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.pi * p) + ENNReal.ofReal (9 * δ) :=
          add_le_add (hland a' (by rw [ha', Complex.add_re, hc])) hvolG
      _ = _ := (ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hp0) (by positivity)).symm
  -- change of variables
  have hcv : ENNReal.ofReal (1 - δ) * volume S ≤ volume (T '' S) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hSm
      (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (1 + deriv e z)).restrictScalars ℝ)
      (fun z hz => ((hTd z (hbox z hz.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      (hinj.mono inter_subset_left), ← setLIntegral_const]
    refine setLIntegral_mono' hSm fun z hz => ENNReal.ofReal_le_ofReal ?_
    rw [det_deriv, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have h1 := hder z (hbox z hz.1)
    have h2 : 1 - δ / 2 ≤ ‖1 + deriv e z‖ := by
      have h3 := norm_sub_norm_le (1 : ℂ) (-deriv e z)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h3
      linarith only [h1, h3]
    nlinarith only [mul_self_le_mul_self (by linarith only [hsmall, hδ0] : 0 ≤ 1 - δ / 2) h2, sq_nonneg δ]
  have hSfin : volume S ≠ ∞ := ne_top_of_le_ne_top (by rw [volume_pbox]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_left : volume S ≤ volume (pbox a))
  have hreal : (1 - δ) * (volume S).toReal ≤ 2 * Real.pi * p + 9 * δ := by
    have h1 := hcv.trans hvolT
    rw [← ENNReal.ofReal_toReal hSfin, ← ENNReal.ofReal_mul (by linarith only [hsmall, hδ0])] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ((add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hp0) (mul_pos Nat.ofNat_pos hδ0)).le)).1 h1
  rw [← ENNReal.ofReal_toReal hSfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi3 := Real.pi_gt_three
  have h1 : 2 * Real.pi * p + 9 * δ ≤ (1 - δ) * (2 * Real.pi * (p + 6 * δ)) := by
    have h2 : 2 * Real.pi * p ≤ 6.3 := by
      linarith only [hpi2, mul_le_mul_of_nonneg_left (by exact hp1 : p ≤ 1) hpi.le]
    have h3 : 0 ≤ (1 / 2 - δ) * δ := mul_nonneg (sub_nonneg.2 hsmall) hδ0.le
    have h4 : 2 * Real.pi * p * δ ≤ 6.3 * δ := by gcongr
    have h5 : 36 * (δ - δ ^ 2) ≤ 12 * Real.pi * (δ - δ ^ 2) := by
      have : 0 ≤ δ - δ ^ 2 := by linarith only [h3, hδ0]
      linarith only [mul_le_mul_of_nonneg_right hpi3.le this]
    linarith only [h3, h4, h5, hδ0]
  have h2 : 0 < 1 - δ := by linarith only [hsmall, hpi2, hpi3]
  exact le_of_mul_le_mul_left (hreal.trans h1) h2

end ExpEscape
