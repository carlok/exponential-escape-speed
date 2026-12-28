import Solutions.ExpEscape_Visits
import Solutions.ExpEscape_Shift

/-! Two tools for the recurrent case.

* If a forward invariant set `X` has a density point whose orbit is often far to the left, then `X` fills
  almost the whole of a disc of fixed radius about these points of the orbit.
* There is a compact set `B`, disjoint from the singular orbit, that catches most of the points
  `f(e^ζ)` for `0 ≤ re ζ ≤ U`. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- If a disc of radius `R` about `f^m(z)` avoids the singular orbit, then `f^m` expands at `z` by a
factor of at least a multiple of `R`. -/
theorem le_deriv_of_disc {lam z : ℂ} {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (hdisj : ∀ n, orb lam n ∉ ball ((expMap lam)^[m] z) R) :
    R ≤ 8 * Real.pi * ‖deriv ((expMap lam)^[m]) z‖ := by
  set c := (expMap lam)^[m] z with hc
  obtain ⟨g, hg, hgc, hinv⟩ := exists_branch hdisj m (mem_ball_self hR) hc.symm
  obtain ⟨hinj, hder⟩ := branch_props (differentiable_iterate lam m) hg hinv
  have h1 := hder c (mem_ball_self hR)
  rw [hgc] at h1
  have hne : deriv g c ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h2 : ‖deriv ((expMap lam)^[m]) z‖ * ‖deriv g c‖ = 1 := by rw [← norm_mul, h1, norm_one]
  have h3 := (koebe_disc hR hg hinj hne).2
  rw [hgc] at h3
  have hg0 : 0 < ‖deriv g c‖ := norm_pos_iff.2 hne
  have h4 : R * ‖deriv g c‖ / 4 ≤ 2 * Real.pi := by
    by_contra hcon
    push Not at hcon
    have h5 : z + 2 * Real.pi * Complex.I ∈ ball z (R * ‖deriv g c‖ / 4) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      simpa [abs_of_pos Real.pi_pos] using hcon
    obtain ⟨u, hu, hu2⟩ := h3 h5
    have h6 := hinv u hu
    rw [hu2, iterate_add_period lam hm, ← hc] at h6
    rw [← h6, hgc] at hu2
    have h7 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -hu2
    exact Complex.two_pi_I_ne_zero h7
  have h8 : R * ‖deriv g c‖ ≤ 8 * Real.pi * (‖deriv ((expMap lam)^[m]) z‖ * ‖deriv g c‖) := by
    rw [h2]; linarith only [h4]
  rw [← mul_assoc] at h8
  exact le_of_mul_le_mul_right h8 hg0

/-- Near a density point of a forward invariant set `X`: discs of fixed radius about the points
`f^(m k)(z)` are almost filled by `X`. -/
theorem tendsto_volume_compl {lam z : ℂ} {X : Set ℂ} (hX : MeasurableSet X)
    (hfX : ∀ x ∈ X, expMap lam x ∈ X)
    (hz : Tendsto (fun r => volume (Xᶜ ∩ closedBall z r) / volume (closedBall z r)) (𝓝[>] 0)
      (𝓝 0)) {R : ℝ} (hR : 0 < R) {m : ℕ → ℕ}
    (hdisj : ∀ᶠ k in atTop, ∀ n, orb lam n ∉ ball ((expMap lam)^[m k] z) (2 * R))
    (hd : Tendsto (fun k => ‖deriv ((expMap lam)^[m k]) z‖) atTop atTop) :
    Tendsto (fun k => volume (Xᶜ ∩ closedBall ((expMap lam)^[m k] z) R)) atTop (𝓝 0) := by
  have hit : ∀ (n : ℕ), ∀ x ∈ X, (expMap lam)^[n] x ∈ X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (hfX x hx)
  set C' := 12 * R with hC'
  have hC'0 : 0 < C' := mul_pos Nat.ofNat_pos hR
  set d : ℕ → ℝ := fun k => ‖deriv ((expMap lam)^[m k]) z‖ with hddef
  have hρ : Tendsto (fun k => C' / d k) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hd.const_div_atTop C', ?_⟩
    filter_upwards [hd.eventually_gt_atTop 0] with k hk
    exact div_pos hC'0 hk
  set K : ℝ≥0∞ := ENNReal.ofReal ((27 / 4 * C') ^ 2) * NNReal.pi with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hlim := ENNReal.Tendsto.const_mul (hz.comp hρ) (Or.inr hKtop)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hdisj, hd.eventually_gt_atTop 0] with k hk hdk
  set F := (expMap lam)^[m k] with hF
  have hFd : Differentiable ℂ F := differentiable_iterate lam (m k)
  set ρ := C' / d k with hρdef
  have hρ0 : 0 < ρ := div_pos hC'0 hdk
  set T := Xᶜ ∩ closedBall z ρ ∩ {y | ‖deriv F y‖ ≤ 27 / 4 * d k} with hT
  have hcont : Continuous fun y => ‖deriv F y‖ := (hFd.contDiff.continuous_deriv le_top).norm
  have hTm : MeasurableSet T := (hX.compl.inter measurableSet_closedBall).inter
    (isClosed_le hcont continuous_const).measurableSet
  have hsub : Xᶜ ∩ closedBall (F z) R ⊆ F '' T := by
    rintro u ⟨huX, hu⟩
    obtain ⟨y, hy, h3, h4, h5⟩ := branch_step (R := 2 * R) (mul_pos Nat.ofNat_pos hR) hk (b := u)
      (by rwa [mul_div_cancel_left₀ _ (two_ne_zero)]) (v := z) rfl
    refine ⟨y, ⟨⟨fun hyX => huX (hy ▸ hit (m k) y hyX), ?_⟩, ?_⟩, hy⟩
    · rw [mem_closedBall_iff_norm, hρdef, le_div_iff₀ hdk]
      calc ‖y - z‖ * d k ≤ 6 * (2 * R) := h3
        _ = C' := by rw [hC']; ring
    · change ‖deriv F y‖ ≤ 27 / 4 * d k
      linarith only [h5]
  have hvol : volume (closedBall z ρ) = ENNReal.ofReal (ρ ^ 2) * NNReal.pi := by
    rw [Complex.volume_closedBall, ENNReal.ofReal_pow hρ0.le]
  have hv0 : volume (closedBall z ρ) ≠ 0 := (measure_closedBall_pos volume z hρ0).ne'
  have hvt : volume (closedBall z ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  calc volume (Xᶜ ∩ closedBall (F z) R) ≤ volume (F '' T) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((27 / 4 * d k) ^ 2) * volume T := volume_image_le hFd hTm fun y hy => hy.2
    _ ≤ ENNReal.ofReal ((27 / 4 * d k) ^ 2) * volume (Xᶜ ∩ closedBall z ρ) := by
        gcongr; exact inter_subset_left
    _ = ENNReal.ofReal ((27 / 4 * d k) ^ 2) * (volume (closedBall z ρ) *
          (volume (Xᶜ ∩ closedBall z ρ) / volume (closedBall z ρ))) := by
        rw [ENNReal.mul_div_cancel hv0 hvt]
    _ = K * (volume (Xᶜ ∩ closedBall z ρ) / volume (closedBall z ρ)) := by
        have h7 : (27 / 4 * d k) ^ 2 * ρ ^ 2 = (27 / 4 * C') ^ 2 := by
          rw [hρdef]; field_simp
        rw [← mul_assoc]
        congr 1
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h7]

/-- A compact set that catches most of the points `f(e^ζ)` with `0 ≤ re ζ ≤ U`. -/
theorem exists_catching_set {lam : ℂ} (h : Escaping lam) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set ℂ, IsCompact B ∧ Disjoint B (postSing lam) ∧ ∀ a : ℂ, 0 ≤ a.re → a.re ≤ U →
      volume (pbox a ∩ {ζ | expMap lam (Complex.exp ζ) ∉ B}) ≤ ENNReal.ofReal ε := by
  set P := range (orb lam) with hP
  have hPne : P.Nonempty := range_nonempty _
  have hPcl : IsClosed P := isClosed_range_orb h
  have hfc : Continuous (expMap lam) := (differentiable_expMap lam).continuous
  have hdc : Continuous fun w => infDist (expMap lam w) P := (continuous_infDist_pt P).comp hfc
  set W : ℕ → Set ℂ := fun n => closedBall 0 (Real.exp (U + 1)) ∩
    {w | infDist (expMap lam w) P < 1 / ((n : ℝ) + 1)} with hW
  have hWm : ∀ n, MeasurableSet (W n) := fun n =>
    measurableSet_closedBall.inter (isOpen_lt hdc continuous_const).measurableSet
  have hWanti : Antitone W := by
    intro n k hnk w hw
    refine ⟨hw.1, ?_⟩
    have h1 : infDist (expMap lam w) P < 1 / ((k : ℝ) + 1) := hw.2
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    change infDist (expMap lam w) P < 1 / ((n : ℝ) + 1)
    refine h1.trans_le ?_
    gcongr
  have hWfin : volume (W 0) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  have hnull : volume (⋂ n, W n) = 0 := by
    refine measure_mono_null (t := expMap lam ⁻¹' P) (fun w hw => ?_)
      (MeasureTheory.QuasiMeasurePreserving.preimage_null (expMap_quasiMeasurePreserving h.1)
        ((countable_range _).measure_zero volume))
    rw [mem_preimage, ← hPcl.closure_eq, mem_closure_iff_infDist_zero hPne]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) infDist_nonneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    rw [zero_add]
    exact ((mem_iInter.1 hw n).2.trans hn).le
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (s := W)
    (fun n => (hWm n).nullMeasurableSet) hWanti ⟨0, hWfin⟩
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨closedBall 0 (‖lam‖ * Real.exp (Real.exp (U + 1))) ∩ {w | 1 / ((n : ℝ) + 1) ≤ infDist w P},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt P)),
    ?_, fun a ha0 haU => ?_⟩
  · rw [Set.disjoint_left]
    rintro w ⟨_, hw⟩ hwP
    have h1 : infDist w P = 0 := (mem_closure_iff_infDist_zero hPne).1 hwP
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    have h3 : 1 / ((n : ℝ) + 1) ≤ infDist w P := hw
    linarith only [h1, h2, h3]
  · have hsub : pbox a ∩ {ζ | expMap lam (Complex.exp ζ) ∉ closedBall 0 (‖lam‖ * Real.exp (Real.exp (U + 1)))
        ∩ {w | 1 / ((n : ℝ) + 1) ≤ infDist w P}} ⊆ pbox a ∩ {ζ | 0 + Complex.exp ζ ∈ W n} := by
      rintro ζ ⟨hζ, hζB⟩
      have h1 : ‖Complex.exp ζ‖ ≤ Real.exp (U + 1) := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith only [hζ.2.1, haU])
      refine ⟨hζ, ?_⟩
      change 0 + Complex.exp ζ ∈ W n
      rw [zero_add]
      refine ⟨by rwa [mem_closedBall_zero_iff], ?_⟩
      change infDist (expMap lam (Complex.exp ζ)) P < 1 / ((n : ℝ) + 1)
      by_contra h2
      refine hζB ⟨?_, (not_lt.1 h2 : 1 / ((n : ℝ) + 1) ≤ infDist (expMap lam (Complex.exp ζ)) P)⟩
      rw [mem_closedBall_zero_iff, expMap, norm_mul, Complex.norm_exp]
      gcongr
      exact (Complex.re_le_norm _).trans h1
    refine (measure_mono hsub).trans ((volume_exp_preimage_le (hWm n) 0 a).trans ?_)
    calc ∫⁻ w in {w : ℂ | Real.exp a.re ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp a.re} ∩ W n, dens2 0 w
        ≤ ∫⁻ _ in {w : ℂ | Real.exp a.re ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp a.re} ∩ W n, 1 := by
          refine setLIntegral_mono' ((measurableSet_annulus 0 _ _).inter (hWm n)) fun w hw => ?_
          rw [dens2, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
          exact (Real.one_le_exp ha0).trans hw.1.1
      _ ≤ volume (W n) := by
          rw [setLIntegral_one]; exact measure_mono inter_subset_right
      _ ≤ ENNReal.ofReal ε := le_of_lt hn

end ExpEscape
