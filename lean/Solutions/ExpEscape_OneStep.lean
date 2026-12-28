import Solutions.ExpEscape_Halves
import Solutions.ExpEscape_Regular

/-! One step of the averaging: `frac E u` is at most the mean of `frac E` over the right half of the
annulus, plus the mean over the strips on the left. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The part of the unit box at `0` that `exp` maps into the right half-plane. -/
def rbox : Set ℂ := pbox 0 ∩ {ζ | 0 < (Complex.exp ζ).re}

theorem measurableSet_rbox : MeasurableSet rbox :=
  (measurableSet_pbox 0).inter (measurableSet_lt measurable_const (by fun_prop))

/-- The change of variables `w = e^ζ` for functions. -/
theorem lintegral_exp_image_mul {y : ℝ} {T : Set ℂ} (hT : MeasurableSet T)
    (hTy : ∀ ζ ∈ T, y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in (fun ζ : ℂ => (0 : ℂ) + Complex.exp ζ) '' T, dens2 0 w * g w
      = ∫⁻ ζ in T, g (0 + Complex.exp ζ) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT
    (f' := fun ζ => (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ζ)).restrictScalars ℝ)
    (fun ζ _ => (((Complex.hasDerivAt_exp ζ).const_add 0).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) (InjOn.mono (s₂ := {ζ : ℂ | y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi}) (fun ζ hζ => hTy ζ hζ)
        (injOn_exp_strip y 0))]
  have h1 : ∀ ζ : ℂ, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ
      (Complex.exp ζ)).restrictScalars ℝ).det| * dens2 0 (0 + Complex.exp ζ) = 1 := by
    intro ζ
    have h2 : 0 < ‖Complex.exp ζ‖ := norm_pos_iff.2 (Complex.exp_ne_zero ζ)
    rw [det_deriv, dens2, add_sub_cancel_left, abs_of_nonneg ((pow_pos h2 _).le),
      ← ENNReal.ofReal_mul ((pow_pos h2 _).le), mul_inv_cancel₀ ((pow_pos h2 _).ne'), ENNReal.ofReal_one]
  simp_rw [← mul_assoc, h1, one_mul]

/-- The right half of the annulus in exponential coordinates. -/
theorem right_mean {E : Set ℂ} (hE : MeasurableSet E) (l u : ℝ) :
    ∫⁻ a in {w : ℂ | Real.exp u ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp u} ∩ {w : ℂ | 0 < w.re},
        dens2 0 a * ENNReal.ofReal (frac E (a.re + l))
      ≤ ∫⁻ ζ in rbox, ENNReal.ofReal (frac E (Real.exp u * (Complex.exp ζ).re + l)) := by
  have hc := continuous_frac hE
  set T : Set ℂ := (fun ζ : ℂ => (-(u : ℂ)) + ζ) ⁻¹' rbox with hT
  have hTm : MeasurableSet T := (by fun_prop : Measurable fun ζ : ℂ => (-(u : ℂ)) + ζ) measurableSet_rbox
  have hre : ∀ ζ : ℂ, (Complex.exp ζ).re = Real.exp u * (Complex.exp (-(u : ℂ) + ζ)).re := by
    intro ζ
    have h1 : Complex.exp ζ = (Real.exp u : ℝ) * Complex.exp (-(u : ℂ) + ζ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
    conv_lhs => rw [h1, Complex.re_ofReal_mul]
  have hsub : {w : ℂ | Real.exp u ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp u} ∩ {w : ℂ | 0 < w.re}
      ⊆ (fun ζ : ℂ => (0 : ℂ) + Complex.exp ζ) '' T := by
    rintro w ⟨⟨hw1, hw2⟩, hw3⟩
    rw [sub_zero] at hw1 hw2
    have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw1
    obtain ⟨ζ, h1, h2, h3, h4⟩ := exists_exp_eq 0 (norm_pos_iff.1 hw0)
    refine ⟨ζ, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, by simp [h1]⟩
    · have := (Real.le_log_iff_exp_le hw0).2 hw1
      simp [h4, this]
    · have : Real.log ‖w‖ ≤ 1 + u := by
        rw [Real.log_le_iff_le_exp hw0, Real.exp_add]; exact hw2
      simp [h4]; linarith only [this]
    · simpa using h2
    · simpa using h3
    · have h5 := hre ζ
      rw [h1] at h5
      have h6 : 0 < Real.exp u * (Complex.exp (-(u : ℂ) + ζ)).re := by rw [← h5]; exact hw3
      exact pos_of_mul_pos_right h6 (Real.exp_pos u).le
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_exp_image_mul (y := 0) hTm (fun ζ hζ => ?_)]
  · have hmp : MeasurePreserving (fun ζ : ℂ => (-(u : ℂ)) + ζ) := measurePreserving_add_left volume _
    rw [← hmp.setLIntegral_comp_preimage measurableSet_rbox (by fun_prop)]
    refine le_of_eq (lintegral_congr fun ζ => ?_)
    rw [zero_add, hre ζ]
  · have h1 := hζ.1.2.2
    simpa using h1

/-- The mass of one half of an annulus. -/
theorem lintegral_left_half_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ w in {w : ℂ | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ} ∩ {w : ℂ | w.re < 0}, dens2 0 w
      ≤ ENNReal.ofReal Real.pi := by
  have hpi := Real.pi_pos
  set A : Set ℂ := {w : ℂ | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ} with hA
  have hmR : MeasurableSet {w : ℂ | 0 < w.re} := measurableSet_lt measurable_const Complex.measurable_re
  have h1 := lintegral_halves_eq ρ (Real.exp 1 * ρ)
  have h2 : (∫⁻ w in A ∩ {w : ℂ | w.re < 0}, dens2 0 w) + ∫⁻ w in A ∩ {w : ℂ | w.re < 0}, dens2 0 w
      ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc _ = (∫⁻ w in A ∩ {w : ℂ | 0 < w.re}, dens2 0 w) + ∫⁻ w in A ∩ {w : ℂ | w.re < 0}, dens2 0 w := by
          congr 1
      _ ≤ ∫⁻ w in A, dens2 0 w := by
          rw [← lintegral_inter_add_sdiff (μ := volume) (dens2 0) A hmR]
          refine add_le_add le_rfl (lintegral_mono_set ?_)
          rintro w ⟨hw1, hw2⟩
          exact ⟨hw1, fun h : 0 < w.re => lt_asymm h (show w.re < 0 from hw2)⟩
      _ ≤ _ := by
          refine (lintegral_annulus_le 0 hρ (by nlinarith only [Real.exp_one_gt_d9, hρ])).trans
            (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          rw [mul_div_assoc, div_self hρ.ne', mul_one, Real.log_exp, mul_one]
  rw [← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- The errors are small for large `u`. Everything is compared with `1 / H(u)^2`. -/
theorem eventually_errors {del : ℝ} (h1 : -1 < del) (h2 : del < 1) (A : ℝ) :
    ∀ᶠ u : ℝ in atTop, 1 ≤ height u ∧ 0 < lift (-del) u ∧
      4 * A / Real.sqrt (lift (-del) u) ≤ 1 / height u ^ 2 ∧
      32 * lift (-del) u / Real.exp (u / 2) ≤ 1 / height u ^ 2 ∧
      32 / u ≤ 1 / height u ^ 2 ∧
      100 * ((Real.exp (u / 2) + 7) / Real.exp u) ≤ 1 / height u ^ 2 ∧
      100 * ((1 + 7) / Real.exp u) ≤ 1 / height u ^ 2 := by
  have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  filter_upwards [height_tendsto.eventually (pow_le_tower 1 4 (16 * A ^ 2)),
    height_tendsto.eventually (pow_le_tower 0 2 32), hs.eventually eventually_exp_beats,
    eventually_slow h1 h2, height_tendsto.eventually_ge_atTop 4,
    height_tendsto.eventually (pow_le_tower 1 0 25)] with u e1 e2 e3 e4 e5 e6
  obtain ⟨hu, -, hlog, -, hsm⟩ := e4
  have hu0 : 0 < u := by linarith only [hu]
  have hh0 : 0 < height u := by linarith only [e5]
  have hh2 : 0 < height u ^ 2 := pow_pos hh0 _
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, mul_one] at e1 e2 e6
  rw [tower_height hu0.le] at e2
  set Y := lift (-del) u with hY
  have hYT : tower (height u - 1) ≤ Y := tower_mono (by linarith only [e5]) (by linarith only [h2])
  have hY25 : 25 ≤ Y := e6.trans hYT
  have hY0 : 0 < Y := by linarith only [e6, hYT]
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  rw [Real.sq_sqrt hu0.le] at e3
  set L := Real.exp (u / 2) with hL
  have hL0 : 0 < L := Real.exp_pos _
  have hLL : Real.exp u = L * L := by rw [hL, ← Real.exp_add]; congr 1; ring
  -- `Y` is much smaller than `L`
  have hYle : Y ≤ Real.exp (Real.sqrt u) := by
    have h3 : Y ≤ lift (-del) (u + 2) := lift_mono hu0.le (by linarith only [h2, e5]) (by linarith only)
    have h4 : 0 < lift (-del) (u + 2) := hY0.trans_le h3
    refine h3.trans ((Real.log_le_iff_le_exp h4).1 (hlog.trans ?_))
    have : 0 ≤ Real.log (4 * u) := Real.log_nonneg (by linarith only [hu, hh2, e2])
    linarith only [hsm, this]
  have hYL : 32 * Y * height u ^ 2 ≤ L := by
    have h3 : 1 ≤ Real.exp (Real.sqrt u) := Real.one_le_exp (Real.sqrt_nonneg _)
    have h4 : height u ^ 2 ≤ u := by linarith only [hh2, e2]
    calc 32 * Y * height u ^ 2 ≤ 32 * Real.exp (Real.sqrt u) * u := by gcongr
      _ ≤ 16 * (u + 1) ^ 2 * Real.exp (Real.sqrt u) ^ 2 := by
          have h5 : 2 * u ≤ (u + 1) ^ 2 := by nlinarith only [hu0]
          have h6 : Real.exp (Real.sqrt u) ≤ Real.exp (Real.sqrt u) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by linarith only [e6, hYT, hYle]) h3
          calc 32 * Real.exp (Real.sqrt u) * u = 16 * (2 * u) * Real.exp (Real.sqrt u) := by ring
            _ ≤ _ := by gcongr
      _ ≤ L := e3.1
  have hL800 : 800 * height u ^ 2 ≤ L := by
    refine le_trans ?_ hYL
    gcongr
    linarith only [e6, hYT]
  have hL1 : 1 ≤ L := by nlinarith only [hL800, hh2, e5]
  refine ⟨by linarith only [e5], hY0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hsY hh2, one_mul]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) (e1.trans hYT))
    ring
  · rw [div_le_div_iff₀ hL0 hh2, one_mul]; exact hYL
  · rw [div_le_div_iff₀ hu0 hh2, one_mul]; exact e2
  · rw [← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos _) hh2, one_mul, hLL]
    calc 100 * (L + 7) * height u ^ 2 ≤ 100 * (L + 7 * L) * height u ^ 2 := by gcongr; linarith
      _ = L * (800 * height u ^ 2) := by ring
      _ ≤ L * L := by gcongr
  · rw [← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos _) hh2, one_mul, hLL]
    calc 100 * (1 + 7) * height u ^ 2 = 800 * height u ^ 2 := by ring
      _ ≤ L := hL800
      _ ≤ L * L := le_mul_of_one_le_right hL0.le hL1

set_option maxHeartbeats 2000000 in
/-- **One step.** -/
theorem one_step {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hL : LogRegular lam del) : ∃ err : ℕ → ℝ, (∀ k, 0 ≤ err k) ∧ Summable err ∧
      ∀ᶠ u : ℝ in atTop, ∀ E : Set ℂ, MeasurableSet E → (∀ z, expMap lam z ∈ E ↔ z ∈ E) →
        ENNReal.ofReal (2 * Real.pi * frac E u)
          ≤ (∫⁻ ζ in rbox, ENNReal.ofReal (frac E (Real.exp u * (Complex.exp ζ).re + Real.log ‖lam‖)))
            + ENNReal.ofReal (Real.pi * (favg E (Real.log ‖lam‖) (lift (-del) u) + err ⌊height u⌋₊)) := by
  obtain ⟨e, hes, hL⟩ := hL
  obtain ⟨C, hC, hland⟩ := landing_box h
  obtain ⟨A, hA1, hA⟩ := exists_cell_const h hC
  obtain ⟨N, hN1, hN⟩ := regular_strips h h1 h2 hes hL
  have hflT : Tendsto (fun u : ℝ => ⌊height u⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp height_tendsto
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine ⟨fun k => 8 * |e k| + 6 * (1 / (k : ℝ) ^ 2), fun k => by positivity, ?_, ?_⟩
  · exact (hes.abs.mul_left 8).add ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 6)
  filter_upwards [hN, eventually_errors h1 h2 A, eventually_ge_atTop 16,
    height_tendsto.eventually_ge_atTop 2,
    hflT.eventually (hes.tendsto_atTop_zero.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 16)))]
    with u hreg herr hu hH2 he16 E hE hinv
  obtain ⟨hH1, hY0, er1, er2, er3, er4, er5⟩ := herr
  obtain ⟨hreg1, hreg2⟩ := hreg
  have hu0 : 0 < u := by linarith only [hu]
  set l := Real.log ‖lam‖ with hl
  set k := ⌊height u⌋₊ with hk
  set Y := lift (-del) u with hY
  set G := favg E l Y with hG
  have hG0 : 0 ≤ G := favg_nonneg _ _
  have hG1 : G ≤ 1 := favg_le_one hE _ _
  set ρ := Real.exp u with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set L := Real.exp (u / 2) with hLdef
  have hL0 : 0 < L := Real.exp_pos _
  have hLL : ρ = L * L := by rw [hLdef, ← Real.exp_add, hρ]; congr 1; ring
  set H := height u with hH
  have hH0 : 0 < H := zero_lt_two.trans_le hH2
  set z := 1 / H ^ 2 with hz
  have hz0 : 0 < z := div_pos one_pos (pow_pos hH0 _)
  have hz4 : z ≤ 1 / 4 := by
    rw [hz]
    have : (2 : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH2 2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [this])
  have hzk : z ≤ 1 / (k : ℝ) ^ 2 := by
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hH1)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ H := Nat.floor_le hH0.le
    rw [hz]; gcongr
  -- the fraction on the left
  set ω := 2 * |e k| + 1 / (4 * H ^ 2) with hω
  have hωz : 4 * ω = 8 * |e k| + z := by rw [hω, hz]; field_simp; ring
  have hω0 : 0 ≤ ω := by positivity
  have hω1 : ω ≤ 1 / 2 := by linarith only [hωz, he16, hz4]
  have hA0 : 0 ≤ 4 * A / Real.sqrt Y := div_nonneg (by linarith only [hA1, hz0, hz4]) (Real.sqrt_nonneg _)
  set p := G + (4 * ω + 4 * A / Real.sqrt Y) with hp
  have hp0 : 0 ≤ p := add_nonneg hG0 (add_nonneg (mul_nonneg Nat.ofNat_pos.le hω0) hA0)
  have hp2 : p ≤ 2 := by rw [hp]; linarith only [hωz, he16, hz4, hG1, er1]
  set q := p + 8 * Y * p / L with hq
  have hq0 : 0 ≤ q := add_nonneg hp0 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hY0.le) hp0) hL0.le)
  have hqle : q ≤ G + 8 * |e k| + 3 * z := by
    have h3 : 8 * Y * p / L ≤ 32 * Y / L := by
      refine div_le_div_of_nonneg_right ?_ hL0.le
      linarith only [mul_le_mul_of_nonneg_left hp2 hY0.le, hY0]
    rw [hq, hp]
    linarith only [h3, er1, er2, hωz]
  have hleft : ∀ a : ℂ, a.re ≤ -(ρ / u) → ‖a‖ ≤ 4 * ρ →
      volume (wbox L a ∩ E) ≤ ENNReal.ofReal (2 * Real.pi * L * q) := by
    intro a ha1 ha2
    have ha3 := (abs_le.1 (Complex.abs_re_le_norm a)).1
    refine (wide_of_strips (Y := 4 * Y) hp0 hN1 hL0.le (by linarith only [hreg1, ha1]) fun m hm hm1 hm2 => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    · obtain ⟨g1, g2, g3⟩ := hreg2 m hm (by linarith only [ha1, hm1]) (by linarith only [ha2, ha3, hm2])
      refine ⟨g2, ?_⟩
      refine cell_favg h hC hland ⟨hA1, hA⟩ hE hinv hY0 hω1 (hN1 (m + 1) (by omega)) g3
        (g1.trans (mul_le_mul_of_nonneg_right ?_ hY0.le)) a.im
      rw [hω]
      linarith only [le_abs_self (e k)]
    · rw [hq]; field_simp; ring
  -- the two halves
  have hd := measurable_dens2 0
  have hc := continuous_frac hE
  set Ann : Set ℂ := {w : ℂ | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ} with hAnn
  have hmR : MeasurableSet {w : ℂ | 0 < w.re} := measurableSet_lt measurable_const Complex.measurable_re
  have hmL : MeasurableSet {w : ℂ | w.re ≤ 0} := measurableSet_le Complex.measurable_re measurable_const
  have hL1 : 1 ≤ L := Real.one_le_exp (by linarith only [hu, hz0, hz4])
  have hszL : 7 * (L + 7) ≤ ρ := by
    rw [← mul_div_assoc, div_le_iff₀ hρ0] at er4
    nlinarith only [er4, hz4, hρ0]
  have hsz1 : 7 * ((1 : ℝ) + 7) ≤ ρ := by linarith only [hL1, hszL]
  have hR := half_average hE hmR one_pos hsz1 (V := fun a => ENNReal.ofReal (frac E (a.re + l)))
    (by fun_prop) (fun a => ENNReal.ofReal_le_one.2 (frac_le_one _ _)) (fun a _ _ => by
      have h3 : wbox 1 a = pbox a := by rw [pbox_eq]; rfl
      rw [h3, volume_pbox_inter_eq h.1 hE hinv, mul_one, ENNReal.ofReal_mul (by positivity)])
    (fun a w hw hwR => by
      have h3 : 0 < w.re := hwR
      rcases lt_or_ge 0 a.re with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨by linarith only [hw.1.2, h3], h4⟩)
  set V : ℂ → ℝ≥0∞ := fun a => if a.re ≤ -(ρ / u) then ENNReal.ofReal (min 1 q) else 1 with hV
  have hVm : Measurable V :=
    Measurable.ite (measurableSet_le Complex.measurable_re measurable_const) measurable_const measurable_const
  have hLf := half_average hE hmL hL0 hszL hVm (fun a => by
      simp only [hV]; split_ifs
      · exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
      · exact le_rfl) (fun a _ ha2 => by
      simp only [hV]; split_ifs with h3
      · rw [← ENNReal.ofReal_mul (by positivity)]
        rcases le_total 1 q with h4 | h4
        · rw [min_eq_left h4, mul_one, ← volume_wbox hL0.le a]; exact measure_mono inter_subset_left
        · rw [min_eq_right h4]; exact hleft a h3 ha2
      · rw [mul_one, ← volume_wbox hL0.le a]; exact measure_mono inter_subset_left)
    (fun a w hw hwL => Or.inl (show a.re ≤ 0 by
      have h3 : w.re ≤ 0 := hwL
      exact hw.1.1.trans h3))
  have hLV : ∫⁻ a in Ann ∩ {w : ℂ | w.re ≤ 0}, dens2 0 a * V a
      ≤ ENNReal.ofReal (Real.pi * q) + ENNReal.ofReal z := by
    set S₁ : Set ℂ := Ann ∩ {w : ℂ | w.re ≤ -(ρ / u)} with hS₁
    set S₂ : Set ℂ := {w : ℂ | (ρ - 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ + 0) ∧ w.re ∈ Icc (-(ρ / u)) 0} with hS₂
    have hρu : 0 < ρ / u := div_pos hρ0 hu0
    have hcov : Ann ∩ {w : ℂ | w.re ≤ 0} ⊆ S₁ ∪ S₂ := by
      rintro w ⟨hw1, hw2⟩
      rcases le_or_gt w.re (-(ρ / u)) with h3 | h3
      · exact Or.inl ⟨hw1, h3⟩
      · exact Or.inr ⟨⟨by rw [sub_zero]; exact hw1.1, by rw [add_zero]; exact hw1.2⟩, h3.le, hw2⟩
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
    · have hmS₁ : MeasurableSet S₁ := (measurableSet_annulus 0 _ _).inter
        (measurableSet_le Complex.measurable_re measurable_const)
      calc ∫⁻ a in S₁, dens2 0 a * V a = ∫⁻ a in S₁, dens2 0 a * ENNReal.ofReal (min 1 q) := by
            refine setLIntegral_congr_fun hmS₁ fun a ha => ?_
            have h3 : a.re ≤ -(ρ / u) := ha.2
            simp only [hV, if_pos h3]
        _ = (∫⁻ a in S₁, dens2 0 a) * ENNReal.ofReal (min 1 q) := lintegral_mul_const _ hd
        _ ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal q := by
            gcongr
            · refine (lintegral_mono_set ?_).trans (lintegral_left_half_le hρ0)
              rintro w ⟨hw1, hw2⟩
              have h3 : w.re ≤ -(ρ / u) := hw2
              exact ⟨hw1, show w.re < 0 by linarith only [hρu, h3]⟩
            · exact min_le_right _ _
        _ = _ := (ENNReal.ofReal_mul hpi.le).symm
    · calc ∫⁻ a in S₂, dens2 0 a * V a ≤ ∫⁻ a in S₂, dens2 0 a := by
            refine lintegral_mono fun a => mul_le_of_le_one_right bot_le ?_
            simp only [hV]; split_ifs
            · exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
            · exact le_rfl
        _ ≤ ENNReal.ofReal (32 * (ρ / u / ρ)) := lintegral_strip_le hρ0 (by linarith only [hz0, hz4, hL1, hszL]) measurableSet_Icc hρu.le
            (by rw [Real.volume_Icc, zero_sub, neg_neg])
        _ ≤ ENNReal.ofReal z := by
            refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) er3)
            field_simp
  -- the sum
  have hsplit : ENNReal.ofReal (2 * Real.pi * frac E u) ≤
      (∫⁻ w in Ann ∩ (E ∩ {w : ℂ | 0 < w.re}), dens2 0 w) + ∫⁻ w in Ann ∩ (E ∩ {w : ℂ | w.re ≤ 0}), dens2 0 w := by
    have h3 := volume_eq_frac hE (⟨u, 0⟩ : ℂ)
    rw [volume_exp_preimage_eq hE] at h3
    change ENNReal.ofReal (2 * Real.pi * frac E (⟨u, 0⟩ : ℂ).re) ≤ _
    rw [← h3]
    refine (lintegral_mono_set ?_).trans (lintegral_union_le _ _ _)
    rintro w ⟨hw1, hw2⟩
    rcases lt_or_ge 0 w.re with h4 | h4
    · exact Or.inl ⟨hw1, hw2, h4⟩
    · exact Or.inr ⟨hw1, hw2, h4⟩
  refine hsplit.trans ((add_le_add (hR.trans (add_le_add (right_mean hE l u) le_rfl))
    (hLf.trans (add_le_add hLV le_rfl))).trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have t0 : 0 ≤ Real.pi * q := mul_nonneg hpi.le hq0
  have t1 : 0 ≤ 100 * ((L + 7) / ρ) := mul_nonneg (by norm_num) (div_nonneg (by linarith only [hL0]) hρ0.le)
  have t2 : 0 ≤ 100 * (((1 : ℝ) + 7) / ρ) := mul_nonneg (by norm_num) (div_nonneg (by norm_num) hρ0.le)
  rw [← ENNReal.ofReal_add t0 hz0.le, ← ENNReal.ofReal_add (add_nonneg t0 hz0.le) t1,
    ← ENNReal.ofReal_add t2 (add_nonneg (add_nonneg t0 hz0.le) t1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 3 * z ≤ Real.pi * z := mul_le_mul_of_nonneg_right hpi3.le hz0.le
  have h4 := mul_le_mul_of_nonneg_left hqle hpi.le
  have h5 := mul_le_mul_of_nonneg_left hzk hpi.le
  linarith only [h3, h4, h5, er4, er5, hz0]

end ExpEscape
