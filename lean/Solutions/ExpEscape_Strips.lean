import Solutions.ExpEscape_Frac

/-! The left half-plane, for a completely invariant set `E`. A wide box is cut into the strips of the
singular orbit. In a strip of length close to `Y`, the fraction of `E` is close to the mean of `frac E`
over an interval of length `Y`. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

theorem lintegral_Icc_ofReal {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc) (Eventually.of_forall h0)]

/-- A strip is an average of unit boxes. -/
theorem strip_average (E : Set ℂ) (α t : ℝ) (y : ℝ) :
    volume (strip α (α + y) t ∩ E) ≤ ∫⁻ j in Icc (-1 : ℝ) y, volume (pbox (⟨α + j, t⟩ : ℂ) ∩ E) := by
  set P : Set (ℝ × ℂ) := {p | p.2 ∈ pbox (⟨α + p.1, t⟩ : ℂ)} with hP
  have hPm : MeasurableSet P := by
    have h1 : P = (fun p : ℝ × ℂ => p.2.re - p.1) ⁻¹' Icc α (α + 1) ∩
        (fun p : ℝ × ℂ => p.2.im) ⁻¹' Ioc t (t + 2 * Real.pi) := by
      ext p
      simp only [hP, pbox, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith only [h1], by linarith only [h2], h3, h4⟩
    rw [h1]
    exact ((by fun_prop : Measurable fun p : ℝ × ℂ => p.2.re - p.1) measurableSet_Icc).inter
      ((by fun_prop : Measurable fun p : ℝ × ℂ => p.2.im) measurableSet_Ioc)
  have h1 : ∀ j : ℝ, volume (pbox (⟨α + j, t⟩ : ℂ) ∩ E) = ∫⁻ z in E, P.indicator (fun _ => 1) (j, z) := by
    intro j
    have h2 : (fun z : ℂ => P.indicator (fun _ => (1 : ℝ≥0∞)) (j, z))
        = (pbox (⟨α + j, t⟩ : ℂ)).indicator fun _ => 1 := by
      ext z; rfl
    rw [h2, lintegral_indicator_const (measurableSet_pbox _), one_mul,
      Measure.restrict_apply (measurableSet_pbox _)]
  simp_rw [h1]
  have hunc : Function.uncurry (fun (j : ℝ) (z : ℂ) => P.indicator (fun _ => (1 : ℝ≥0∞)) (j, z))
      = P.indicator fun _ => 1 := by ext p; rfl
  rw [lintegral_lintegral_swap (by rw [hunc]; exact (measurable_const.indicator hPm).aemeasurable)]
  have hSm : MeasurableSet (strip α (α + y) t) := measurableSet_rect measurableSet_Icc measurableSet_Ioc
  calc volume (strip α (α + y) t ∩ E) = ∫⁻ z in E, (strip α (α + y) t).indicator (fun _ => 1) z := by
        rw [lintegral_indicator_const hSm, one_mul, Measure.restrict_apply hSm]
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ strip α (α + y) t
        · rw [indicator_of_mem hz]
          have h3 : ∀ j ∈ Icc (z.re - α - 1) (z.re - α), P.indicator (fun _ => (1 : ℝ≥0∞)) (j, z) = 1 := by
            intro j hj
            refine indicator_of_mem ?_ _
            exact ⟨by change α + j ≤ _; linarith only [hj.2], by change _ ≤ α + j + 1; linarith only [hj.1], hz.2.1, hz.2.2⟩
          calc (1 : ℝ≥0∞) = ∫⁻ j in Icc (z.re - α - 1) (z.re - α), P.indicator (fun _ => 1) (j, z) := by
                rw [setLIntegral_congr_fun measurableSet_Icc h3, setLIntegral_const, Real.volume_Icc]
                simp
            _ ≤ _ := lintegral_mono_set (Icc_subset_Icc (by linarith only [hz.1.1]) (by linarith only [hz.1.2]))
        · rw [indicator_of_notMem hz]; exact bot_le

/-- One unit box in a strip, for a completely invariant set. -/
theorem unit_left_frac {lam : ℂ} (h : Escaping lam) {C : ℝ} (hC : 1 ≤ C) (hland : Lands lam C) {E : Set ℂ}
    (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E) (m : ℕ) (j t : ℝ) :
    volume (pbox (⟨-bsum lam (m + 1) + j, t⟩ : ℂ) ∩ E) ≤ ENNReal.ofReal (2 * Real.pi *
      (frac E (j + Real.log ‖lam‖)
      + min 1 ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖ * Real.exp (-j))
      + min 1 ((6 * C + ‖lam‖) * Real.exp (j - ylen lam m)))) := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  have hfE : ∀ z ∈ E, expMap lam z ∈ E := fun z hz => (hinv z).2 hz
  set p := frac E (j + Real.log ‖lam‖) with hpdef
  have hp : 0 ≤ p := frac_nonneg _ _
  set a : ℂ := ⟨-bsum lam (m + 1) + j, t⟩ with ha
  set s := orb lam (m + 1) with hs
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (orb_succ_ne_zero h.1 m)
  set q₁ := (1 + 8 * (|s.re| + 7)) / ‖lam‖ * Real.exp (-j) with hq₁
  set q₂ := (6 * C + ‖lam‖) * Real.exp (j - ylen lam m) with hq₂
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hmin1 : 0 ≤ min 1 q₁ := le_min zero_le_one hq₁0
  have hmin2 : 0 ≤ min 1 q₂ := le_min zero_le_one hq₂0
  have trivial_bound : 1 ≤ p + min 1 q₁ + min 1 q₂ → volume (pbox a ∩ E)
      ≤ ENNReal.ofReal (2 * Real.pi * (p + min 1 q₁ + min 1 q₂)) := fun h1 =>
    (volume_pbox_inter_le a E).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right (by positivity) h1))
  by_cases hc1 : 1 ≤ q₁
  · exact trivial_bound (by rw [min_eq_left hc1]; linarith only [hp, hmin2])
  by_cases hc2 : 1 ≤ q₂
  · exact trivial_bound (by rw [min_eq_left hc2]; linarith only [hp, hmin1])
  push Not at hc1 hc2
  rw [min_eq_right hc1.le, min_eq_right hc2.le] at trivial_bound ⊢
  by_cases hc3 : 1 ≤ p + q₁
  · exact trivial_bound (by linarith only [hq₂0, hc3])
  push Not at hc3
  have hej : 0 < Real.exp j := Real.exp_pos _
  have h1 : 1 + 8 * (|s.re| + 7) ≤ ‖lam‖ * Real.exp j := by
    rw [hq₁, Real.exp_neg, ← div_eq_mul_inv, div_div, div_lt_one (mul_pos hlam0 hej)] at hc1
    exact hc1.le
  have hare : a.re = -bsum lam (m + 1) + j := rfl
  have hy : bsum lam (m + 1) = bsum lam m + ylen lam m := bsum_succ lam m
  have hey : a.re + bsum lam m = j - ylen lam m := by rw [hare, hy]; ring
  have h2 : 6 * (C * Real.exp (a.re + bsum lam m)) ≤ q₂ := by
    rw [hey, hq₂, ← mul_assoc]
    gcongr
    linarith only [hlam0]
  -- move `s` into the strip `0 < im ≤ 2π`
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos s.im 0
  set s' : ℂ := s + k * (2 * Real.pi * Complex.I) with hs'
  have hs're : s'.re = s.re := by simp [hs']
  have hs'im : s'.im = s.im + k • (2 * Real.pi) := by simp [hs']
  have hs'n : ‖s'‖ ≤ |s.re| + 7 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hs're, hs'im, abs_of_pos hk.1]
    linarith only [hk.2, hpi2]
  have hsets : {ζ : ℂ | s + Complex.exp ζ ∈ E} = {ζ : ℂ | s' + Complex.exp ζ ∈ E} := by
    ext ζ
    change s + Complex.exp ζ ∈ E ↔ s' + Complex.exp ζ ∈ E
    rw [← hinv, ← hinv (s' + _)]
    have h5 : s' + Complex.exp ζ = s + Complex.exp ζ + k * (2 * Real.pi * Complex.I) := by
      rw [hs']; ring
    rw [h5, expMap, expMap, Complex.exp_periodic.int_mul k]
  have hsub : volume (pbox a ∩ E) ≤ volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ E}) :=
    measure_mono (inter_subset_inter_right _ fun z hz => iterate_mem hfE (m + 2) z hz)
  refine hsub.trans (((hland m a E (p + q₁) hE (add_nonneg hp hq₁0) hc3.le (by linarith only [hc2, h2]) fun a' ha' => ?_).1).trans
    (ENNReal.ofReal_le_ofReal (by gcongr)))
  have ha're : a'.re = j + Real.log ‖lam‖ := by rw [ha', hare]; ring
  have hea' : Real.exp a'.re = ‖lam‖ * Real.exp j := by
    rw [ha're, Real.exp_add, Real.exp_log hlam0, mul_comm]
  have habs := abs_nonneg s.re
  rw [hsets]
  refine (shift_box hE (by rw [hea']; linarith only [h1, hs'n])).trans ?_
  rw [volume_eq_frac hE, ha're, ← hpdef, ← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hp) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg Nat.ofNat_pos.le (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  gcongr
  rw [← ha're, hea', hq₁, Real.exp_neg, ← div_eq_mul_inv, div_div, ← mul_div_assoc]
  gcongr
  linarith only [hs'n]

/-- The two error terms have small integrals. -/
theorem integral_min_le {A : ℝ} (hA : 0 ≤ A) (y : ℝ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ j, min 1 (A * Real.exp (-j)) ≤ φ j) ∧
      ∫ j in (0 : ℝ)..y, φ j ≤ 2 * Real.log (1 + A) := by
  have hpos : ∀ j : ℝ, 0 < 1 + A * Real.exp (-j) := fun j => by positivity
  refine ⟨fun j => 2 * (A * Real.exp (-j) / (1 + A * Real.exp (-j))), ?_, fun j => ?_, ?_⟩
  · exact continuous_const.mul ((by fun_prop : Continuous fun j => A * Real.exp (-j)).div
      (by fun_prop : Continuous fun j => 1 + A * Real.exp (-j))
      fun j => (hpos j).ne')
  · have h1 : 0 ≤ A * Real.exp (-j) := by positivity
    change _ ≤ 2 * (A * Real.exp (-j) / (1 + A * Real.exp (-j)))
    rw [← mul_div_assoc, le_div_iff₀ (hpos j)]
    rcases le_total 1 (A * Real.exp (-j)) with h2 | h2
    · rw [min_eq_left h2]; linarith only [h2]
    · rw [min_eq_right h2]; nlinarith only [h1, h2]
  · have hd : ∀ j ∈ uIcc 0 y, HasDerivAt (fun j => -(2 * Real.log (1 + A * Real.exp (-j))))
        (2 * (A * Real.exp (-j) / (1 + A * Real.exp (-j)))) j := by
      intro j _
      have h1 : HasDerivAt (fun j : ℝ => 1 + A * Real.exp (-j)) (A * (Real.exp (-j) * -1)) j :=
        (((hasDerivAt_neg j).exp).const_mul A).const_add 1
      refine ((h1.log (hpos j).ne').const_mul 2).neg.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
      (continuous_const.mul ((by fun_prop : Continuous fun j => A * Real.exp (-j)).div
      (by fun_prop : Continuous fun j => 1 + A * Real.exp (-j))
      fun j => (hpos j).ne')) _ _)]
    have h2 : 0 ≤ Real.log (1 + A * Real.exp (-y)) := Real.log_nonneg (by
      have : 0 ≤ A * Real.exp (-y) := mul_nonneg hA (Real.exp_pos _).le
      exact le_add_of_nonneg_right this)
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith only [h2]

/-- The mean of `frac E` over an interval of length `Y`. -/
noncomputable def favg (E : Set ℂ) (l Y : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, frac E (v * Y + l)

theorem favg_nonneg {E : Set ℂ} (l Y : ℝ) : 0 ≤ favg E l Y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => frac_nonneg _ _

theorem favg_le_one {E : Set ℂ} (hE : MeasurableSet E) (l Y : ℝ) : favg E l Y ≤ 1 := by
  have hc := continuous_frac hE
  have h1 : favg E l Y ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable continuous_const _ _) fun _ _ => frac_le_one _ _
  simpa using h1

theorem integral_frac_le {E : Set ℂ} (hE : MeasurableSet E) (l Y y : ℝ) :
    ∫ j in (0 : ℝ)..y, frac E (j + l) ≤ Y * favg E l Y + |y - Y| := by
  have hc := continuous_frac hE
  have hc2 : Continuous fun j => frac E (j + l) := by fun_prop
  have h1 : Y * favg E l Y = ∫ j in (0 : ℝ)..Y, frac E (j + l) := by
    have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1) (f := fun j => frac E (j + l)) Y
    rw [zero_mul, one_mul] at this
    exact this
  have h2 : (∫ j in (0 : ℝ)..Y, frac E (j + l)) + ∫ j in Y..y, frac E (j + l)
      = ∫ j in (0 : ℝ)..y, frac E (j + l) :=
    intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have h3 : |∫ j in Y..y, frac E (j + l)| ≤ 1 * |y - Y| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun j _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (frac_nonneg _ _)]
    exact frac_le_one _ _
  linarith only [le_abs_self (∫ j in Y..y, frac E (j + l)), h1, h2, h3]

/-- **A whole strip.** -/
theorem cell_frac {lam : ℂ} (h : Escaping lam) {C : ℝ} (hC : 1 ≤ C) (hland : Lands lam C) {E : Set ℂ}
    (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E) {m : ℕ} (hy : 0 ≤ ylen lam m) (t : ℝ) :
    volume (strip (-bsum lam (m + 1)) (-bsum lam m) t ∩ E) ≤ ENNReal.ofReal (2 * Real.pi *
      ((∫ j in (0 : ℝ)..ylen lam m, frac E (j + Real.log ‖lam‖)) + (1
        + 2 * Real.log (1 + (1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖)
        + 2 * Real.log (1 + (6 * C + ‖lam‖))))) := by
  have hpi := Real.pi_pos
  have hc := continuous_frac hE
  set y := ylen lam m with hydef
  set l := Real.log ‖lam‖ with hl
  set A₁ := (1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖ with hA₁
  set A₂ := 6 * C + ‖lam‖ with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  obtain ⟨φ₁, hφ₁c, hφ₁, hφ₁i⟩ := integral_min_le hA₁0 y
  obtain ⟨φ₂, hφ₂c, hφ₂, hφ₂i⟩ := integral_min_le hA₂0 y
  have hφ₁0 : ∀ j, 0 ≤ φ₁ j := fun j => (le_min zero_le_one (mul_nonneg hA₁0 (Real.exp_pos _).le)).trans (hφ₁ j)
  have hφ₂0 : ∀ j, 0 ≤ φ₂ j := fun j => (le_min zero_le_one (mul_nonneg hA₂0 (Real.exp_pos _).le)).trans (hφ₂ j)
  have hby : -bsum lam m = -bsum lam (m + 1) + y := by
    have : bsum lam (m + 1) = bsum lam m + y := bsum_succ lam m
    rw [this]; ring
  rw [hby]
  refine (strip_average E _ t y).trans ?_
  set g : ℝ → ℝ := fun j => 2 * Real.pi * (frac E (j + l) + φ₁ j + φ₂ (y - j)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ j, 0 ≤ g j := fun j =>
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (frac_nonneg _ _) (hφ₁0 _)) (hφ₂0 _))
  have h1 : ∫⁻ j in Icc (-1 : ℝ) y, volume (pbox (⟨-bsum lam (m + 1) + j, t⟩ : ℂ) ∩ E)
      ≤ (∫⁻ _ in Icc (-1 : ℝ) 0, ENNReal.ofReal (2 * Real.pi)) + ∫⁻ j in Icc (0 : ℝ) y, ENNReal.ofReal (g j) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) hy]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · exact lintegral_mono fun j => volume_pbox_inter_le _ _
    · refine lintegral_mono fun j => ?_
      refine (unit_left_frac h hC hland hE hinv m j t).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := hφ₂ (y - j)
      rw [neg_sub] at h2
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hφ₁ j)) h2) (by positivity)
  have h3 : ∫ j in (0 : ℝ)..y, g j = 2 * Real.pi * ((∫ j in (0 : ℝ)..y, frac E (j + l))
      + (∫ j in (0 : ℝ)..y, φ₁ j) + ∫ j in (0 : ℝ)..y, φ₂ j) := by
    have h4 : ∫ j in (0 : ℝ)..y, φ₂ (y - j) = ∫ j in (0 : ℝ)..y, φ₂ j := by
      rw [intervalIntegral.integral_comp_sub_left (fun j => φ₂ j), sub_self, sub_zero]
    have i1 : IntervalIntegrable (fun j => frac E (j + l)) volume 0 y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable φ₁ volume 0 y := hφ₁c.intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun j => φ₂ (y - j)) volume 0 y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hg, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, h4]
  have h5 : 0 ≤ ∫ j in (0 : ℝ)..y, g j := intervalIntegral.integral_nonneg hy fun j _ => hg0 j
  refine h1.trans ?_
  rw [setLIntegral_const, Real.volume_Icc, lintegral_Icc_ofReal hgc hg0 hy,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num; positivity) h5]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h3]
  have h6 : 2 * Real.pi * (0 - -1) = 2 * Real.pi * 1 := by norm_num
  rw [h6, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hφ₁i, hφ₂i]) (by positivity)

/-- The property of the constant `A` in `exists_cell_const`. -/
def CellConst (lam : ℂ) (C A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
    p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
      + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1))

/-- In a strip of length close to `Y`, the fraction of `E` is close to `favg E l Y`. -/
theorem cell_favg {lam : ℂ} (h : Escaping lam) {C A : ℝ} (hC : 1 ≤ C) (hland : Lands lam C)
    (hA : CellConst lam C A) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E)
    {m : ℕ} {Y ω : ℝ} (hY : 0 < Y) (hω : ω ≤ 1 / 2) (hy1 : 1 ≤ ylen lam (m + 1))
    (hy2 : ylen lam (m + 1) ≤ 4 * Y) (hyY : |ylen lam m - Y| ≤ ω * Y) (t : ℝ) :
    volume (strip (-bsum lam (m + 1)) (-bsum lam m) t ∩ E) ≤ ENNReal.ofReal (2 * Real.pi *
      (ylen lam m * (favg E (Real.log ‖lam‖) Y + (4 * ω + 4 * A / Real.sqrt Y)))) := by
  have hpi := Real.pi_pos
  have he : 1 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  obtain ⟨h1, h2⟩ := abs_le.1 hyY
  have hω0 : 0 ≤ ω := by
    by_contra hcon
    linarith only [abs_nonneg (ylen lam m - Y), mul_neg_of_neg_of_pos (not_le.1 hcon) hY, h1, h2, hcon, hY]
  have hωY : ω * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hω hY.le
  refine (cell_frac h hC hland hE hinv (by linarith only [hY, h1, hωY]) t).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h3 := integral_frac_le hE (Real.log ‖lam‖) Y (ylen lam m)
  have h4 := hA.2 m 1 (by norm_num) hy1
  set y := ylen lam m with hydef
  set G := favg E (Real.log ‖lam‖) Y with hG
  have hG0 : 0 ≤ G := favg_nonneg _ _
  have hG1 : G ≤ 1 := favg_le_one hE _ _
  -- the constants
  have h5 : ∀ B : ℝ, 0 ≤ B → 2 * Real.log (1 + B) ≤ 3 * Real.log (1 + Real.exp 1 * B) := by
    intro B hB
    have h6 : Real.log (1 + B) ≤ Real.log (1 + Real.exp 1 * B) :=
      Real.log_le_log (by linarith only [hB]) (by linarith only [mul_le_mul_of_nonneg_right he hB, he, hB])
    have h7 := Real.log_nonneg (by exact le_add_of_nonneg_right hB : 1 ≤ 1 + B)
    linarith only [h6, h7]
  have h6 := h5 ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖) (by positivity)
  have h7 := h5 (6 * C + ‖lam‖) (by positivity)
  have hs0 : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  have h8 : A * Real.sqrt (ylen lam (m + 1)) ≤ A * (2 * Real.sqrt Y) := by
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA.1)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hY.le]
    linarith only [hy2]
  -- the main term
  have h9 : (Y - ω * Y) * G ≤ y * G := mul_le_mul_of_nonneg_right (by linarith only [h1]) hG0
  have h10 : ω * Y * G ≤ ω * Y := mul_le_of_le_one_right (mul_nonneg hω0 hY.le) hG1
  have hτ0 : 0 ≤ 4 * ω + 4 * A / Real.sqrt Y := by
    have := hA.1
    exact (add_pos_of_nonneg_of_pos (mul_nonneg Nat.ofNat_pos.le hω0) (div_pos (mul_pos Nat.ofNat_pos (one_pos.trans_le this)) hs0)).le
  have h11 : Y / 2 * (4 * ω + 4 * A / Real.sqrt Y) ≤ y * (4 * ω + 4 * A / Real.sqrt Y) :=
    mul_le_mul_of_nonneg_right (by linarith only [hωY, h1]) hτ0
  have h12 : Y / 2 * (4 * ω + 4 * A / Real.sqrt Y) = 2 * (ω * Y) + A * (2 * Real.sqrt Y) := by
    have h13 : Y / Real.sqrt Y = Real.sqrt Y := Real.div_sqrt
    calc _ = 2 * (ω * Y) + A * (2 * (Y / Real.sqrt Y)) := by ring
      _ = _ := by rw [h13]
  linarith only [h4, hyY, h3, h6, h7, h8, h9, h10, h11, h12]

/-- **A wide box in the left half-plane.** -/
theorem wide_of_strips {lam : ℂ} {E : Set ℂ} {p Y L : ℝ} (hp : 0 ≤ p) {N : ℕ}
    (hy : ∀ m ≥ N, 1 ≤ ylen lam m) (hL : 0 ≤ L) {a : ℂ} (ha : bsum lam N ≤ -a.re - L)
    (hS : ∀ m ≥ N, -a.re - L < bsum lam (m + 1) → bsum lam m ≤ -a.re → ylen lam m ≤ Y ∧
      volume (strip (-bsum lam (m + 1)) (-bsum lam m) a.im ∩ E)
        ≤ ENNReal.ofReal (2 * Real.pi * (ylen lam m * p))) :
    volume (wbox L a ∩ E) ≤ ENNReal.ofReal (2 * Real.pi * ((L + 2 * Y) * p)) := by
  have hpi := Real.pi_pos
  set β : ℕ → ℝ := fun j => bsum lam (N + j) with hβ
  have hβs : ∀ j, β (j + 1) = β j + ylen lam (N + j) := fun j => bsum_succ lam (N + j)
  have hstep : ∀ j, 1 ≤ β (j + 1) - β j := by
    intro j
    have h2 := hy (N + j) (by omega)
    rw [hβs]
    linarith only [h2]
  have hmono := strictMono_of_steps hstep
  obtain ⟨i, hi1, hi2⟩ := exists_piece hstep (x := -a.re - L) (by simpa [hβ] using ha)
  obtain ⟨q, hq1, hq2⟩ := exists_piece hstep (x := -a.re) (by simp only [hβ, add_zero]; linarith only [hL, ha])
  have hiq : i < q + 1 := hmono.lt_iff_lt.1 (by linarith only [hL, hi1, hq2])
  have hSj : ∀ j, i ≤ j → j ≤ q → ylen lam (N + j) ≤ Y ∧
      volume (strip (-β (j + 1)) (-β j) a.im ∩ E)
        ≤ ENNReal.ofReal (2 * Real.pi * (ylen lam (N + j) * p)) := fun j h1 h2 =>
    hS (N + j) (by omega) (hi2.trans_le (hmono.monotone (by omega : i + 1 ≤ j + 1)))
      ((hmono.monotone h2).trans hq1)
  have hind : ∀ k, i + k ≤ q + 1 → volume (strip (-β (i + k)) (-β i) a.im ∩ E)
      ≤ ENNReal.ofReal (2 * Real.pi * ((β (i + k) - β i) * p)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (measure_mono inter_subset_left).trans ?_
      rw [strip, volume_rect, Real.volume_Icc]
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hSj (i + k) (by omega) (by omega)).2
      have h3 : 0 ≤ β (i + k) - β i := sub_nonneg.2 (hmono.monotone (by omega))
      have h4 := hy (N + (i + k)) (by omega)
      rw [← add_assoc]
      have hcov : strip (-β (i + k + 1)) (-β i) a.im ∩ E ⊆
          (strip (-β (i + k + 1)) (-β (i + k)) a.im ∩ E) ∪ (strip (-β (i + k)) (-β i) a.im ∩ E) := by
        rintro z ⟨⟨⟨h9, h10⟩, h11⟩, hzZ⟩
        rcases le_total z.re (-β (i + k)) with h12 | h12
        · exact Or.inl ⟨⟨⟨h9, h12⟩, h11⟩, hzZ⟩
        · exact Or.inr ⟨⟨⟨h12, h10⟩, h11⟩, hzZ⟩
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add h2 h1).trans ?_))
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg (one_pos.trans_le h4).le hp)) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg h3 hp)), hβs]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
  have h1 := hind (q + 1 - i) (by omega)
  rw [show i + (q + 1 - i) = q + 1 by omega] at h1
  have hsub : wbox L a ⊆ strip (-β (q + 1)) (-β i) a.im := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith only [hq2, h1], by linarith only [hi1, h2]⟩, h3⟩
  refine (measure_mono (inter_subset_inter_left _ hsub)).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  have h5 := (hSj q (by omega) le_rfl).1
  have h6 := (hSj i le_rfl (by omega)).1
  have h7 := hβs q
  have h8 := hβs i
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hi2, hq1, h5, h6, h7, h8]) hp) (by positivity)

end ExpEscape
