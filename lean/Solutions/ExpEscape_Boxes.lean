import Definitions.Def_ExpEscape

/-! The averaging step in the proof of Theorem A (ii).

For a set `B`, let `m(a)` be the area of the part of `B` in the box with lower left corner `a`, width
`1` and height `2π`. We compare the image of such a box under `ζ ↦ s + e^ζ`, a large annulus about
`s`, with an average of `m` over the annulus. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The box of width `1` and height `2π` with lower left corner `a`. -/
def pbox (a : ℂ) : Set ℂ :=
  {z | a.re ≤ z.re ∧ z.re ≤ a.re + 1 ∧ a.im < z.im ∧ z.im ≤ a.im + 2 * Real.pi}

theorem volume_rect (I J : Set ℝ) :
    volume {z : ℂ | z.re ∈ I ∧ z.im ∈ J} = volume I * volume J := by
  have h1 : {z : ℂ | z.re ∈ I ∧ z.im ∈ J} = Complex.measurableEquivRealProd ⁻¹' (I ×ˢ J) := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

theorem measurableSet_rect {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    MeasurableSet {z : ℂ | z.re ∈ I ∧ z.im ∈ J} :=
  (Complex.measurable_re hI).inter (Complex.measurable_im hJ)

theorem pbox_eq (a : ℂ) :
    pbox a = {z : ℂ | z.re ∈ Icc a.re (a.re + 1) ∧ z.im ∈ Ioc a.im (a.im + 2 * Real.pi)} := by
  ext z; simp [pbox, and_assoc]

theorem measurableSet_pbox (a : ℂ) : MeasurableSet (pbox a) := by
  rw [pbox_eq]; exact measurableSet_rect measurableSet_Icc measurableSet_Ioc

theorem volume_pbox (a : ℂ) : volume (pbox a) = ENNReal.ofReal (2 * Real.pi) := by
  rw [pbox_eq, volume_rect, Real.volume_Icc, Real.volume_Ioc]
  simp

theorem norm_sub_le_of_mem_pbox {a w : ℂ} (h : w ∈ pbox a) : ‖w - a‖ ≤ 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpi := Real.pi_lt_d2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h3.le)]
  linarith only [h2, h4, hpi]

/-- The derivative of a holomorphic map as a real linear map has determinant `|f'|²`. -/
theorem det_deriv (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply,
    ContinuousLinearMap.det]
  congr 1
  ext x
  simp [mul_comm]

/-- The density `|w - s|⁻²`. -/
noncomputable def dens2 (s w : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((‖w - s‖ ^ 2)⁻¹)

theorem measurable_dens2 (s : ℂ) : Measurable (dens2 s) := by
  unfold dens2; fun_prop

theorem injOn_exp_strip (y : ℝ) (s : ℂ) :
    InjOn (fun ζ : ℂ => s + Complex.exp ζ) {ζ : ℂ | y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi} := by
  intro ζ hζ ξ hξ h
  have h1 : Complex.exp ζ = Complex.exp ξ := by simpa using h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : ζ.im = ξ.im + n * (2 * Real.pi) := by rw [hn]; simp
  have hpi := Real.pi_pos
  have h3 : |(n : ℝ)| < 1 := by
    have h4 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith only [hζ.1, hζ.2, hξ.1, hξ.2, h2]
    rw [abs_mul, abs_of_pos (by linarith only [hpi] : 0 < 2 * Real.pi)] at h4
    exact (mul_lt_iff_lt_one_left (by linarith only [hpi])).1 h4
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h5]; simp

/-- In a strip of height `2π`, the map `ζ ↦ s + e^ζ` takes area to the measure `|w - s|⁻² dA`. -/
theorem lintegral_exp_image {y : ℝ} (s : ℂ) {T : Set ℂ} (hT : MeasurableSet T)
    (hTy : ∀ ζ ∈ T, y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi) :
    ∫⁻ w in (fun ζ : ℂ => s + Complex.exp ζ) '' T, dens2 s w = volume T := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT
    (f' := fun ζ => (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ζ)).restrictScalars ℝ)
    (fun ζ _ => (((Complex.hasDerivAt_exp ζ).const_add s).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) (InjOn.mono (s₂ := {ζ : ℂ | y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi}) (fun ζ hζ => hTy ζ hζ)
        (injOn_exp_strip y s))]
  have h1 : ∀ ζ : ℂ, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ
      (Complex.exp ζ)).restrictScalars ℝ).det| * dens2 s (s + Complex.exp ζ) = 1 := by
    intro ζ
    have h2 : 0 < ‖Complex.exp ζ‖ := norm_pos_iff.2 (Complex.exp_ne_zero ζ)
    rw [det_deriv, dens2, add_sub_cancel_left, abs_of_nonneg ((pow_pos h2 _).le),
      ← ENNReal.ofReal_mul ((pow_pos h2 _).le), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  simp [h1]

/-- The mass of an annulus. -/
theorem lintegral_annulus_le (s : ℂ) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ ≤ r₂) :
    ∫⁻ w in {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂}, dens2 s w
      ≤ ENNReal.ofReal (2 * Real.pi * Real.log (r₂ / r₁)) := by
  set T : Set ℂ := {ζ : ℂ | ζ.re ∈ Icc (Real.log r₁) (Real.log r₂) ∧
    ζ.im ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)} with hT
  have hsub : {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂} ⊆ (fun ζ : ℂ => s + Complex.exp ζ) '' T := by
    rintro w ⟨hw1, hw2⟩
    have hne : w - s ≠ 0 := norm_pos_iff.1 (h1.trans_le hw1)
    refine ⟨Complex.log (w - s), ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.log_re]
      exact ⟨Real.log_le_log h1 hw1, Real.log_le_log (h1.trans_le hw1) hw2⟩
    · have h3 := Complex.neg_pi_lt_log_im (w - s)
      have h4 := Complex.log_im_le_pi (w - s)
      exact ⟨h3, by linarith only [h4]⟩
    · simp [Complex.exp_log hne]
  calc ∫⁻ w in {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂}, dens2 s w
      ≤ ∫⁻ w in (fun ζ : ℂ => s + Complex.exp ζ) '' T, dens2 s w := lintegral_mono_set hsub
    _ = volume T := lintegral_exp_image s (measurableSet_rect measurableSet_Icc measurableSet_Ioc)
        fun ζ hζ => hζ.2
    _ = ENNReal.ofReal (2 * Real.pi * Real.log (r₂ / r₁)) := by
        rw [hT, volume_rect, Real.volume_Icc, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (by linarith only [Real.log_le_log h1 h2, h1, h2]),
          Real.log_div (by linarith only [h1, h2]) h1.ne']
        congr 1; ring

theorem measurableSet_annulus (s : ℂ) (r₁ r₂ : ℝ) :
    MeasurableSet {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂} := by
  have h : {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂} = (fun w : ℂ => ‖w - s‖) ⁻¹' Icc r₁ r₂ := by
    ext w; simp
  rw [h]
  exact (by fun_prop : Measurable fun w : ℂ => ‖w - s‖) measurableSet_Icc

theorem measurableSet_annulus_inter (s : ℂ) (r₁ r₂ : ℝ) {P : ℂ → Prop}
    (hP : MeasurableSet {w | P w}) :
    MeasurableSet {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ P w} := by
  have h : {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ P w}
      = {w : ℂ | r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂} ∩ {w | P w} := by
    ext w; simp
  rw [h]
  exact (measurableSet_annulus s r₁ r₂).inter hP

/-- An integral is an average of integrals over boxes. -/
theorem lintegral_box_average {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (2 * Real.pi) * ∫⁻ w, g w = ∫⁻ a : ℂ, ∫⁻ w in pbox a, g w := by
  have hmeas : MeasurableSet {p : ℂ × ℂ | p.2 ∈ pbox p.1} := by
    have h0 : {p : ℂ × ℂ | p.2 ∈ pbox p.1} = (fun p : ℂ × ℂ => p.2.re - p.1.re) ⁻¹' Icc 0 1 ∩
        (fun p : ℂ × ℂ => p.2.im - p.1.im) ⁻¹' Ioc 0 (2 * Real.pi) := by
      ext p
      simp only [pbox, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by exact sub_nonneg.2 h1, by linarith only [h2]⟩, by linarith only [h3], by linarith only [h4]⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4]⟩
    rw [h0]
    exact ((by fun_prop : Measurable fun p : ℂ × ℂ => p.2.re - p.1.re) measurableSet_Icc).inter
      ((by fun_prop : Measurable fun p : ℂ × ℂ => p.2.im - p.1.im) measurableSet_Ioc)
  have h1 : ∀ a : ℂ, ∫⁻ w in pbox a, g w = ∫⁻ w, ({p : ℂ × ℂ | p.2 ∈ pbox p.1}.indicator
      (fun p => g p.2)) (a, w) := by
    intro a
    rw [← lintegral_indicator (measurableSet_pbox a)]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun a w => ({p : ℂ × ℂ | p.2 ∈ pbox p.1}.indicator
      (fun p => g p.2)) (a, w)) ((hg.comp measurable_snd).indicator hmeas).aemeasurable,
    ← lintegral_const_mul _ hg]
  refine lintegral_congr fun w => ?_
  have h2 : ∀ a : ℂ, ({p : ℂ × ℂ | p.2 ∈ pbox p.1}.indicator (fun p => g p.2)) (a, w)
      = {a : ℂ | a.re ∈ Icc (w.re - 1) w.re ∧ a.im ∈ Ico (w.im - 2 * Real.pi) w.im}.indicator
        (fun _ => g w) a := by
    intro a
    have : (a, w) ∈ {p : ℂ × ℂ | p.2 ∈ pbox p.1} ↔
        a ∈ {a : ℂ | a.re ∈ Icc (w.re - 1) w.re ∧ a.im ∈ Ico (w.im - 2 * Real.pi) w.im} := by
      simp only [pbox, mem_ofPred_eq, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith only [h2], h1⟩, by linarith only [h4], h3⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h2, by linarith only [h1], h4, by linarith only [h3]⟩
    by_cases h : (a, w) ∈ {p : ℂ × ℂ | p.2 ∈ pbox p.1}
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  simp_rw [h2]
  rw [lintegral_indicator (measurableSet_rect measurableSet_Icc measurableSet_Ico), setLIntegral_const,
    volume_rect, Real.volume_Icc, Real.volume_Ico, mul_comm]
  simp

/-- The left half of an annulus whose centre is in the right half-plane carries at most half of the
mass. -/
theorem lintegral_left_le {s : ℂ} (hs : 0 ≤ s.re) (r₁ r₂ : ℝ) :
    ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ w.re < 0}, dens2 s w
      ≤ ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ 0 ≤ w.re}, dens2 s w := by
  have hmp : MeasurePreserving (fun w : ℂ => (2 * s) - w) := Measure.measurePreserving_sub_left volume (2 * s)
  have hn : ∀ w : ℂ, ‖2 * s - w - s‖ = ‖w - s‖ := by
    intro w; rw [← norm_neg]; congr 1; ring
  have hms : MeasurableSet {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ 0 ≤ w.re} :=
    measurableSet_annulus_inter s _ _ (measurableSet_le measurable_const Complex.measurable_re)
  rw [← hmp.setLIntegral_comp_preimage hms (measurable_dens2 s)]
  have h1 : ∀ w, dens2 s (2 * s - w) = dens2 s w := by intro w; simp [dens2, hn]
  simp_rw [h1]
  refine lintegral_mono_set ?_
  rintro w ⟨hw1, hw2⟩
  refine ⟨by simpa [hn] using hw1, ?_⟩
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  linarith only [hs, hw2]

/-- The part of an annulus to the right of `Re w = 2 Re s` carries at most the mass of the left part. -/
theorem lintegral_right_le (s : ℂ) (r₁ r₂ : ℝ) :
    ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ 2 * s.re < w.re}, dens2 s w
      ≤ ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ w.re < 0}, dens2 s w := by
  have hmp : MeasurePreserving (fun w : ℂ => (2 * s) - w) := Measure.measurePreserving_sub_left volume (2 * s)
  have hn : ∀ w : ℂ, ‖2 * s - w - s‖ = ‖w - s‖ := by
    intro w; rw [← norm_neg]; congr 1; ring
  have hms : MeasurableSet {w : ℂ | (r₁ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ r₂) ∧ w.re < 0} :=
    measurableSet_annulus_inter s _ _ (measurableSet_lt Complex.measurable_re measurable_const)
  rw [← hmp.setLIntegral_comp_preimage hms (measurable_dens2 s)]
  have h1 : ∀ w, dens2 s (2 * s - w) = dens2 s w := by intro w; simp [dens2, hn]
  simp_rw [h1]
  refine lintegral_mono_set ?_
  rintro w ⟨hw1, hw2⟩
  refine ⟨by simpa [hn] using hw1, ?_⟩
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  linarith only [hw2]

/-- The arithmetic at the end of the averaging step. -/
theorem average_arith {ρ m pR pL r l t : ℝ} (hu : 50 ≤ ρ) (hm0 : 0 ≤ m) (h0 : 0 ≤ pR)
    (hRL : pR ≤ pL) (h1 : pL ≤ 1) (hlr : l ≤ r) (hrl : r + l ≤ 2 * Real.pi * (1 + 14 / ρ))
    (hts : t ≤ 32 * m / ρ) :
    (1 + 24 / ρ) * (pR * r + pL * l + t) ≤ Real.pi * (pR + pL) + 1000 * (1 + m) / ρ := by
  have hρ0 : 0 < ρ := by linarith only [hu]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hpL : 0 ≤ pL := h0.trans hRL
  set x := 1 / ρ with hx
  have hx0 : 0 < x := div_pos one_pos hρ0
  have hx1 : x ≤ 1 / 50 := by rw [hx]; gcongr
  have e1 : 24 / ρ = 24 * x := by rw [hx]; ring
  have e2 : 14 / ρ = 14 * x := by rw [hx]; ring
  have e3 : 32 * m / ρ = 32 * m * x := by rw [hx]; ring
  have e4 : 1000 * (1 + m) / ρ = 1000 * (1 + m) * x := by rw [hx]; ring
  rw [e2] at hrl
  rw [e3] at hts
  rw [e1, e4]
  have h3 : pR * r + pL * l ≤ (pR + pL) / 2 * (r + l) := by
    linarith only [mul_nonneg (sub_nonneg.2 hlr) (sub_nonneg.2 hRL)]
  have h4 : pR * r + pL * l ≤ (pR + pL) * Real.pi * (1 + 14 * x) := by
    calc _ ≤ _ := h3
      _ ≤ (pR + pL) / 2 * (2 * Real.pi * (1 + 14 * x)) := by gcongr
      _ = _ := by ring
  have h5 : (pR + pL) * Real.pi ≤ 7 := by
    linarith only [hpi2, mul_le_mul_of_nonneg_right (by linarith only [hRL, h1] : pR + pL ≤ 2) hpi.le]
  have h6 : 0 ≤ (pR + pL) * Real.pi := mul_nonneg (add_nonneg h0 hpL) hpi.le
  have h7 : (1 + 24 * x) * (1 + 14 * x) ≤ 1 + 45 * x := by
    linarith only [mul_le_mul_of_nonneg_left hx1 hx0.le, hx0]
  have h8 : (1 + 24 * x) * (32 * m * x) ≤ 48 * (m * x) := by
    have : 0 ≤ m * x := mul_nonneg hm0 hx0.le
    linarith only [this, mul_le_mul_of_nonneg_left hx1 this]
  calc (1 + 24 * x) * (pR * r + pL * l + t)
      ≤ (1 + 24 * x) * ((pR + pL) * Real.pi * (1 + 14 * x) + 32 * m * x) := by gcongr
    _ = (pR + pL) * Real.pi * ((1 + 24 * x) * (1 + 14 * x)) + (1 + 24 * x) * (32 * m * x) := by ring
    _ ≤ (pR + pL) * Real.pi * (1 + 45 * x) + 48 * (m * x) := by gcongr
    _ ≤ Real.pi * (pR + pL) + 1000 * (1 + m) * x := by
        have : 0 ≤ m * x := mul_nonneg hm0 hx0.le
        linarith only [this, hx0, mul_le_mul_of_nonneg_right h5 hx0.le]

set_option maxHeartbeats 1000000 in
/-- The averaging step before the final arithmetic. Here `r`, `l` and `t` are the masses of the right
half of the annulus, of its left half, and of the exceptional boxes. -/
theorem box_average_core {B : Set ℂ} (hB : MeasurableSet B) {s : ℂ} (hs : 0 ≤ s.re) {a₀ : ℂ}
    (hu : 50 ≤ Real.exp a₀.re) {S : Set ℝ} (hS : MeasurableSet S) {m pR pL : ℝ} (hm0 : 0 ≤ m)
    (hm : volume S ≤ ENNReal.ofReal m) (h0 : 0 ≤ pR) (hpL : 0 ≤ pL)
    (hright : ∀ a : ℂ, a.re ∉ S → 0 ≤ a.re → a.re ≤ s.re + 3 * Real.exp a₀.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pR))
    (hleft : ∀ a : ℂ, a.re ∉ S → a.re < 0 → -(4 * Real.exp a₀.re) ≤ a.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pL)) :
    ∃ r l t : ℝ, l ≤ r ∧ r ≤ l + 64 * s.re / Real.exp a₀.re ∧
      r + l ≤ 2 * Real.pi * (1 + 14 / Real.exp a₀.re) ∧ t ≤ 32 * m / Real.exp a₀.re ∧
      volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
        ≤ ENNReal.ofReal ((1 + 24 / Real.exp a₀.re) * (pR * r + pL * l + t)) := by
  set ρ := Real.exp a₀.re with hρ
  have hρ0 : 0 < ρ := by linarith only [hu]
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  set e := Real.exp 1 with hedef
  set A : Set ℂ := {w | ρ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ} with hA
  set A' : Set ℂ := {w | ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8} with hA'
  have heρ : e * ρ ≤ 2.7182818286 * ρ := mul_le_mul_of_nonneg_right he2.le hρ0.le
  have heρ' : 2.7182818283 * ρ ≤ e * ρ := mul_le_mul_of_nonneg_right he1.le hρ0.le
  have hmA : MeasurableSet A := measurableSet_annulus s _ _
  have hmA' : MeasurableSet A' := measurableSet_annulus s _ _
  have hmexp : Measurable fun ζ : ℂ => s + Complex.exp ζ := by fun_prop
  have hmR : MeasurableSet {w : ℂ | 0 ≤ w.re} := measurableSet_le measurable_const Complex.measurable_re
  have hmL : MeasurableSet {w : ℂ | w.re < 0} := measurableSet_lt Complex.measurable_re measurable_const
  have hmS : MeasurableSet {w : ℂ | w.re ∈ S} := Complex.measurable_re hS
  -- Step 1: from the box to the annulus
  have step1 : volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B}) ≤ ∫⁻ w, (A ∩ B).indicator (dens2 s) w := by
    change volume (pbox a₀ ∩ (fun ζ : ℂ => s + Complex.exp ζ) ⁻¹' B) ≤ _
    rw [lintegral_indicator (hmA.inter hB),
      ← lintegral_exp_image (y := a₀.im) s ((measurableSet_pbox a₀).inter (hmexp hB))
        fun ζ hζ => ⟨hζ.1.2.2.1, hζ.1.2.2.2⟩]
    refine lintegral_mono_set ?_
    rintro _ ⟨ζ, ⟨hζ1, hζ2⟩, rfl⟩
    refine ⟨?_, hζ2⟩
    change ρ ≤ ‖s + Complex.exp ζ - s‖ ∧ ‖s + Complex.exp ζ - s‖ ≤ e * ρ
    rw [add_sub_cancel_left, Complex.norm_exp]
    refine ⟨Real.exp_le_exp.2 hζ1.1, ?_⟩
    rw [hρ, hedef, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hζ1.2.1])
  -- Step 2: the average over boxes
  set V : ℂ → ℝ≥0∞ := fun a => {w : ℂ | 0 ≤ w.re}.indicator (fun _ => ENNReal.ofReal (2 * Real.pi * pR)) a
    + {w : ℂ | w.re < 0}.indicator (fun _ => ENNReal.ofReal (2 * Real.pi * pL)) a
    + {w : ℂ | w.re ∈ S}.indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) a with hV
  have hball : ∀ a w : ℂ, w ∈ pbox a → |‖w - s‖ - ‖a - s‖| ≤ 8 := by
    intro a w hw
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact norm_sub_le_of_mem_pbox hw
  have step2 : ∀ a : ℂ, ∫⁻ w in pbox a, (A ∩ B).indicator (dens2 s) w
      ≤ A'.indicator (fun a => ENNReal.ofReal (1 + 24 / ρ) * (dens2 s a * V a)) a := by
    intro a
    by_cases ha : a ∈ A'
    · rw [indicator_of_mem ha]
      have hVa : volume (pbox a ∩ B) ≤ V a := by
        by_cases haS : a.re ∈ S
        · refine (measure_mono inter_subset_left).trans ?_
          rw [volume_pbox, hV]
          have : a ∈ {w : ℂ | w.re ∈ S} := haS
          simp only [indicator_of_mem this]
          exact le_add_self
        · rcases le_or_gt 0 a.re with h | h
          · have h3 : a.re ≤ s.re + 3 * ρ := by
              have h4 := (Complex.re_le_norm (a - s)).trans ha.2
              rw [Complex.sub_re] at h4
              linarith only [hu, heρ, h4]
            refine (hright a haS h h3).trans ?_
            have : a ∈ {w : ℂ | 0 ≤ w.re} := h
            simp only [hV, indicator_of_mem this, add_assoc]
            exact le_self_add
          · have h3 : -(4 * ρ) ≤ a.re := by
              have h4 := (abs_le.1 (Complex.abs_re_le_norm (a - s))).1
              rw [Complex.sub_re] at h4
              have h5 := ha.2
              linarith only [hs, hu, heρ, h4, h5]
            refine (hleft a haS h h3).trans ?_
            have : a ∈ {w : ℂ | w.re < 0} := h
            simp only [hV, indicator_of_mem this]
            exact le_add_right le_add_self
      have hr0 : 0 < ‖a - s‖ := lt_of_lt_of_le (by linarith only [hu]) ha.1
      have hpt : ∀ w ∈ pbox a, (A ∩ B).indicator (dens2 s) w
          ≤ B.indicator (fun _ => ENNReal.ofReal (1 + 24 / ρ) * dens2 s a) w := by
        intro w hw
        by_cases hwAB : w ∈ A ∩ B
        · rw [indicator_of_mem hwAB, indicator_of_mem hwAB.2, dens2, dens2,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := (abs_le.1 (hball a w hw)).1
          have ht : ρ ≤ ‖w - s‖ := hwAB.1.1
          have ht0 : 0 < ‖w - s‖ := by linarith only [hu, ht]
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos ht0 _) (pow_pos hr0 _), one_mul]
          have h4 : ‖a - s‖ ^ 2 ≤ (‖w - s‖ + 8) ^ 2 := by gcongr; linarith only [h3]
          refine h4.trans ?_
          have h5 : 24 / ρ * ‖w - s‖ ^ 2 ≥ 24 * ‖w - s‖ := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hρ0]
            linarith only [mul_le_mul_of_nonneg_left ht ht0.le]
          linarith only [h5, ht, hu]
        · rw [indicator_of_notMem hwAB]; exact bot_le
      calc ∫⁻ w in pbox a, (A ∩ B).indicator (dens2 s) w
          ≤ ∫⁻ w in pbox a, B.indicator (fun _ => ENNReal.ofReal (1 + 24 / ρ) * dens2 s a) w :=
            setLIntegral_mono' (measurableSet_pbox a) hpt
        _ = ENNReal.ofReal (1 + 24 / ρ) * dens2 s a * volume (pbox a ∩ B) := by
            rw [lintegral_indicator hB, setLIntegral_const, Measure.restrict_apply hB, inter_comm]
        _ ≤ ENNReal.ofReal (1 + 24 / ρ) * dens2 s a * V a := mul_le_mul' le_rfl hVa
        _ = _ := by rw [mul_assoc]
    · rw [indicator_of_notMem ha, nonpos_iff_eq_zero]
      rw [setLIntegral_congr_fun (measurableSet_pbox a) (g := fun _ => 0), lintegral_zero]
      intro w hw
      refine indicator_of_notMem (fun hwAB => ha ?_) _
      have h3 := abs_le.1 (hball a w hw)
      exact ⟨by linarith [hwAB.1.1], by linarith [hwAB.1.2]⟩
  -- Step 3: the three masses
  have hmV : Measurable V := by
    rw [hV]
    exact ((measurable_const.indicator hmR).add (measurable_const.indicator hmL)).add
      (measurable_const.indicator hmS)
  set νR := ∫⁻ w in {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ 0 ≤ w.re}, dens2 s w with hνR
  set νL := ∫⁻ w in {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re < 0}, dens2 s w with hνL
  set νS := ∫⁻ w in {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re ∈ S}, dens2 s w with hνS
  have hpart : ∀ (T : Set ℂ) (c : ℝ≥0∞), MeasurableSet T →
      ∫⁻ a in A', dens2 s a * T.indicator (fun _ => c) a = c * ∫⁻ a in A' ∩ T, dens2 s a := by
    intro T c hT
    have h3 : ∀ a, dens2 s a * T.indicator (fun _ => c) a = T.indicator (fun a => c * dens2 s a) a := by
      intro a
      by_cases h : a ∈ T
      · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    simp_rw [h3]
    rw [lintegral_indicator hT, Measure.restrict_restrict hT, lintegral_const_mul _ (measurable_dens2 s),
      inter_comm]
  have step3 : ∫⁻ a in A', dens2 s a * V a = ENNReal.ofReal (2 * Real.pi * pR) * νR
      + ENNReal.ofReal (2 * Real.pi * pL) * νL + ENNReal.ofReal (2 * Real.pi) * νS := by
    simp only [hV, mul_add]
    rw [lintegral_add_left, lintegral_add_left, hpart _ _ hmR, hpart _ _ hmL, hpart _ _ hmS]
    · rfl
    · exact (measurable_dens2 s).mul (measurable_const.indicator hmR)
    · exact ((measurable_dens2 s).mul (measurable_const.indicator hmR)).add
        ((measurable_dens2 s).mul (measurable_const.indicator hmL))
  have hsum : νR + νL ≤ ENNReal.ofReal (2 * Real.pi * (1 + 14 / ρ)) := by
    have h3 : νR + νL = ∫⁻ w in A', dens2 s w := by
      have h4 := lintegral_inter_add_sdiff (μ := volume) (dens2 s) A' hmR
      rw [← h4]
      congr 1
      rw [hνL]; congr 2
      ext w; simp [hA']
    rw [h3]
    refine (lintegral_annulus_le s (by linarith only [hu]) (by linarith only [hu, heρ'])).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : (e * ρ + 8) / (ρ - 8) ≤ e * (1 + 14 / ρ) := by
      rw [div_le_iff₀ (by linarith only [hu])]
      have h6 : 14 / ρ * ρ = 14 := by field_simp
      have h7 : 14 / ρ ≤ 14 / 50 := by gcongr
      have h8 : e * (1 + 14 / ρ) * (ρ - 8) = e * ρ + e * (6 - 8 * (14 / ρ)) := by
        calc e * (1 + 14 / ρ) * (ρ - 8) = e * ρ + e * (14 / ρ * ρ - 8 - 8 * (14 / ρ)) := by ring
          _ = _ := by rw [h6]; ring
      rw [h8]
      linarith only [mul_le_mul_of_nonneg_left h7 (by linarith only [he1] : 0 ≤ e), he1]
    have h9 : Real.log ((e * ρ + 8) / (ρ - 8)) ≤ 1 + 14 / ρ := by
      refine (Real.log_le_log (div_pos (by linarith only [hu, heρ']) (by linarith only [hu])) h5).trans ?_
      rw [Real.log_mul (by linarith only [he1]) (by positivity), hedef, Real.log_exp]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 14 / ρ)
      linarith only [this]
    gcongr
  have hLR : νL ≤ νR := lintegral_left_le hs _ _
  have hstrip : ∀ (S : Set ℝ) (m : ℝ), MeasurableSet S → 0 ≤ m → volume S ≤ ENNReal.ofReal m →
      ∫⁻ w in {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re ∈ S}, dens2 s w
        ≤ ENNReal.ofReal (32 * m / ρ) := by
    intro S m hS hm0 hm
    set Q : Set ℂ := {z : ℂ | z.re ∈ S ∧ z.im ∈ Icc (s.im - 4 * ρ) (s.im + 4 * ρ)} with hQ
    have h3 : {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re ∈ S} ⊆ Q := by
      rintro w ⟨⟨_, hw2⟩, hw3⟩
      have h4 := abs_le.1 (Complex.abs_im_le_norm (w - s))
      rw [Complex.sub_im] at h4
      exact ⟨hw3, by linarith only [h4.1, hu, heρ, hw2], by linarith only [h4.2, hu, heρ, hw2]⟩
    have hmT : MeasurableSet {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re ∈ S} :=
      measurableSet_annulus_inter s _ _ (Complex.measurable_re hS)
    calc _ ≤ ∫⁻ _ in {w : ℂ | (ρ - 8 ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ + 8) ∧ w.re ∈ S},
          ENNReal.ofReal (4 / ρ ^ 2) := by
          refine setLIntegral_mono' hmT fun w hw => ENNReal.ofReal_le_ofReal ?_
          have h5 : ρ / 2 ≤ ‖w - s‖ := by linarith only [hw.1.1, hu]
          rw [inv_eq_one_div, div_le_div_iff₀ (by have : 0 < ‖w - s‖ := by linarith only [hu, h5]
                                                  exact pow_pos this _) (by positivity)]
          nlinarith only [h5, hu]
      _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * volume Q := by
          rw [setLIntegral_const]; gcongr
      _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * (ENNReal.ofReal m * ENNReal.ofReal (8 * ρ)) := by
          rw [hQ, volume_rect, Real.volume_Icc]
          gcongr
          linarith only
      _ = ENNReal.ofReal (32 * m / ρ) := by
          rw [← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
  have hνSle : νS ≤ ENNReal.ofReal (32 * m / ρ) := hstrip S m hS hm0 hm
  -- the right half has the mass of the left half, up to a strip
  have hRL' : νR ≤ νL + ENNReal.ofReal (64 * s.re / ρ) := by
    have h3 := hstrip (Icc 0 (2 * s.re)) (2 * s.re) measurableSet_Icc (by linarith only [hs])
      (by rw [Real.volume_Icc, sub_zero])
    rw [show 32 * (2 * s.re) / ρ = 64 * s.re / ρ by ring] at h3
    refine le_trans ?_ (add_le_add (lintegral_right_le s (ρ - 8) (e * ρ + 8)) h3)
    refine (lintegral_mono_set ?_).trans (lintegral_union_le _ _ _)
    rintro w ⟨hw1, hw2⟩
    rcases le_or_gt w.re (2 * s.re) with h4 | h4
    · exact Or.inr ⟨hw1, hw2, h4⟩
    · exact Or.inl ⟨hw1, h4⟩
  -- Step 4: to real numbers
  have hRt : νR ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsum)
  have hLt : νL ≠ ∞ := ne_top_of_le_ne_top hRt hLR
  have hSt : νS ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hνSle
  set r := νR.toReal with hr
  set l := νL.toReal with hl
  set t := νS.toReal with ht
  have er : νR = ENNReal.ofReal r := (ENNReal.ofReal_toReal hRt).symm
  have el : νL = ENNReal.ofReal l := (ENNReal.ofReal_toReal hLt).symm
  have et : νS = ENNReal.ofReal t := (ENNReal.ofReal_toReal hSt).symm
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hlr : l ≤ r := ENNReal.toReal_mono hRt hLR
  have hrl : r + l ≤ 2 * Real.pi * (1 + 14 / ρ) := by
    rw [er, el, ← ENNReal.ofReal_add hr0 hl0] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
  have hts : t ≤ 32 * m / ρ := by
    rw [et] at hνSle
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg Nat.ofNat_pos.le hm0) hρ0.le)).1 hνSle
  have hfinal : ENNReal.ofReal (2 * Real.pi) * volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
      ≤ ENNReal.ofReal (2 * Real.pi * ((1 + 24 / ρ) * (pR * r + pL * l + t))) := by
    have hmi : Measurable ((A ∩ B).indicator (dens2 s)) := (measurable_dens2 s).indicator (hmA.inter hB)
    calc ENNReal.ofReal (2 * Real.pi) * volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
        ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ w, (A ∩ B).indicator (dens2 s) w := mul_le_mul' le_rfl step1
      _ = ∫⁻ a : ℂ, ∫⁻ w in pbox a, (A ∩ B).indicator (dens2 s) w := lintegral_box_average hmi
      _ ≤ ∫⁻ a : ℂ, A'.indicator (fun a => ENNReal.ofReal (1 + 24 / ρ) * (dens2 s a * V a)) a :=
          lintegral_mono step2
      _ = ENNReal.ofReal (1 + 24 / ρ) * ∫⁻ a in A', dens2 s a * V a := by
          rw [lintegral_indicator hmA']
          exact lintegral_const_mul (f := fun a => dens2 s a * V a) _ ((measurable_dens2 s).mul hmV)
      _ = _ := by
          rw [step3, er, el, et, ← ENNReal.ofReal_mul (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le h0), ← ENNReal.ofReal_mul (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hpL),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le h0) hr0) (mul_nonneg (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hpL) hl0),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le h0) hr0) (mul_nonneg (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hpL) hl0)) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le ht0), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h2pi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hfinal
  refine ⟨r, l, t, hlr, ?_, hrl, hts, (ENNReal.mul_le_mul_iff_right h2pi ENNReal.ofReal_ne_top).1 hfinal⟩
  have h3 : 0 ≤ 64 * s.re / ρ := div_nonneg (mul_nonneg Nat.ofNat_pos.le hs) hρ0.le
  rw [er, el, ← ENNReal.ofReal_add hl0 h3] at hRL'
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hl0 h3)).1 hRL'

/-- **The averaging step.** Suppose that `s` is in the right half-plane, and that `B` fills at most the
fraction `pR` of every box in the right half-plane and at most the fraction `pL` of every box in the
left half-plane, except for boxes whose real part is in a set `S` of length at most `m`. Then the
image of a box under `ζ ↦ s + e^ζ` meets `B` in at most the fraction `(pR + pL) / 2`, up to a small
error. -/
theorem box_average_bdd {B : Set ℂ} (hB : MeasurableSet B) {s : ℂ} (hs : 0 ≤ s.re) {a₀ : ℂ}
    (hu : 50 ≤ Real.exp a₀.re) {S : Set ℝ} (hS : MeasurableSet S) {m pR pL : ℝ} (hm0 : 0 ≤ m)
    (hm : volume S ≤ ENNReal.ofReal m) (h0 : 0 ≤ pR) (hRL : pR ≤ pL) (h1 : pL ≤ 1)
    (hright : ∀ a : ℂ, a.re ∉ S → 0 ≤ a.re → a.re ≤ s.re + 3 * Real.exp a₀.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pR))
    (hleft : ∀ a : ℂ, a.re ∉ S → a.re < 0 → -(4 * Real.exp a₀.re) ≤ a.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pL)) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
      ≤ ENNReal.ofReal (Real.pi * (pR + pL) + 1000 * (1 + m) / Real.exp a₀.re) := by
  obtain ⟨r, l, t, hlr, -, hrl, hts, h⟩ :=
    box_average_core hB hs hu hS hm0 hm h0 (h0.trans hRL) hright hleft
  exact h.trans (ENNReal.ofReal_le_ofReal (average_arith hu hm0 h0 hRL h1 hlr hrl hts))

/-- The averaging step for bounds `pR` and `pL` in any order. The error now contains the distance of the
centre from the imaginary axis. -/
theorem box_average_sym {B : Set ℂ} (hB : MeasurableSet B) {s : ℂ} (hs : 0 ≤ s.re) {a₀ : ℂ}
    (hu : 50 ≤ Real.exp a₀.re) {S : Set ℝ} (hS : MeasurableSet S) {m pR pL : ℝ} (hm0 : 0 ≤ m)
    (hm : volume S ≤ ENNReal.ofReal m) (h0 : 0 ≤ pR) (hpL : 0 ≤ pL) (hR1 : pR ≤ 1) (h1 : pL ≤ 1)
    (hright : ∀ a : ℂ, a.re ∉ S → 0 ≤ a.re → a.re ≤ s.re + 3 * Real.exp a₀.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pR))
    (hleft : ∀ a : ℂ, a.re ∉ S → a.re < 0 → -(4 * Real.exp a₀.re) ≤ a.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pL)) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
      ≤ ENNReal.ofReal (Real.pi * (pR + pL) + 1000 * (1 + (m + 2 * s.re)) / Real.exp a₀.re) := by
  obtain ⟨r, l, t, hlr, hrl', hrl, hts, h⟩ := box_average_core hB hs hu hS hm0 hm h0 hpL hright hleft
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hρ0 : 0 < Real.exp a₀.re := Real.exp_pos _
  have hs' : 0 ≤ 64 * s.re / Real.exp a₀.re := div_nonneg (mul_nonneg Nat.ofNat_pos.le hs) hρ0.le
  have hts' : t + 64 * s.re / Real.exp a₀.re ≤ 32 * (m + 2 * s.re) / Real.exp a₀.re := by
    have : 32 * (m + 2 * s.re) / Real.exp a₀.re = 32 * m / Real.exp a₀.re + 64 * s.re / Real.exp a₀.re := by ring
    linarith only [this, hts]
  rcases le_total pR pL with hRL | hRL
  · exact average_arith hu (by linarith only [hm0, hs]) h0 hRL h1 hlr hrl (by linarith only [hts', hs'])
  · -- exchange the two halves, at the cost of the strip
    have h2 := average_arith (t := t + 64 * s.re / Real.exp a₀.re) hu (by linarith only [hm0, hs] : 0 ≤ m + 2 * s.re)
      hpL hRL hR1 hlr hrl hts'
    rw [add_comm pL pR] at h2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
    have h3 : (pR - pL) * (r - l) ≤ 1 * (64 * s.re / Real.exp a₀.re) :=
      mul_le_mul (by linarith only [hR1, hpL]) (by linarith only [hrl']) (sub_nonneg.2 hlr) zero_le_one
    linarith only [h3, mul_nonneg (sub_nonneg.2 hRL) (sub_nonneg.2 hlr)]

/-- The same without the upper bound on the boxes to the right. -/
theorem box_average {B : Set ℂ} (hB : MeasurableSet B) {s : ℂ} (hs : 0 ≤ s.re) {a₀ : ℂ}
    (hu : 50 ≤ Real.exp a₀.re) {S : Set ℝ} (hS : MeasurableSet S) {m pR pL : ℝ} (hm0 : 0 ≤ m)
    (hm : volume S ≤ ENNReal.ofReal m) (h0 : 0 ≤ pR) (hRL : pR ≤ pL) (h1 : pL ≤ 1)
    (hright : ∀ a : ℂ, a.re ∉ S → 0 ≤ a.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pR))
    (hleft : ∀ a : ℂ, a.re ∉ S → a.re < 0 → -(4 * Real.exp a₀.re) ≤ a.re →
      volume (pbox a ∩ B) ≤ ENNReal.ofReal (2 * Real.pi * pL)) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B})
      ≤ ENNReal.ofReal (Real.pi * (pR + pL) + 1000 * (1 + m) / Real.exp a₀.re) :=
  box_average_bdd hB hs hu hS hm0 hm h0 hRL h1 (fun a h2 h3 _ => hright a h2 h3) hleft

end ExpEscape
