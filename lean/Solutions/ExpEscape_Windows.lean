import Solutions.ExpEscape_Shift

/-! Averages over wide boxes.

The version of the averaging step that is used below the critical speed: the boxes have width `L`, the
annulus is centred at `0`, and the bound on the right is larger than the bound on the left. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The box of width `L` and height `2π` with lower left corner `a`. -/
def wbox (L : ℝ) (a : ℂ) : Set ℂ :=
  {z | z.re ∈ Icc a.re (a.re + L) ∧ z.im ∈ Ioc a.im (a.im + 2 * Real.pi)}

theorem measurableSet_wbox (L : ℝ) (a : ℂ) : MeasurableSet (wbox L a) :=
  measurableSet_rect measurableSet_Icc measurableSet_Ioc

theorem volume_wbox {L : ℝ} (hL : 0 ≤ L) (a : ℂ) :
    volume (wbox L a) = ENNReal.ofReal (2 * Real.pi * L) := by
  rw [wbox, volume_rect, Real.volume_Icc, Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith only [hL])]
  congr 1; ring

theorem norm_sub_le_of_mem_wbox {L : ℝ} {a w : ℂ} (h : w ∈ wbox L a) : ‖w - a‖ ≤ L + 7 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hpi := Real.pi_lt_d2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (by linarith only [h1]), abs_of_nonneg (sub_nonneg.2 h3.le)]
  linarith only [h2, h4, hpi]

/-- An integral is an average of integrals over wide boxes. -/
theorem lintegral_wbox_average {g : ℂ → ℝ≥0∞} (hg : Measurable g) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal (2 * Real.pi * L) * ∫⁻ w, g w = ∫⁻ a : ℂ, ∫⁻ w in wbox L a, g w := by
  have hmeas : MeasurableSet {p : ℂ × ℂ | p.2 ∈ wbox L p.1} := by
    have h0 : {p : ℂ × ℂ | p.2 ∈ wbox L p.1} = (fun p : ℂ × ℂ => p.2.re - p.1.re) ⁻¹' Icc 0 L ∩
        (fun p : ℂ × ℂ => p.2.im - p.1.im) ⁻¹' Ioc 0 (2 * Real.pi) := by
      ext p
      simp only [wbox, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩, by linarith only [h3], by linarith only [h4]⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩, by linarith only [h3], by linarith only [h4]⟩
    rw [h0]
    exact ((by fun_prop : Measurable fun p : ℂ × ℂ => p.2.re - p.1.re) measurableSet_Icc).inter
      ((by fun_prop : Measurable fun p : ℂ × ℂ => p.2.im - p.1.im) measurableSet_Ioc)
  have h1 : ∀ a : ℂ, ∫⁻ w in wbox L a, g w = ∫⁻ w, ({p : ℂ × ℂ | p.2 ∈ wbox L p.1}.indicator
      (fun p => g p.2)) (a, w) := by
    intro a
    rw [← lintegral_indicator (measurableSet_wbox L a)]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun a w => ({p : ℂ × ℂ | p.2 ∈ wbox L p.1}.indicator
      (fun p => g p.2)) (a, w)) ((hg.comp measurable_snd).indicator hmeas).aemeasurable,
    ← lintegral_const_mul _ hg]
  refine lintegral_congr fun w => ?_
  have h2 : ∀ a : ℂ, ({p : ℂ × ℂ | p.2 ∈ wbox L p.1}.indicator (fun p => g p.2)) (a, w)
      = {a : ℂ | a.re ∈ Icc (w.re - L) w.re ∧ a.im ∈ Ico (w.im - 2 * Real.pi) w.im}.indicator
        (fun _ => g w) a := by
    intro a
    have : (a, w) ∈ {p : ℂ × ℂ | p.2 ∈ wbox L p.1} ↔
        a ∈ {a : ℂ | a.re ∈ Icc (w.re - L) w.re ∧ a.im ∈ Ico (w.im - 2 * Real.pi) w.im} := by
      simp only [wbox, mem_ofPred_eq, mem_Icc, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith only [h2], h1⟩, by linarith only [h4], h3⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, by linarith only [h1]⟩, h4, by linarith only [h3]⟩
    by_cases h : (a, w) ∈ {p : ℂ × ℂ | p.2 ∈ wbox L p.1}
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  simp_rw [h2]
  rw [lintegral_indicator (measurableSet_rect measurableSet_Icc measurableSet_Ico), setLIntegral_const,
    volume_rect, Real.volume_Icc, Real.volume_Ico, mul_comm, ← ENNReal.ofReal_mul (by linarith only [hL])]
  congr 2; ring

/-- The two halves of an annulus centred at `0` have the same mass. -/
theorem lintegral_halves_eq (r₁ r₂ : ℝ) :
    ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ r₂) ∧ w.re < 0}, dens2 0 w
      = ∫⁻ w in {w : ℂ | (r₁ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ r₂) ∧ 0 < w.re}, dens2 0 w := by
  have hmp : MeasurePreserving (fun w : ℂ => (0 : ℂ) - w) := Measure.measurePreserving_sub_left volume 0
  have hms : MeasurableSet {w : ℂ | (r₁ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ r₂) ∧ 0 < w.re} :=
    measurableSet_annulus_inter 0 _ _ (measurableSet_lt measurable_const Complex.measurable_re)
  rw [← hmp.setLIntegral_comp_preimage hms (measurable_dens2 0)]
  have h1 : ∀ w, dens2 0 (0 - w) = dens2 0 w := by intro w; simp [dens2]
  simp_rw [h1]
  congr 2
  ext w; simp

/-- The arithmetic at the end of the averaging step. -/
theorem average_arith' {x y pR pL n t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 7) (hy : 0 ≤ y)
    (h0 : 0 ≤ pL) (h1 : 0 ≤ pR) (h2 : pR + pL ≤ 8) (hn : n ≤ Real.pi * (1 + 2 * x)) (ht : t ≤ 32 * y) :
    (1 + 3 * x) * (pR * n + pL * n + t) ≤ Real.pi * (pR + pL) + 200 * x + 50 * y := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have h3 : pR * n + pL * n ≤ (pR + pL) * (Real.pi * (1 + 2 * x)) := by
    rw [← add_mul]; gcongr
  have h4 : 0 ≤ (pR + pL) * Real.pi := mul_nonneg (add_nonneg h1 h0) hpi.le
  have h5 : (pR + pL) * Real.pi ≤ 26 := by
    linarith only [hpi2, mul_le_mul_of_nonneg_right h2 hpi.le]
  calc (1 + 3 * x) * (pR * n + pL * n + t)
      ≤ (1 + 3 * x) * ((pR + pL) * (Real.pi * (1 + 2 * x)) + 32 * y) := by gcongr
    _ = (pR + pL) * Real.pi * ((1 + 3 * x) * (1 + 2 * x)) + (1 + 3 * x) * (32 * y) := by ring
    _ ≤ (pR + pL) * Real.pi * (1 + 6 * x) + 50 * y :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left hx1 hx0, hx0]) h4)
          (by linarith only [mul_le_mul_of_nonneg_right hx1 hy, hy])
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h5 hx0, hx0]

set_option maxHeartbeats 1600000 in
/-- **The averaging step, below the critical speed.** Suppose that `Z` fills at most the fraction `pR` of
every wide box in the right half-plane and at most the fraction `pL` of every wide box in the left
half-plane, except for boxes whose left side is in a set `S` of length at most `m`. Then the image of a
box under `exp` meets `Z` in at most the fraction `(pR + pL) / 2`, up to a small error. -/
theorem wbox_average {Z : Set ℂ} (hZ : MeasurableSet Z) {a₀ : ℂ} {L : ℝ} (hL : 0 < L)
    (hu : 7 * (L + 7) ≤ Real.exp a₀.re) {S : Set ℝ} (hS : MeasurableSet S) (h0S : (0 : ℝ) ∈ S)
    {m pR pL : ℝ} (hm0 : 0 ≤ m) (hm : volume S ≤ ENNReal.ofReal m) (h0 : 0 ≤ pL) (h1 : 0 ≤ pR)
    (h2 : pR + pL ≤ 8)
    (hright : ∀ a : ℂ, a.re ∉ S → 0 < a.re → a.re ≤ 4 * Real.exp a₀.re →
      volume (wbox L a ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi * L * pR))
    (hleft : ∀ a : ℂ, a.re ∉ S → a.re < 0 → -(4 * Real.exp a₀.re) ≤ a.re →
      volume (wbox L a ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi * L * pL)) :
    volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ Z})
      ≤ ENNReal.ofReal (Real.pi * (pR + pL) + 200 * ((L + 7) / Real.exp a₀.re)
        + 50 * (m / Real.exp a₀.re)) := by
  set ρ := Real.exp a₀.re with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  set e := Real.exp 1 with hedef
  set D := L + 7 with hD
  have hD0 : 7 < D := by linarith only [hL]
  set x := D / ρ with hx
  have hx0 : 0 < x := div_pos (Nat.ofNat_pos.trans hD0) hρ0
  have hx1 : x ≤ 1 / 7 := by rw [hx, div_le_div_iff₀ hρ0 (by norm_num)]; linarith only [hu]
  have hxρ : x * ρ = D := by rw [hx]; field_simp
  have heρ : e * ρ ≤ 2.7182818286 * ρ := mul_le_mul_of_nonneg_right he2.le hρ0.le
  have heρ' : 2.7182818283 * ρ ≤ e * ρ := mul_le_mul_of_nonneg_right he1.le hρ0.le
  set A : Set ℂ := {w | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ} with hA
  set A' : Set ℂ := {w | ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D} with hA'
  have hmA : MeasurableSet A := measurableSet_annulus 0 _ _
  have hmA' : MeasurableSet A' := measurableSet_annulus 0 _ _
  have hmR : MeasurableSet {w : ℂ | 0 < w.re} := measurableSet_lt measurable_const Complex.measurable_re
  have hmL : MeasurableSet {w : ℂ | w.re < 0} := measurableSet_lt Complex.measurable_re measurable_const
  have hmS : MeasurableSet {w : ℂ | w.re ∈ S} := Complex.measurable_re hS
  set c := ENNReal.ofReal (2 * Real.pi * L) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  -- Step 1: from the box to the annulus
  have step1 : volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ∫⁻ w, (A ∩ Z).indicator (dens2 0) w := by
    rw [lintegral_indicator (hmA.inter hZ)]
    have := volume_exp_preimage_le hZ 0 a₀
    simpa only [zero_add] using this
  -- Step 2: the average over boxes
  set V : ℂ → ℝ≥0∞ := fun a => {w : ℂ | 0 < w.re}.indicator (fun _ => ENNReal.ofReal pR) a
    + {w : ℂ | w.re < 0}.indicator (fun _ => ENNReal.ofReal pL) a
    + {w : ℂ | w.re ∈ S}.indicator (fun _ => 1) a with hV
  have hball : ∀ a w : ℂ, w ∈ wbox L a → |‖w - 0‖ - ‖a - 0‖| ≤ D := by
    intro a w hw
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact norm_sub_le_of_mem_wbox hw
  have step2 : ∀ a : ℂ, ∫⁻ w in wbox L a, (A ∩ Z).indicator (dens2 0) w
      ≤ A'.indicator (fun a => ENNReal.ofReal (1 + 3 * x) * (dens2 0 a * (c * V a))) a := by
    intro a
    by_cases ha : a ∈ A'
    · rw [indicator_of_mem ha]
      have hre := abs_le.1 (Complex.abs_re_le_norm (a - 0))
      rw [sub_zero] at hre
      have ha2 : ‖a‖ ≤ e * ρ + D := by simpa using ha.2
      have hVa : volume (wbox L a ∩ Z) ≤ c * V a := by
        by_cases haS : a.re ∈ S
        · refine (measure_mono inter_subset_left).trans ?_
          rw [volume_wbox hL.le]
          have : a ∈ {w : ℂ | w.re ∈ S} := haS
          simp only [hV, indicator_of_mem this, mul_add, mul_one]
          exact le_add_self
        · rcases lt_trichotomy a.re 0 with h | h | h
          · refine (hleft a haS h (by linarith only [hre.1, hL, hu, hx0, hx1, heρ, ha2])).trans ?_
            have : a ∈ {w : ℂ | w.re < 0} := h
            rw [ENNReal.ofReal_mul (by positivity)]
            simp only [hV, indicator_of_mem this]
            gcongr
            exact le_add_right le_add_self
          · exact absurd (h ▸ h0S) haS
          · refine (hright a haS h (by linarith only [hre.2, hL, hu, hx0, hx1, heρ, ha2])).trans ?_
            have : a ∈ {w : ℂ | 0 < w.re} := h
            rw [ENNReal.ofReal_mul (by positivity)]
            simp only [hV, indicator_of_mem this, add_assoc]
            gcongr
            exact le_self_add
      have hr0 : 0 < ‖a - 0‖ := lt_of_lt_of_le (by linarith only [hL, hu, hx0, hx1]) ha.1
      have hpt : ∀ w ∈ wbox L a, (A ∩ Z).indicator (dens2 0) w
          ≤ Z.indicator (fun _ => ENNReal.ofReal (1 + 3 * x) * dens2 0 a) w := by
        intro w hw
        by_cases hwAB : w ∈ A ∩ Z
        · rw [indicator_of_mem hwAB, indicator_of_mem hwAB.2, dens2, dens2,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := (abs_le.1 (hball a w hw)).1
          have ht : ρ ≤ ‖w - 0‖ := hwAB.1.1
          have ht0 : 0 < ‖w - 0‖ := by linarith only [hL, hu, hx0, hx1, ht]
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos ht0 _) (pow_pos hr0 _), one_mul]
          have h4 : ‖a - 0‖ ≤ (1 + x) * ‖w - 0‖ := by
            linarith only [h3, hxρ, mul_le_mul_of_nonneg_left ht hx0.le]
          calc ‖a - 0‖ ^ 2 ≤ ((1 + x) * ‖w - 0‖) ^ 2 := by gcongr
            _ = (1 + x) ^ 2 * ‖w - 0‖ ^ 2 := by ring
            _ ≤ (1 + 3 * x) * ‖w - 0‖ ^ 2 := by gcongr; linarith only [mul_le_mul_of_nonneg_left hx1 hx0.le, hx0]
        · rw [indicator_of_notMem hwAB]; exact bot_le
      calc ∫⁻ w in wbox L a, (A ∩ Z).indicator (dens2 0) w
          ≤ ∫⁻ w in wbox L a, Z.indicator (fun _ => ENNReal.ofReal (1 + 3 * x) * dens2 0 a) w :=
            setLIntegral_mono' (measurableSet_wbox L a) hpt
        _ = ENNReal.ofReal (1 + 3 * x) * dens2 0 a * volume (wbox L a ∩ Z) := by
            rw [lintegral_indicator hZ, setLIntegral_const, Measure.restrict_apply hZ, inter_comm]
        _ ≤ ENNReal.ofReal (1 + 3 * x) * dens2 0 a * (c * V a) := mul_le_mul' le_rfl hVa
        _ = _ := by rw [mul_assoc]
    · rw [indicator_of_notMem ha, nonpos_iff_eq_zero]
      rw [setLIntegral_congr_fun (measurableSet_wbox L a) (g := fun _ => 0), lintegral_zero]
      intro w hw
      refine indicator_of_notMem (fun hwAB => ha ?_) _
      have h3 := abs_le.1 (hball a w hw)
      exact ⟨by linarith [hwAB.1.1], by linarith [hwAB.1.2]⟩
  -- Step 3: the three masses
  have hmV : Measurable V := by
    rw [hV]
    exact ((measurable_const.indicator hmR).add (measurable_const.indicator hmL)).add
      (measurable_const.indicator hmS)
  set νR := ∫⁻ w in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ 0 < w.re}, dens2 0 w with hνR
  set νL := ∫⁻ w in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ w.re < 0}, dens2 0 w with hνL
  set νS := ∫⁻ w in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ w.re ∈ S}, dens2 0 w with hνS
  have hpart : ∀ (T : Set ℂ) (c : ℝ≥0∞), MeasurableSet T →
      ∫⁻ a in A', dens2 0 a * T.indicator (fun _ => c) a = c * ∫⁻ a in A' ∩ T, dens2 0 a := by
    intro T c hT
    have h3 : ∀ a, dens2 0 a * T.indicator (fun _ => c) a = T.indicator (fun a => c * dens2 0 a) a := by
      intro a
      by_cases h : a ∈ T
      · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    simp_rw [h3]
    rw [lintegral_indicator hT, Measure.restrict_restrict hT, lintegral_const_mul _ (measurable_dens2 0),
      inter_comm]
  have step3 : ∫⁻ a in A', dens2 0 a * V a = ENNReal.ofReal pR * νR
      + ENNReal.ofReal pL * νL + 1 * νS := by
    simp only [hV, mul_add]
    rw [lintegral_add_left, lintegral_add_left, hpart _ _ hmR, hpart _ _ hmL, hpart _ _ hmS]
    · rfl
    · exact (measurable_dens2 0).mul (measurable_const.indicator hmR)
    · exact ((measurable_dens2 0).mul (measurable_const.indicator hmR)).add
        ((measurable_dens2 0).mul (measurable_const.indicator hmL))
  have hLR : νL = νR := lintegral_halves_eq _ _
  have hsum : νR + νR ≤ ENNReal.ofReal (2 * Real.pi * (1 + 2 * x)) := by
    have h3 : νR + νL ≤ ∫⁻ w in A', dens2 0 w := by
      have h4 := lintegral_inter_add_sdiff (μ := volume) (dens2 0) A' hmR
      rw [← h4]
      refine add_le_add le_rfl (lintegral_mono_set ?_)
      rintro w ⟨hw1, hw2⟩
      exact ⟨hw1, not_lt.2 hw2.le⟩
    rw [hLR] at h3
    refine h3.trans ((lintegral_annulus_le 0 (by linarith only [hL, hu, hx0, hx1]) (by linarith only [hL, hu, hx0, hx1, heρ'])).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have h5 : (e * ρ + D) / (ρ - D) ≤ e * (1 + 2 * x) := by
      rw [div_le_iff₀ (by linarith only [hL, hu, hx0, hx1]), ← hxρ]
      have h6 : e * ρ + x * ρ ≤ e * ((1 + 2 * x) * (1 - x)) * ρ := by
        have h8 : 0 ≤ e - 1 - 2 * (e * x) := by
          linarith only [he1, mul_le_mul_of_nonneg_left hx1 (by linarith only [he1] : 0 ≤ e)]
        have h7 : e + x ≤ e * ((1 + 2 * x) * (1 - x)) := by
          linarith only [mul_nonneg hx0.le h8]
        linarith only [mul_le_mul_of_nonneg_right h7 hρ0.le]
      linarith only [show e * (1 + 2 * x) * (ρ - x * ρ) = e * ((1 + 2 * x) * (1 - x)) * ρ by ring, h6]
    have h9 : Real.log ((e * ρ + D) / (ρ - D)) ≤ 1 + 2 * x := by
      refine (Real.log_le_log (div_pos (by linarith only [hL, hu, hx0, hx1, heρ']) (by linarith only [hL, hu, hx0, hx1])) h5).trans ?_
      rw [Real.log_mul (by linarith only [he1, hx0, hx1]) (by positivity), hedef, Real.log_exp]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * x)
      linarith only [this]
    gcongr
  have hνSle : νS ≤ ENNReal.ofReal (32 * (m / ρ)) := by
    set Q : Set ℂ := {z : ℂ | z.re ∈ S ∧ z.im ∈ Icc (-(4 * ρ)) (4 * ρ)} with hQ
    have h3 : {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ w.re ∈ S} ⊆ Q := by
      rintro w ⟨⟨_, hw2⟩, hw3⟩
      have h4 := abs_le.1 (Complex.abs_im_le_norm w)
      rw [sub_zero] at hw2
      exact ⟨hw3, by linarith only [h4.1, hL, hu, hx0, hx1, heρ, hw2], by linarith only [h4.2, hL, hu, hx0, hx1, heρ, hw2]⟩
    have hmT : MeasurableSet {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ w.re ∈ S} :=
      measurableSet_annulus_inter 0 _ _ hmS
    calc νS ≤ ∫⁻ _ in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D) ∧ w.re ∈ S},
          ENNReal.ofReal (4 / ρ ^ 2) := by
          refine setLIntegral_mono' hmT fun w hw => ENNReal.ofReal_le_ofReal ?_
          have h5 : ρ / 2 ≤ ‖w - 0‖ := by linarith only [hw.1.1, hL, hu, hx0, hx1]
          rw [inv_eq_one_div, div_le_div_iff₀ (by have : 0 < ‖w - 0‖ := by linarith only [hL, hu, hx0, hx1, h5]
                                                  exact pow_pos this _) (by positivity)]
          nlinarith only [h5, hρ0]
      _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * volume Q := by
          rw [setLIntegral_const]; gcongr
      _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * (ENNReal.ofReal m * ENNReal.ofReal (8 * ρ)) := by
          rw [hQ, volume_rect, Real.volume_Icc]
          gcongr
          linarith only
      _ = ENNReal.ofReal (32 * (m / ρ)) := by
          rw [← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
  -- Step 4: assembly
  have hνRt : νR ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsum)
  have hνSt : νS ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hνSle
  have hn : νR.toReal ≤ Real.pi * (1 + 2 * x) := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rw [ENNReal.toReal_add hνRt hνRt, ENNReal.toReal_ofReal (by positivity)] at h3
    linarith only [h3]
  have ht : νS.toReal ≤ 32 * (m / ρ) := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνSle
    rwa [ENNReal.toReal_ofReal (mul_nonneg Nat.ofNat_pos.le (div_nonneg hm0 hρ0.le))] at h3
  have hfin : c * volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ Z})
      ≤ c * (ENNReal.ofReal (1 + 3 * x) * (ENNReal.ofReal pR * νR + ENNReal.ofReal pL * νL + 1 * νS)) := by
    calc c * volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ Z})
        ≤ c * ∫⁻ w, (A ∩ Z).indicator (dens2 0) w := mul_le_mul' le_rfl step1
      _ = ∫⁻ a : ℂ, ∫⁻ w in wbox L a, (A ∩ Z).indicator (dens2 0) w :=
          lintegral_wbox_average ((measurable_dens2 0).indicator (hmA.inter hZ)) hL.le
      _ ≤ ∫⁻ a : ℂ, A'.indicator (fun a => ENNReal.ofReal (1 + 3 * x) * (dens2 0 a * (c * V a))) a :=
          lintegral_mono step2
      _ = ∫⁻ a in A', ENNReal.ofReal (1 + 3 * x) * c * (dens2 0 a * V a) := by
          rw [lintegral_indicator hmA']
          refine lintegral_congr fun a => ?_
          ring
      _ = ENNReal.ofReal (1 + 3 * x) * c * ∫⁻ a in A', dens2 0 a * V a :=
          lintegral_const_mul _ ((measurable_dens2 0).mul hmV)
      _ = _ := by rw [step3]; ring
  have hfin2 := (ENNReal.mul_le_mul_iff_right hc0 hct).1 hfin
  refine hfin2.trans ?_
  rw [hLR, ← ENNReal.ofReal_toReal hνRt, ← ENNReal.ofReal_toReal hνSt, one_mul,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (average_arith' hx0.le hx1 (div_nonneg hm0 hρ0.le) h0 h1 h2 hn ht)

end ExpEscape
