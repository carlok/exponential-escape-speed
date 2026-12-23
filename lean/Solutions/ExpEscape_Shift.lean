import Solutions.ExpEscape_Boxes

/-! Moving the centre of an annulus.

If `|s|` is small compared with the radius, the image of a box under `ζ ↦ s + e^ζ` meets a set in almost
the same fraction as its image under `exp`. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- From a box to an annulus. -/
theorem volume_exp_preimage_le {B : Set ℂ} (hB : MeasurableSet B) (s a₀ : ℂ) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ B}) ≤
      ∫⁻ w in {w : ℂ | Real.exp a₀.re ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ Real.exp 1 * Real.exp a₀.re} ∩ B,
        dens2 s w := by
  have hmexp : Measurable fun ζ : ℂ => s + Complex.exp ζ := by fun_prop
  change volume (pbox a₀ ∩ (fun ζ : ℂ => s + Complex.exp ζ) ⁻¹' B) ≤ _
  rw [← lintegral_exp_image (y := a₀.im) s ((measurableSet_pbox a₀).inter (hmexp hB))
      fun ζ hζ => ⟨hζ.1.2.2.1, hζ.1.2.2.2⟩]
  refine lintegral_mono_set ?_
  rintro _ ⟨ζ, ⟨hζ1, hζ2⟩, rfl⟩
  refine ⟨?_, hζ2⟩
  change _ ≤ ‖s + Complex.exp ζ - s‖ ∧ ‖s + Complex.exp ζ - s‖ ≤ _
  rw [add_sub_cancel_left, Complex.norm_exp]
  refine ⟨Real.exp_le_exp.2 hζ1.1, ?_⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [hζ1.2.1])

/-- Every nonzero number has a logarithm in a given strip of height `2π`. -/
theorem exists_exp_eq (y : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ ζ : ℂ, Complex.exp ζ = w ∧ y < ζ.im ∧ ζ.im ≤ y + 2 * Real.pi ∧ ζ.re = Real.log ‖w‖ := by
  have hpi := Real.two_pi_pos
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc hpi (Complex.log w).im y
  refine ⟨Complex.log w + n * (2 * Real.pi * Complex.I), ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_periodic.int_mul n, Complex.exp_log hw]
  · have := hn.1
    simp at this ⊢
    exact this
  · have := hn.2
    simp at this ⊢
    exact this
  · simp [Complex.log_re]

/-- From an annulus centred at `0` to a box. -/
theorem lintegral_le_volume_exp_preimage {B : Set ℂ} (hB : MeasurableSet B) (a₀ : ℂ) :
    ∫⁻ w in {w : ℂ | Real.exp a₀.re ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp a₀.re} ∩ B, dens2 0 w
      ≤ volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ B}) := by
  have hmexp : Measurable fun ζ : ℂ => Complex.exp ζ := by fun_prop
  change _ ≤ volume (pbox a₀ ∩ (fun ζ : ℂ => Complex.exp ζ) ⁻¹' B)
  rw [← lintegral_exp_image (y := a₀.im) 0 ((measurableSet_pbox a₀).inter (hmexp hB))
      fun ζ hζ => ⟨hζ.1.2.2.1, hζ.1.2.2.2⟩]
  refine lintegral_mono_set ?_
  rintro w ⟨⟨hw1, hw2⟩, hwB⟩
  rw [sub_zero] at hw1 hw2
  have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw1
  obtain ⟨ζ, h1, h2, h3, h4⟩ := exists_exp_eq a₀.im (norm_pos_iff.1 hw0)
  refine ⟨ζ, ⟨⟨?_, ?_, h2, h3⟩, ?_⟩, by simp [h1]⟩
  · rw [h4]; exact (Real.le_log_iff_exp_le hw0).2 hw1
  · rw [h4, Real.log_le_iff_le_exp hw0, add_comm, Real.exp_add]; exact hw2
  · change Complex.exp ζ ∈ B
    rwa [h1]

theorem volume_pbox_inter_le (a : ℂ) (T : Set ℂ) :
    volume (pbox a ∩ T) ≤ ENNReal.ofReal (2 * Real.pi) :=
  (measure_mono inter_subset_left).trans (volume_pbox a).le

set_option maxHeartbeats 1000000 in
/-- Moving the centre from `s` to `0` costs at most a multiple of `|s| / ρ`. -/
theorem shift_box {Z : Set ℂ} (hZ : MeasurableSet Z) {s a : ℂ} (hs : 8 * ‖s‖ ≤ Real.exp a.re) :
    volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ Z}) ≤ volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
      + ENNReal.ofReal (2 * Real.pi * (8 * (‖s‖ / Real.exp a.re))) := by
  set ρ := Real.exp a.re with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hpi := Real.pi_pos
  set e := Real.exp 1 with hedef
  set x := ‖s‖ / ρ with hx
  have hx0 : 0 ≤ x := div_nonneg (norm_nonneg _) hρ0.le
  have hx1 : x ≤ 1 / 8 := by rw [hx, div_le_div_iff₀ hρ0 (by norm_num)]; linarith only [hs]
  have hxρ : x * ρ = ‖s‖ := by rw [hx]; field_simp
  have heρ' : 2.7182818283 * ρ ≤ e * ρ := mul_le_mul_of_nonneg_right he1.le hρ0.le
  set A : Set ℂ := {w | ρ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ} with hA
  set A₀ : Set ℂ := {w | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ} with hA₀
  set A₁ : Set ℂ := {w | ρ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ ρ + x * ρ} with hA₁
  set A₂ : Set ℂ := {w | e * ρ - x * ρ ≤ ‖w - s‖ ∧ ‖w - s‖ ≤ e * ρ} with hA₂
  have hmA₀ : MeasurableSet A₀ := measurableSet_annulus 0 _ _
  have hcover : A ∩ Z ⊆ (A ∩ (A₀ ∩ Z)) ∪ (A₁ ∪ A₂) := by
    rintro w ⟨hw, hwZ⟩
    have h1 := abs_le.1 (abs_norm_sub_norm_le w (w - s))
    rw [sub_sub_cancel] at h1
    by_cases h2 : w ∈ A₀
    · exact Or.inl ⟨hw, h2, hwZ⟩
    · refine Or.inr ?_
      by_cases h3 : ρ ≤ ‖w‖
      · have h4 : e * ρ < ‖w‖ := by
          by_contra h5
          exact h2 ⟨by rwa [sub_zero], by rw [sub_zero]; exact not_lt.1 h5⟩
        exact Or.inr ⟨by linarith only [h1.2, hxρ, h4], hw.2⟩
      · push Not at h3
        exact Or.inl ⟨hw.1, by linarith only [h1.1, hxρ, h3]⟩
  have t1 : ∫⁻ w in A ∩ (A₀ ∩ Z), dens2 s w
      ≤ ENNReal.ofReal (1 + 3 * x) * volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) := by
    calc ∫⁻ w in A ∩ (A₀ ∩ Z), dens2 s w
        ≤ ∫⁻ w in A ∩ (A₀ ∩ Z), ENNReal.ofReal (1 + 3 * x) * dens2 0 w := by
          refine setLIntegral_mono' ((measurableSet_annulus s _ _).inter (hmA₀.inter hZ))
            fun w hw => ?_
          rw [dens2, dens2, ← ENNReal.ofReal_mul ((add_pos_of_pos_of_nonneg one_pos (mul_nonneg Nat.ofNat_pos.le hx0)).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht : ρ ≤ ‖w - s‖ := hw.1.1
          have ht0 : 0 < ‖w - s‖ := hρ0.trans_le ht
          have h0 : 0 < ‖w - 0‖ := hρ0.trans_le hw.2.1.1
          have h1 := abs_le.1 (abs_norm_sub_norm_le w (w - s))
          rw [sub_sub_cancel] at h1
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos ht0 _) (pow_pos h0 _), one_mul]
          have h4 : ‖w - 0‖ ≤ (1 + x) * ‖w - s‖ := by 
            rw [sub_zero]; linarith only [h1.2, hxρ, mul_le_mul_of_nonneg_left ht hx0]
          calc ‖w - 0‖ ^ 2 ≤ ((1 + x) * ‖w - s‖) ^ 2 := by gcongr
            _ = (1 + x) ^ 2 * ‖w - s‖ ^ 2 := by ring
            _ ≤ (1 + 3 * x) * ‖w - s‖ ^ 2 := by gcongr; linarith only [mul_le_mul_of_nonneg_left hx1 hx0, hx0]
      _ ≤ ∫⁻ w in A₀ ∩ Z, ENNReal.ofReal (1 + 3 * x) * dens2 0 w := lintegral_mono_set inter_subset_right
      _ = ENNReal.ofReal (1 + 3 * x) * ∫⁻ w in A₀ ∩ Z, dens2 0 w :=
          lintegral_const_mul _ (measurable_dens2 0)
      _ ≤ _ := by gcongr; exact lintegral_le_volume_exp_preimage hZ a
  have t2 : ∫⁻ w in A₁, dens2 s w ≤ ENNReal.ofReal (2 * Real.pi * x) := by
    refine (lintegral_annulus_le s hρ0 (le_add_of_nonneg_right (mul_nonneg hx0 hρ0.le))).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (ρ + x * ρ) / ρ = 1 + x := by field_simp
    rw [h1]
    have := Real.log_le_sub_one_of_pos (by exact add_pos_of_pos_of_nonneg one_pos hx0 : 0 < 1 + x)
    gcongr
    linarith only [this]
  have t3 : ∫⁻ w in A₂, dens2 s w ≤ ENNReal.ofReal (2 * Real.pi * (2 * x)) := by
    refine (lintegral_annulus_le s (by linarith only [hs, hxρ, heρ', hρ0]) (by linarith only [mul_nonneg hx0 hρ0.le])).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 < e - x := by linarith only [he1, hx1]
    have h1 : (e * ρ) / (e * ρ - x * ρ) = e / (e - x) := by
      rw [← sub_mul, mul_div_mul_right _ _ hρ0.ne']
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [he1] : 0 < e) h0)
    have h3 : e / (e - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h0]
      linarith only [mul_nonneg hx0 (by linarith only [he1, hx1] : 0 ≤ 2 * e - 1 - 2 * x)]
    gcongr
    linarith only [h2, h3]
  have hE := volume_pbox_inter_le a {ζ | Complex.exp ζ ∈ Z}
  calc volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ Z})
      ≤ ∫⁻ w in A ∩ Z, dens2 s w := volume_exp_preimage_le hZ s a
    _ ≤ ∫⁻ w in (A ∩ (A₀ ∩ Z)) ∪ (A₁ ∪ A₂), dens2 s w := lintegral_mono_set hcover
    _ ≤ (∫⁻ w in A ∩ (A₀ ∩ Z), dens2 s w) + ((∫⁻ w in A₁, dens2 s w) + ∫⁻ w in A₂, dens2 s w) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ ENNReal.ofReal (1 + 3 * x) * volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
        + (ENNReal.ofReal (2 * Real.pi * x) + ENNReal.ofReal (2 * Real.pi * (2 * x))) :=
        add_le_add t1 (add_le_add t2 t3)
    _ = volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
        + (ENNReal.ofReal (3 * x) * volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
          + (ENNReal.ofReal (2 * Real.pi * x) + ENNReal.ofReal (2 * Real.pi * (2 * x)))) := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg Nat.ofNat_pos.le hx0), ENNReal.ofReal_one, add_mul, one_mul, add_assoc]
    _ ≤ volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
        + (ENNReal.ofReal (3 * x) * ENNReal.ofReal (2 * Real.pi)
          + (ENNReal.ofReal (2 * Real.pi * x) + ENNReal.ofReal (2 * Real.pi * (2 * x)))) := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hE) le_rfl)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg Nat.ofNat_pos.le hx0), ← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hx0) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg Nat.ofNat_pos.le hx0)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg Nat.ofNat_pos.le hx0) (mul_pos Nat.ofNat_pos hpi).le) (add_nonneg (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hx0) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg Nat.ofNat_pos.le hx0)))]
        gcongr
        nlinarith only [mul_nonneg hpi.le hx0, hpi, hx0]

/-- A sum of truncated exponentials is logarithmic in its first term. -/
theorem sum_min_le (N : ℕ) : ∀ K : ℝ, 0 ≤ K →
    ∑ j ∈ Finset.range N, min 1 (K * Real.exp (-(j : ℝ))) ≤ 3 * Real.log (1 + Real.exp 1 * K) := by
  have he1 := Real.exp_one_gt_d9
  induction N with
  | zero =>
    intro K hK
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hK)))
  | succ N ih =>
    intro K hK
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := ih (K * Real.exp (-1)) (mul_nonneg hK (Real.exp_pos _).le)
    have h2 : Real.exp 1 * (K * Real.exp (-1)) = K := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    rw [h2] at h1
    rw [Finset.sum_range_succ']
    have h3 : ∑ k ∈ Finset.range N, min 1 (K * Real.exp (-((k + 1 : ℕ) : ℝ)))
        = ∑ k ∈ Finset.range N, min 1 (K * Real.exp (-1) * Real.exp (-(k : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 3
      push_cast; ring
    rw [h3]
    have h4 : min 1 (K * Real.exp (-((0 : ℕ) : ℝ))) = min 1 K := by simp
    rw [h4]
    -- one step
    have h5 : min 1 K ≤ 3 * (Real.log (1 + Real.exp 1 * K) - Real.log (1 + K)) := by
      rw [← Real.log_div ((add_pos_of_pos_of_nonneg one_pos (mul_nonneg h0.le hK)).ne') ((add_pos_of_pos_of_nonneg one_pos hK).ne')]
      set q := (1 + Real.exp 1 * K) / (1 + K) with hq
      have hq0 : 0 < q := by positivity
      have h6 := Real.one_sub_inv_le_log_of_pos hq0
      have h7 : 1 - q⁻¹ = (Real.exp 1 - 1) * K / (1 + Real.exp 1 * K) := by
        rw [hq, inv_div]; field_simp; ring
      have h8 : min 1 K ≤ 3 * ((Real.exp 1 - 1) * K / (1 + Real.exp 1 * K)) := by
        rw [← mul_div_assoc, le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h0.le hK))]
        rcases le_total 1 K with h | h
        · rw [min_eq_left h]; linarith only [h, mul_le_mul_of_nonneg_right he1.le hK]
        · rw [min_eq_right h]
          linarith only [mul_nonneg (mul_nonneg h0.le hK) (sub_nonneg.2 h),
            mul_le_mul_of_nonneg_right he1.le hK, hK]
      linarith only [h6, h7, h8]
    linarith only [h1, h5]

end ExpEscape
