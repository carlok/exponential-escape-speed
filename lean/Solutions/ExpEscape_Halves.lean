import Solutions.ExpEscape_Frac

/-! One step of the averaging for a completely invariant set, as an integral over the right half of an
annulus plus a bound for the left half. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The mass of a vertical strip in a slightly enlarged annulus. -/
theorem lintegral_strip_le {ρ D m : ℝ} (hρ : 0 < ρ) (hD : 7 * D ≤ ρ) {S : Set ℝ}
    (hS : MeasurableSet S) (hm0 : 0 ≤ m) (hm : volume S ≤ ENNReal.ofReal m) :
    ∫⁻ w in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ + D) ∧ w.re ∈ S}, dens2 0 w
      ≤ ENNReal.ofReal (32 * (m / ρ)) := by
  have he2 := Real.exp_one_lt_d9
  have heρ : Real.exp 1 * ρ ≤ 2.7182818286 * ρ := mul_le_mul_of_nonneg_right he2.le hρ.le
  have hmS : MeasurableSet {w : ℂ | w.re ∈ S} := Complex.measurable_re hS
  set Q : Set ℂ := {z : ℂ | z.re ∈ S ∧ z.im ∈ Icc (-(4 * ρ)) (4 * ρ)} with hQ
  have h3 : {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ + D) ∧ w.re ∈ S} ⊆ Q := by
    rintro w ⟨⟨_, hw2⟩, hw3⟩
    have h4 := abs_le.1 (Complex.abs_im_le_norm w)
    rw [sub_zero] at hw2
    exact ⟨hw3, by linarith only [h4.1, hρ, hD, heρ, hw2], by linarith only [h4.2, hρ, hD, heρ, hw2]⟩
  have hmT : MeasurableSet {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ + D) ∧ w.re ∈ S} :=
    measurableSet_annulus_inter 0 _ _ hmS
  calc _ ≤ ∫⁻ _ in {w : ℂ | (ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ + D) ∧ w.re ∈ S},
        ENNReal.ofReal (4 / ρ ^ 2) := by
        refine setLIntegral_mono' hmT fun w hw => ENNReal.ofReal_le_ofReal ?_
        have h5 : ρ / 2 ≤ ‖w - 0‖ := by linarith only [hw.1.1, hρ, hD]
        have h6 : 0 < ‖w - 0‖ := by linarith only [hρ, h5]
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos h6 _) (pow_pos hρ _)]
        nlinarith only [h5, hρ]
    _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * volume Q := by
        rw [setLIntegral_const]; gcongr
    _ ≤ ENNReal.ofReal (4 / ρ ^ 2) * (ENNReal.ofReal m * ENNReal.ofReal (8 * ρ)) := by
        rw [hQ, volume_rect, Real.volume_Icc]
        gcongr
        linarith only
    _ = ENNReal.ofReal (32 * (m / ρ)) := by
        rw [← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

set_option maxHeartbeats 1000000 in
/-- **The averaging step on a half of the annulus.** If `E` fills at most the fraction `V a` of the wide
box at `a`, for `a` in `H`, then the mass of `E ∩ H` in the annulus is at most the mean of `V`. -/
theorem half_average {E H : Set ℂ} (hE : MeasurableSet E) (hH : MeasurableSet H) {ρ L : ℝ} (hL : 0 < L)
    (hu : 7 * (L + 7) ≤ ρ) {V : ℂ → ℝ≥0∞} (hVm : Measurable V) (hV1 : ∀ a, V a ≤ 1)
    (hV : ∀ a ∈ H, ‖a‖ ≤ 4 * ρ → volume (wbox L a ∩ E) ≤ ENNReal.ofReal (2 * Real.pi * L) * V a)
    (hHb : ∀ a, ∀ w ∈ wbox L a, w ∈ H → a ∈ H ∨ a.re ∈ Icc (-L) 0) :
    ∫⁻ w in {w : ℂ | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ} ∩ (E ∩ H), dens2 0 w
      ≤ (∫⁻ a in {w : ℂ | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * ρ} ∩ H, dens2 0 a * V a)
        + ENNReal.ofReal (100 * ((L + 7) / ρ)) := by
  have hρ0 : 0 < ρ := by linarith only [hL, hu]
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  set e := Real.exp 1 with hedef
  set D := L + 7 with hD
  have hD0 : 7 < D := by linarith only [hL]
  have heρ : e * ρ ≤ 2.7182818286 * ρ := mul_le_mul_of_nonneg_right he2.le hρ0.le
  have heρ' : 2.7182818283 * ρ ≤ e * ρ := mul_le_mul_of_nonneg_right he1.le hρ0.le
  set x := D / ρ with hx
  have hx0 : 0 < x := div_pos (Nat.ofNat_pos.trans hD0) hρ0
  have hx1 : x ≤ 1 / 7 := by rw [hx, div_le_div_iff₀ hρ0 (by norm_num)]; linarith only [hu]
  have hxρ : x * ρ = D := by rw [hx]; field_simp
  set A : Set ℂ := {w | ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ} with hA
  set A' : Set ℂ := {w | ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D} with hA'
  set A₁ : Set ℂ := {w | ρ - D ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ ρ} with hA₁
  set A₂ : Set ℂ := {w | e * ρ ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ e * ρ + D} with hA₂
  have hmA : MeasurableSet A := measurableSet_annulus 0 _ _
  have hmA' : MeasurableSet A' := measurableSet_annulus 0 _ _
  set S : Set ℂ := {w : ℂ | w.re ∈ Icc (-L) 0} with hS
  have hmS : MeasurableSet S := Complex.measurable_re measurableSet_Icc
  set c := ENNReal.ofReal (2 * Real.pi * L) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact (ENNReal.ofReal_pos.2 (mul_pos (mul_pos Nat.ofNat_pos hpi) hL)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmd := measurable_dens2 0
  set V' : ℂ → ℝ≥0∞ := fun a => H.indicator V a + S.indicator (fun _ => 1) a with hV'
  have hmV' : Measurable V' := (hVm.indicator hH).add (measurable_const.indicator hmS)
  have hball : ∀ a w : ℂ, w ∈ wbox L a → |‖w - 0‖ - ‖a - 0‖| ≤ D := by
    intro a w hw
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact norm_sub_le_of_mem_wbox hw
  have step2 : ∀ a : ℂ, ∫⁻ w in wbox L a, (A ∩ (E ∩ H)).indicator (dens2 0) w
      ≤ A'.indicator (fun a => ENNReal.ofReal (1 + 3 * x) * (dens2 0 a * (c * V' a))) a := by
    intro a
    by_cases ha : a ∈ A'
    · rw [indicator_of_mem ha]
      have ha2 : ‖a‖ ≤ e * ρ + D := by simpa using ha.2
      have hVa : volume (wbox L a ∩ (E ∩ H)) ≤ c * V' a := by
        by_cases haH : a ∈ H
        · refine (measure_mono (inter_subset_inter_right _ inter_subset_left)).trans
            ((hV a haH (by linarith only [hL, hu, heρ, hx0, hx1, ha2])).trans ?_)
          simp only [hV', indicator_of_mem haH]
          gcongr
          exact le_self_add
        · rcases (wbox L a ∩ (E ∩ H)).eq_empty_or_nonempty with h | ⟨w, hw1, hw2⟩
          · rw [h, measure_empty]; exact bot_le
          · have h1 : a ∈ S := (hHb a w hw1 hw2.2).resolve_left haH
            refine (measure_mono inter_subset_left).trans ?_
            rw [volume_wbox hL.le]
            simp only [hV', indicator_of_mem h1, mul_add, mul_one]
            exact le_add_self
      have hr0 : 0 < ‖a - 0‖ := lt_of_lt_of_le (by linarith only [hL, hu, hx0, hx1]) ha.1
      have hpt : ∀ w ∈ wbox L a, (A ∩ (E ∩ H)).indicator (dens2 0) w
          ≤ (E ∩ H).indicator (fun _ => ENNReal.ofReal (1 + 3 * x) * dens2 0 a) w := by
        intro w hw
        by_cases hwAB : w ∈ A ∩ (E ∩ H)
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
            _ ≤ (1 + 3 * x) * ‖w - 0‖ ^ 2 := by
              gcongr; linarith only [mul_le_mul_of_nonneg_left hx1 hx0.le, hx0]
        · rw [indicator_of_notMem hwAB]; exact bot_le
      calc ∫⁻ w in wbox L a, (A ∩ (E ∩ H)).indicator (dens2 0) w
          ≤ ∫⁻ w in wbox L a, (E ∩ H).indicator (fun _ => ENNReal.ofReal (1 + 3 * x) * dens2 0 a) w :=
            setLIntegral_mono' (measurableSet_wbox L a) hpt
        _ = ENNReal.ofReal (1 + 3 * x) * dens2 0 a * volume (wbox L a ∩ (E ∩ H)) := by
            rw [lintegral_indicator (hE.inter hH), setLIntegral_const,
              Measure.restrict_apply (hE.inter hH), inter_comm]
        _ ≤ ENNReal.ofReal (1 + 3 * x) * dens2 0 a * (c * V' a) := mul_le_mul' le_rfl hVa
        _ = _ := by rw [mul_assoc]
    · rw [indicator_of_notMem ha, nonpos_iff_eq_zero]
      rw [setLIntegral_congr_fun (measurableSet_wbox L a) (g := fun _ => 0), lintegral_zero]
      intro w hw
      refine indicator_of_notMem (fun hwAB => ha ?_) _
      have h3 := abs_le.1 (hball a w hw)
      exact ⟨by linarith [hwAB.1.1], by linarith [hwAB.1.2]⟩
  -- the average
  have hfin : ∫⁻ w in A ∩ (E ∩ H), dens2 0 w
      ≤ ENNReal.ofReal (1 + 3 * x) * ∫⁻ a in A', dens2 0 a * V' a := by
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 ?_
    rw [← lintegral_indicator (hmA.inter (hE.inter hH))]
    calc c * ∫⁻ w, (A ∩ (E ∩ H)).indicator (dens2 0) w
        = ∫⁻ a : ℂ, ∫⁻ w in wbox L a, (A ∩ (E ∩ H)).indicator (dens2 0) w :=
          lintegral_wbox_average (hmd.indicator (hmA.inter (hE.inter hH))) hL.le
      _ ≤ ∫⁻ a : ℂ, A'.indicator (fun a => ENNReal.ofReal (1 + 3 * x) * (dens2 0 a * (c * V' a))) a :=
          lintegral_mono step2
      _ = ∫⁻ a in A', c * ENNReal.ofReal (1 + 3 * x) * (dens2 0 a * V' a) := by
          rw [lintegral_indicator hmA']
          refine lintegral_congr fun a => ?_
          ring
      _ = c * ENNReal.ofReal (1 + 3 * x) * ∫⁻ a in A', dens2 0 a * V' a :=
          lintegral_const_mul _ (hmd.mul hmV')
      _ = _ := by rw [mul_assoc]
  -- the parts of the average
  have hring1 : ∫⁻ a in A₁, dens2 0 a ≤ ENNReal.ofReal (2 * Real.pi * (2 * x)) := by
    refine (lintegral_annulus_le 0 (by linarith only [hL, hu, hx0, hx1]) (by linarith only [hL, hx0, hx1])).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 < ρ - D := by linarith only [hL, hu, hx0, hx1]
    have h2 := Real.log_le_sub_one_of_pos (div_pos hρ0 h1)
    have h3 : ρ / (ρ - D) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h1, ← hxρ]
      linarith only [mul_le_mul_of_nonneg_right hx1 (mul_pos hx0 hρ0).le, mul_pos hx0 hρ0]
    gcongr
    linarith only [h2, h3]
  have hring2 : ∫⁻ a in A₂, dens2 0 a ≤ ENNReal.ofReal (2 * Real.pi * x) := by
    refine (lintegral_annulus_le 0 (by linarith only [hL, hu, heρ', hx0, hx1]) (by linarith only [hL, hx0, hx1])).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 < e * ρ := by linarith only [hL, hu, heρ', hx0, hx1]
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hL, hu, heρ', hx0, hx1] : 0 < e * ρ + D) h1)
    have h3 : (e * ρ + D) / (e * ρ) ≤ 1 + x := by
      rw [div_le_iff₀ h1, ← hxρ]
      linarith only [mul_le_mul_of_nonneg_right he1.le (mul_pos hx0 hρ0).le, mul_pos hx0 hρ0]
    gcongr
    linarith only [h2, h3]
  have hstrip : ∫⁻ a in A' ∩ S, dens2 0 a ≤ ENNReal.ofReal (32 * x) := by
    have h1 := lintegral_strip_le hρ0 (D := D) hu (S := Icc (-L) 0) measurableSet_Icc
      hL.le (by rw [Real.volume_Icc, zero_sub, neg_neg])
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    rw [hx]; gcongr; linarith only [hx0, hx1]
  have hmain : ∫⁻ a in A', dens2 0 a * V' a ≤ (∫⁻ a in A ∩ H, dens2 0 a * V a)
      + (ENNReal.ofReal (2 * Real.pi * (2 * x)) + ENNReal.ofReal (2 * Real.pi * x)
        + ENNReal.ofReal (32 * x)) := by
    have h1 : ∫⁻ a in A', dens2 0 a * V' a
        = (∫⁻ a in A' ∩ H, dens2 0 a * V a) + ∫⁻ a in A' ∩ S, dens2 0 a := by
      simp only [hV', mul_add]
      rw [lintegral_add_left (f := fun a => dens2 0 a * H.indicator V a) (hmd.mul (hVm.indicator hH))]
      congr 1
      · rw [inter_comm, ← Measure.restrict_restrict hH, ← lintegral_indicator hH]
        refine lintegral_congr fun a => ?_
        by_cases h : a ∈ H <;> simp [h]
      · rw [inter_comm, ← Measure.restrict_restrict hmS, ← lintegral_indicator hmS]
        refine lintegral_congr fun a => ?_
        by_cases h : a ∈ S <;> simp [h]
    have h2 : A' ∩ H ⊆ (A ∩ H) ∪ (A₁ ∪ A₂) := by
      rintro w ⟨⟨h3, h4⟩, h5⟩
      by_cases h6 : ρ ≤ ‖w - 0‖
      · by_cases h7 : ‖w - 0‖ ≤ e * ρ
        · exact Or.inl ⟨⟨h6, h7⟩, h5⟩
        · exact Or.inr (Or.inr ⟨(not_le.1 h7).le, h4⟩)
      · exact Or.inr (Or.inl ⟨h3, (not_le.1 h6).le⟩)
    have h3 : ∀ T : Set ℂ, ∫⁻ a in T, dens2 0 a * V a ≤ ∫⁻ a in T, dens2 0 a := fun T =>
      lintegral_mono fun a => mul_le_of_le_one_right bot_le (hV1 a)
    rw [h1, ← add_assoc]
    refine add_le_add ?_ hstrip
    calc ∫⁻ a in A' ∩ H, dens2 0 a * V a ≤ ∫⁻ a in (A ∩ H) ∪ (A₁ ∪ A₂), dens2 0 a * V a :=
          lintegral_mono_set h2
      _ ≤ (∫⁻ a in A ∩ H, dens2 0 a * V a) + ((∫⁻ a in A₁, dens2 0 a * V a) + ∫⁻ a in A₂, dens2 0 a * V a) :=
          (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
      _ ≤ _ := add_le_add le_rfl (add_le_add ((h3 _).trans hring1) ((h3 _).trans hring2))
  have htot : ∫⁻ a in A ∩ H, dens2 0 a * V a ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc _ ≤ ∫⁻ a in A, dens2 0 a := (lintegral_mono fun a => mul_le_of_le_one_right bot_le (hV1 a)).trans
          (lintegral_mono_set inter_subset_left)
      _ ≤ _ := by
          refine (lintegral_annulus_le 0 hρ0 (by linarith only [hL, hu, heρ', hx0, hx1])).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          rw [mul_div_assoc, div_self hρ0.ne', mul_one, hedef, Real.log_exp, mul_one]
  have hsum3 : ENNReal.ofReal (2 * Real.pi * (2 * x)) + ENNReal.ofReal (2 * Real.pi * x)
      + ENNReal.ofReal (32 * x) ≤ ENNReal.ofReal (52 * x) := by
    rw [← ENNReal.ofReal_add ((mul_pos (mul_pos Nat.ofNat_pos hpi) (mul_pos Nat.ofNat_pos hx0)).le) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (by linarith only [mul_le_mul_of_nonneg_right hpi2.le hx0.le, hx0])
  set I := ∫⁻ a in A ∩ H, dens2 0 a * V a with hI
  calc ∫⁻ w in A ∩ (E ∩ H), dens2 0 w ≤ ENNReal.ofReal (1 + 3 * x) * (I + ENNReal.ofReal (52 * x)) :=
        hfin.trans (by gcongr; exact hmain.trans (add_le_add le_rfl hsum3))
    _ = I + (ENNReal.ofReal (3 * x) * I + ENNReal.ofReal (1 + 3 * x) * ENNReal.ofReal (52 * x)) := by
        rw [mul_add, ENNReal.ofReal_add zero_le_one ((mul_pos Nat.ofNat_pos hx0).le), ENNReal.ofReal_one, add_mul 1 _ I,
          one_mul, add_assoc]
    _ ≤ I + (ENNReal.ofReal (3 * x) * ENNReal.ofReal (2 * Real.pi)
          + ENNReal.ofReal (1 + 3 * x) * ENNReal.ofReal (52 * x)) := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl htot) le_rfl)
    _ ≤ I + ENNReal.ofReal (100 * x) := by
        gcongr
        rw [← ENNReal.ofReal_mul ((mul_pos Nat.ofNat_pos hx0).le), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          linarith only [mul_le_mul_of_nonneg_right hpi2.le hx0.le, mul_le_mul_of_nonneg_left hx1 hx0.le, hx0])

end ExpEscape
