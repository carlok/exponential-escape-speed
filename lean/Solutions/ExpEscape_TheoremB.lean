import Solutions.ExpEscape_Existence
import Solutions.ExpEscape_Irrational
import Solutions.ExpEscape_Rational

/-! The remaining claims of Theorem B, and the whole theorem in one statement. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

theorem abs_height_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |height x - height y| ≤ |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (height_mono hy h))]
    exact height_sub_le hy h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg (sub_nonneg.2 (height_mono hx h))]
    exact height_sub_le hx h

theorem abs_log_le {x : ℝ} (hx : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 2 * |x - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hx0 : 0 < x := by linarith only [h1]
  have h3 := Real.log_le_sub_one_of_pos hx0
  have h4 := Real.one_sub_inv_le_log_of_pos hx0
  have h5 : -(2 * |x - 1|) ≤ 1 - x⁻¹ := by
    have h6 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [h6, le_div_iff₀ hx0]
    have h7 := neg_abs_le (x - 1)
    have h8 := mul_nonneg (abs_nonneg (x - 1)) (by linarith only [h1] : 0 ≤ 2 * x - 1)
    linarith only [h7, h8]
  exact abs_le.2 ⟨h5.trans h4, h3.trans (by linarith only [le_abs_self (x - 1), abs_nonneg (x - 1)])⟩

/-- The hypothesis of Theorem B(ii) implies condition (G). -/
theorem heightRegular_of_logRegular {lam : ℂ} {del : ℝ} (h : Escaping lam) (hL : LogRegular lam del) :
    HeightRegular lam del := by
  obtain ⟨e, he, hLe⟩ := hL
  refine ⟨fun k => 2 * e k, he.mul_left 2, ?_⟩
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => tower (height n - 1 - del)) atTop atTop := by
    refine tower_tendsto.comp ?_
    simpa [sub_eq_add_neg, add_assoc] using tendsto_atTop_add_const_right atTop (-1 + -del) hht
  obtain ⟨k₀, hk₀⟩ := (he.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  filter_upwards [hLe, hht.eventually_ge_atTop (k₀ : ℝ), hht.eventually_ge_atTop (1 + del),
    hm.eventually_gt_atTop 1, h.2.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp h.2).eventually_gt_atTop 1] with n h1 h2 h3 h4 h5 h6 k hk
  simp only [Function.comp] at h6
  set m := tower (height n - 1 - del) with hmdef
  set y := Real.log ‖orb lam n‖ with hy
  have hm0 : 0 < m := one_pos.trans h4
  have hy0 : 0 < y := one_pos.trans h6
  have e1 : height ‖orb lam n‖ = height (Real.log y) + 1 + 1 := by rw [height_log h5, height_log h6]
  have e2 : height n - 1 - del = height (Real.log m) + 1 := by
    rw [← height_log h4, hmdef, height_tower _ (by linarith only [h3])]
  have e3 : height ‖orb lam n‖ - height n + del = height (Real.log y) - height (Real.log m) := by
    linarith only [e1, e2]
  rw [e3]
  refine (abs_height_sub_le (Real.log_pos h6).le (Real.log_pos h4).le).trans ?_
  rw [← Real.log_div hy0.ne' hm0.ne']
  exact (abs_log_le ((h1 k₀ h2).trans hk₀)).trans (mul_le_mul_of_nonneg_left (h1 k hk) zero_le_two)

/-- Condition (G) puts the map above the critical speed, so Theorem A(ii) applies. -/
theorem nonrecurrent_of_heightRegular {lam : ℂ} {del : ℝ} (h : Escaping lam) (h2 : del < 1)
    (hG : HeightRegular lam del) : DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  obtain ⟨e, he, hGe⟩ := hG
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hd : 0 < (1 - del) / 2 := by linarith only [h2]
  obtain ⟨k₀, hk₀⟩ := (he.tendsto_atTop_zero.eventually_le_const hd).exists
  refine theorem_A_ii lam 2 h one_lt_two ?_
  filter_upwards [hGe, hht.eventually_ge_atTop (k₀ : ℝ), hht.eventually_ge_atTop (3 / ((1 - del) / 2)),
    hht.eventually_ge_atTop 3] with n h3 h4 h5 h6
  have h7 := (abs_le.1 ((h3 k₀ h4).trans hk₀)).1
  have h8 : 0 < height n := by linarith only [h6]
  have h9 := one_le_log h6
  have h10 : 2 / (height n * Real.log (height n)) ≤ 2 / height n :=
    div_le_div_of_nonneg_left zero_le_two h8 (le_mul_of_one_le_right h8.le h9)
  have h11 : 3 / height n ≤ (1 - del) / 2 := by
    rw [div_le_iff₀ hd] at h5
    rw [div_le_iff₀ h8]; linarith only [h5]
  have h12 : 1 / height n + 2 / height n = 3 / height n := by ring
  linarith only [h7, h10, h11, h12]

/-- **Theorem B.** Let `-1 < δ < 1`, and let `f` escape at the regular speed of height `H(n) - δ`. Then
`f` is dynamically non-recurrent, and it is ergodic if and only if `δ` is irrational. -/
theorem theorem_B (lam : ℂ) (del : ℝ) (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hL : LogRegular lam del) :
    DynNonrecurrent (expMap lam) ∧ (IsErgodic (expMap lam) ↔ Irrational del) := by
  have hG := heightRegular_of_logRegular h hL
  refine ⟨(nonrecurrent_of_heightRegular h h2 hG).1, fun herg => ?_, fun hirr => theorem_B_ii lam del h h1 h2 hirr hL⟩
  rintro ⟨r, rfl⟩
  exact theorem_B_i lam r h (by exact_mod_cast h1) (by exact_mod_cast h2) hG herg

/-- For every rational `δ` between `-1` and `1` there is a map as in Theorem B(i). -/
theorem exists_not_ergodic (del : ℚ) (h1 : -1 < del) (h2 : del < 1) :
    ∃ lam : ℂ, Escaping lam ∧ HeightRegular lam del ∧ DynNonrecurrent (expMap lam) ∧
      ¬ IsErgodic (expMap lam) := by
  have h2' : (del : ℝ) < 1 := by exact_mod_cast h2
  obtain ⟨lam, h, hL⟩ := exists_logRegular del h2'
  have hG := heightRegular_of_logRegular h hL
  exact ⟨lam, h, hG, (nonrecurrent_of_heightRegular h h2' hG).1, theorem_B_i lam del h h1 h2 hG⟩

end ExpEscape
