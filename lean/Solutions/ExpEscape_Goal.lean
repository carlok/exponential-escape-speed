import Solutions.ExpEscape_Existence
import Solutions.ExpEscape_Critical
import Solutions.ExpEscape_Irrational

/-! Question 2 of Cui, Huang and Wang: is there an escaping `f` that is ergodic and dynamically
non-recurrent? Yes. Take the golden shift `δ = (√5 - 1)/2`. A map with this shift exists, it lies above
the critical speed, so Theorem A(ii) makes it non-recurrent, and `δ` is irrational, so Theorem B(ii)
makes it ergodic. -/

open Filter Topology Set

namespace ExpEscape

theorem irrational_golden : Irrational ((Real.sqrt 5 - 1) / 2) := by
  have h5 : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have h1 : Irrational (Real.sqrt 5 - ((1 : ℚ) : ℝ)) := h5.sub_ratCast 1
  have h2 := h1.div_ratCast (q := 2) (by norm_num)
  simpa using h2

/-- A log-regular map with `del < 1` is above the critical speed. -/
theorem above_critical_of_logRegular {lam : ℂ} {del : ℝ} (h2 : del < 1) (hL : LogRegular lam del) :
    ∀ᶠ n : ℕ in atTop,
      height n - 1 + 1 / height n + 2 / (height n * Real.log (height n)) ≤ height ‖orb lam n‖ := by
  obtain ⟨e, hs, he⟩ := hL
  obtain ⟨k0, hk0⟩ := (hs.tendsto_atTop_zero.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  set g : ℝ := (1 - del) / 2 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hH : Tendsto (fun n : ℕ => height (n : ℝ)) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun n : ℕ => height (n : ℝ) - 1 - del) atTop atTop := by
    have := tendsto_atTop_add_const_right atTop (-1 - del) hH
    exact this.congr fun n => by ring
  filter_upwards [he, hT.eventually (tower_sub_le_half hg0), hH.eventually_ge_atTop (k0 : ℝ),
    hH.eventually_ge_atTop (|del| + g + 3), hH.eventually_ge_atTop (3 / g)] with n e1 e2 e3 e4 e5
  have e1 := e1 k0 e3
  set h := height (n : ℝ) with hh
  have hd := le_abs_self del
  have hpos : 0 < tower (h - 1 - del) :=
    lt_of_lt_of_le (by linarith) (le_tower (h - 1 - del) (by linarith))
  have a1 : 1 / 2 < Real.log ‖orb lam n‖ / tower (h - 1 - del) := by
    have := (abs_le.1 e1).1
    linarith
  rw [lt_div_iff₀ hpos] at a1
  have a2 : tower (h - 1 - del - g) ≤ Real.log ‖orb lam n‖ := by linarith
  have a3 : 0 < Real.log ‖orb lam n‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_tower (h - 1 - del - g) (by linarith))) a2
  have a4 : 0 < ‖orb lam n‖ := by
    rcases (norm_nonneg (orb lam n)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at a3; exact absurd a3 (lt_irrefl _)
    · exact h0
  have a5 : tower (h - del - g) ≤ ‖orb lam n‖ := by
    have : h - del - g = h - 1 - del - g + 1 := by ring
    rw [this, tower_add_one (by linarith)]
    exact (Real.exp_le_exp.2 a2).trans_eq (Real.exp_log a4)
  have a6 : h - del - g ≤ height ‖orb lam n‖ := by
    rw [← height_tower (h - del - g) (by linarith)]
    exact height_strictMonoOn.monotoneOn (mem_Ici.2 (tower_nonneg (by linarith)))
      (mem_Ici.2 a4.le) a5
  refine le_trans ?_ a6
  have h3 : 3 ≤ h := by linarith [abs_nonneg del]
  have h0 : 0 < h := by linarith
  have l1 : 1 ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le h0]
    linarith [Real.exp_one_lt_d9]
  have b1 : 2 / (h * Real.log h) ≤ 2 / h :=
    div_le_div_of_nonneg_left (by norm_num) h0 (by nlinarith)
  have b2 : 3 / h ≤ g := by
    rw [div_le_iff₀ hg0] at e5
    rw [div_le_iff₀ h0]; linarith
  have b3 : 1 / h + 2 / h = 3 / h := by ring
  have b4 : h - del - g = h - 1 + g := by rw [hg]; ring
  rw [b4]; linarith

/-- **Question 2 of Cui, Huang and Wang** has a positive answer. -/
theorem question_2 :
    ∃ lam : ℂ, Escaping lam ∧ IsErgodic (expMap lam) ∧ DynNonrecurrent (expMap lam) := by
  have s1 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨lam, hesc, hL⟩ := exists_logRegular ((Real.sqrt 5 - 1) / 2) (by linarith)
  exact ⟨lam, hesc,
    theorem_B_ii lam _ hesc (by linarith) (by linarith) irrational_golden hL,
    (theorem_A_ii lam 2 hesc (by norm_num)
      (above_critical_of_logRegular (by linarith) hL)).1⟩

end ExpEscape
