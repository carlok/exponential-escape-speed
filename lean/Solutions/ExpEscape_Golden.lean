import Mathlib

/-! The golden shift `δ = (√5 - 1) / 2` and labels.

A label is a number `ι / 2 + r - l δ` with `ι ∈ {0, 1}`, `r` an integer and `l` a natural number. Since `δ`
is badly approximable, two different labels with `l ≤ L` are at distance at least a constant times `1 / L`.
So a number `h` can be within `e^{-h} / 40` of at most one label with `l ≤ e^h`. The function `snap`
moves `h - δ` to that label if there is one. -/

namespace ExpEscape

/-- The golden shift. -/
noncomputable def gdel : ℝ := (Real.sqrt 5 - 1) / 2

theorem gdel_sq : gdel ^ 2 = 1 - gdel := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [gdel]; linarith only [h, show ((Real.sqrt 5 - 1) / 2) ^ 2 = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 4 by ring]

theorem gdel_bounds : 0.6 < gdel ∧ gdel < 0.62 := by
  have h1 : (2.2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < 2.24 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [gdel]; constructor <;> linarith only [h1, h2]

theorem norm_form_ne_zero {P Q : ℤ} (h : P ≠ 0 ∨ Q ≠ 0) : P ^ 2 + P * Q - Q ^ 2 ≠ 0 := by
  intro h0
  have h1 : (2 * P + Q) ^ 2 = 5 * Q ^ 2 := by linear_combination 4 * h0
  have hQ : Q ≠ 0 := by
    rintro rfl
    have : P ^ 2 = 0 := by linear_combination h0
    exact (h.resolve_right (by simp)) (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h2 : Q ∣ 2 * P + Q := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨5, by rw [h1]; ring⟩
  obtain ⟨k, hk⟩ := h2
  rw [hk, mul_pow, mul_comm] at h1
  have h3 : k ^ 2 = 5 := mul_right_cancel₀ (pow_ne_zero 2 hQ) h1
  have h4 : k ≤ 2 := by nlinarith only [h3]
  have h5 : -2 ≤ k := by nlinarith only [h3]
  interval_cases k <;> omega

/-- The golden shift is badly approximable. -/
theorem golden_spacing {P Q : ℤ} (h : P ≠ 0 ∨ Q ≠ 0) :
    1 ≤ |P - Q * gdel| * (|P - Q * gdel| + 3 * |(Q : ℝ)|) := by
  have h1 : (P - Q * gdel) * (P + Q + Q * gdel) = ((P ^ 2 + P * Q - Q ^ 2 : ℤ) : ℝ) := by
    push_cast; linear_combination (-(Q : ℝ) ^ 2) * gdel_sq
  have h2 : (1 : ℝ) ≤ |((P ^ 2 + P * Q - Q ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (norm_form_ne_zero h)
  rw [← h1, abs_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have h3 : (P + Q + Q * gdel : ℝ) = (P - Q * gdel) + Q * (1 + 2 * gdel) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, mul_comm, abs_of_nonneg (by linarith only [gdel_bounds.1] : 0 ≤ 1 + 2 * gdel)]
  exact mul_le_mul_of_nonneg_right (by linarith only [gdel_bounds.2]) (abs_nonneg _)

/-- The position of a label. -/
noncomputable def lab (i r : ℤ) (l : ℕ) : ℝ := i / 2 + r - l * gdel

theorem lab_add_one (i r : ℤ) (l : ℕ) : lab i (r + 1) l = lab i r l + 1 := by
  unfold lab; push_cast; ring

theorem lab_succ (i r : ℤ) (l : ℕ) : lab i r (l + 1) = lab i r l - gdel := by
  unfold lab; push_cast; ring

/-- A number is close to at most one label. -/
theorem lab_unique {i i' r r' : ℤ} {l l' : ℕ} {x M : ℝ} (hi : i = 0 ∨ i = 1) (hi' : i' = 0 ∨ i' = 1)
    (hM : 1 ≤ M) (hl : (l : ℝ) ≤ M) (hl' : (l' : ℝ) ≤ M) (h : |x - lab i r l| ≤ 1 / (40 * M))
    (h' : |x - lab i' r' l'| ≤ 1 / (40 * M)) : i = i' ∧ r = r' ∧ l = l' := by
  set P : ℤ := i - i' + 2 * (r - r') with hP
  set Q : ℤ := 2 * (l - l') with hQ
  have hM0 : 0 < M := one_pos.trans_le hM
  by_cases h0 : P ≠ 0 ∨ Q ≠ 0
  · exfalso
    have h1 := golden_spacing h0
    have h2 : (P - Q * gdel : ℝ) = 2 * (lab i r l - lab i' r' l') := by
      rw [hP, hQ, lab, lab]; push_cast; ring
    have h3 : |(P - Q * gdel : ℝ)| ≤ 1 / (10 * M) := by
      rw [h2, abs_mul, abs_two]
      have h4 : |lab i r l - lab i' r' l'| ≤ 1 / (40 * M) + 1 / (40 * M) := by
        have := abs_sub_le (lab i r l) x (lab i' r' l')
        rw [abs_sub_comm (lab i r l) x] at this
        linarith only [this, h, h']
      have h5 : 2 * (1 / (40 * M) + 1 / (40 * M)) = 1 / (10 * M) := by field_simp; norm_num
      linarith only [h4, h5]
    have h6 : |(Q : ℝ)| ≤ 2 * M := by
      rw [hQ]; push_cast
      rw [abs_mul, abs_two]
      have h7 : |(l : ℝ) - l'| ≤ M := abs_le.2 ⟨by linarith only [hl', (Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
        by linarith only [hl, (Nat.cast_nonneg l' : (0 : ℝ) ≤ l')]⟩
      linarith only [h7]
    have h8 : 1 / (10 * M) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hM])
    have h9 : |(P - Q * gdel : ℝ)| * (|(P - Q * gdel : ℝ)| + 3 * |(Q : ℝ)|) ≤ 1 / (10 * M) * (1 / (10 * M) + 3 * (2 * M)) :=
      mul_le_mul h3 (by linarith only [h3, h6]) (by positivity) (by positivity)
    have h10 : 1 / (10 * M) * (1 / (10 * M) + 3 * (2 * M)) = 1 / (10 * M) * (1 / (10 * M)) + 6 / 10 := by field_simp; ring
    have h11 : 1 / (10 * M) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hM])
    have h12 : 1 / (10 * M) * (1 / (10 * M)) ≤ 1 / 10 * 1 := mul_le_mul h11 h8 (by positivity) (by norm_num)
    linarith only [h1, h9, h10, h12]
  · push Not at h0
    obtain ⟨h1, h2⟩ := h0
    omega

/-- `h` is close to a label of type `i` with a small coefficient. -/
def OnLab (i : ℤ) (h : ℝ) : Prop :=
  ∃ (r : ℤ) (l : ℕ), (l : ℝ) ≤ Real.exp h ∧ |h - lab i r l| ≤ 1 / (40 * Real.exp h)

theorem not_onLab_both {h : ℝ} (h0 : 0 ≤ h) (h1 : OnLab 0 h) (h2 : OnLab 1 h) : False := by
  obtain ⟨r, l, a1, a2⟩ := h1
  obtain ⟨r', l', b1, b2⟩ := h2
  have := (lab_unique (Or.inl rfl) (Or.inr rfl) (Real.one_le_exp h0) a1 b1 a2 b2).1
  omega

open Classical in
/-- The number `h - δ`, moved to a label if there is one close to it. -/
noncomputable def snap (h : ℝ) : ℝ :=
  if H : ∃ p : ℤ × ℤ × ℕ, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2.2 : ℝ) ≤ Real.exp h ∧
      |h - gdel - lab p.1 p.2.1 p.2.2| ≤ 1 / (40 * Real.exp h)
    then lab H.choose.1 H.choose.2.1 H.choose.2.2 else h - gdel

theorem snap_near (h : ℝ) : |snap h - (h - gdel)| ≤ 1 / (40 * Real.exp h) := by
  unfold snap
  split_ifs with H
  · rw [abs_sub_comm]; exact H.choose_spec.2.2
  · rw [sub_self, abs_zero]; positivity

theorem snap_eq {h : ℝ} (h0 : 0 ≤ h) {i r : ℤ} {l : ℕ} (hi : i = 0 ∨ i = 1) (hl : (l : ℝ) ≤ Real.exp h)
    (hd : |h - gdel - lab i r l| ≤ 1 / (40 * Real.exp h)) : snap h = lab i r l := by
  have H : ∃ p : ℤ × ℤ × ℕ, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2.2 : ℝ) ≤ Real.exp h ∧
      |h - gdel - lab p.1 p.2.1 p.2.2| ≤ 1 / (40 * Real.exp h) := ⟨(i, r, l), hi, hl, hd⟩
  unfold snap
  rw [dif_pos H]
  obtain ⟨e1, e2, e3⟩ := lab_unique H.choose_spec.1 hi (Real.one_le_exp h0) H.choose_spec.2.1 hl
    H.choose_spec.2.2 hd
  rw [e1, e2, e3]

end ExpEscape
