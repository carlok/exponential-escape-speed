import Solutions.ExpEscape_Golden

/-! The bound for the probability that the height ever leaves the labels of type `i`.

For a label with coefficients `r`, `l` and a height `h` the bound is
`(A + l) e^{-h/4} + 10 √(|h - label| e^h)`. After a step to the right the label moves by `1` and the
distance to it hardly changes. Then `e^h` is multiplied by `e`, and the root by less than `2`. After a
passage near the singular orbit the height is again on a label, up to a tiny error, and `l` grows by `1`.
So on average the bound does not increase, and the first term leaves room for all errors. -/

open Set

namespace ExpEscape

/-- The bound attached to a label. -/
noncomputable def lpot (A : ℝ) (i r : ℤ) (l : ℕ) (h : ℝ) : ℝ :=
  (A + l) * Real.exp (-(h / 4)) + 10 * Real.sqrt (|h - lab i r l| * Real.exp h)

theorem lpot_nonneg {A : ℝ} (hA : 0 ≤ A) (i r : ℤ) (l : ℕ) (h : ℝ) : 0 ≤ lpot A i r l h := by
  unfold lpot; positivity

theorem exp_neg_two_mul_le {h : ℝ} (h10 : 10 ≤ h) : Real.exp (-(2 * h)) ≤ 1 / 1000 := by
  have h1 : (1000 : ℝ) ≤ Real.exp (2 * h) := by
    have h2 : Real.exp (2 * h) = Real.exp (2 * h / 10) ^ 10 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : 3 ≤ Real.exp (2 * h / 10) := by linarith only [Real.add_one_le_exp (2 * h / 10), h10]
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h3 10)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h1

theorem exp_neg_three_mul (h : ℝ) : Real.exp (-(3 * h)) * Real.exp h = Real.exp (-(2 * h)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem exp_neg_three_mul_le {h : ℝ} (h10 : 10 ≤ h) : Real.exp (-(3 * h)) ≤ 1 / 1000 :=
  (Real.exp_le_exp.2 (by linarith only [h10])).trans (exp_neg_two_mul_le h10)

/-- If the bound is less than one, the coefficient is small and the label is near. -/
theorem lpot_lt_one {A h : ℝ} (hA : 2 ≤ A) {i r : ℤ} {l : ℕ} (hlt : lpot A i r l h < 1) :
    (l : ℝ) + 2 ≤ Real.exp (h / 4) ∧ |h - lab i r l| * Real.exp h ≤ 1 / 100 := by
  unfold lpot at hlt
  have h1 : 0 ≤ (A + l) * Real.exp (-(h / 4)) := by positivity
  have h2 := Real.sqrt_nonneg (|h - lab i r l| * Real.exp h)
  constructor
  · have h3 : (A + l) * Real.exp (-(h / 4)) ≤ 1 := by linarith only [hlt, h2]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
    linarith only [h3, hA]
  · have h3 : Real.sqrt (|h - lab i r l| * Real.exp h) ≤ 1 / 10 := by linarith only [hlt, h1]
    have h4 := (Real.sqrt_le_left (by norm_num)).1 h3
    linarith only [h4]

/-- A height close to `h` is on the same label. -/
theorem label_near {h v x : ℝ} (h10 : 10 ≤ h) (hx : |h - x| * Real.exp h ≤ 1 / 100)
    (hv : |v - h| ≤ Real.exp (-(3 * h))) : |v - x| ≤ 1 / (40 * Real.exp v) := by
  have h1 := exp_neg_three_mul_le h10
  have h2 := exp_neg_two_mul_le h10
  have h3 : Real.exp v ≤ Real.exp h * 2 := by
    have h4 : Real.exp v ≤ Real.exp (h + Real.exp (-(3 * h))) :=
      Real.exp_le_exp.2 (by linarith only [(abs_le.1 hv).2])
    refine h4.trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h5 := Real.exp_bound_div_one_sub_of_interval (Real.exp_pos (-(3 * h))).le (by linarith only [h1])
    refine h5.trans ?_
    rw [div_le_iff₀ (by linarith only [h1])]; linarith only [h1]
  rw [le_div_iff₀ (by positivity)]
  have h6 : |v - x| ≤ |h - x| + Real.exp (-(3 * h)) := by
    linarith only [abs_sub_le v h x, hv]
  calc |v - x| * (40 * Real.exp v) ≤ (|h - x| + Real.exp (-(3 * h))) * (40 * (Real.exp h * 2)) := by gcongr
    _ = 80 * (|h - x| * Real.exp h + Real.exp (-(3 * h)) * Real.exp h) := by ring
    _ ≤ 1 := by rw [exp_neg_three_mul]; linarith only [hx, h2]

/-- The bound after a step to the right. -/
theorem lpot_right {A h v : ℝ} (hA : 0 ≤ A) (h10 : 10 ≤ h) {i r : ℤ} {l : ℕ}
    (hv : |v - (h + 1)| ≤ Real.exp (-(3 * h))) :
    lpot A i (r + 1) l v ≤ (A + l) * Real.exp (-(h / 4)) * Real.exp (-(1 / 4 * (49 / 50)))
      + 20 * (Real.sqrt (|h - lab i r l| * Real.exp h) + Real.exp (-h)) := by
  have h1 := exp_neg_three_mul_le h10
  obtain ⟨h2, h3⟩ := abs_le.1 hv
  unfold lpot
  refine add_le_add ?_ ?_
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    linarith only [h2, h1]
  · set a := |h - lab i r l| * Real.exp h with ha
    have ha0 : 0 ≤ a := by positivity
    have h4 : |v - lab i (r + 1) l| ≤ |h - lab i r l| + Real.exp (-(3 * h)) := by
      rw [lab_add_one]
      have h5 := abs_add_le (v - (h + 1)) (h - lab i r l)
      rw [show v - (h + 1) + (h - lab i r l) = v - (lab i r l + 1) by ring] at h5
      linarith only [h5, hv]
    have h5 : Real.exp v ≤ 4 * Real.exp h := by
      have h6 : Real.exp v ≤ Real.exp (h + 1 + 1 / 10) := Real.exp_le_exp.2 (by linarith only [h3, h1])
      have h7 := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
      have h8 : Real.exp 1 * Real.exp (1 / 10) ≤ 2.72 * (10 / 9) :=
        mul_le_mul (by linarith only [Real.exp_one_lt_d9]) (h7.trans (by norm_num)) (Real.exp_pos _).le
          (by norm_num)
      rw [Real.exp_add, Real.exp_add, mul_assoc] at h6
      have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos h).le
      linarith only [h6, h9, Real.exp_pos h]
    have h6 : |v - lab i (r + 1) l| * Real.exp v ≤ 4 * (a + Real.exp (-h) ^ 2) := by
      calc _ ≤ (|h - lab i r l| + Real.exp (-(3 * h))) * (4 * Real.exp h) := by gcongr
        _ = 4 * (a + Real.exp (-(3 * h)) * Real.exp h) := by rw [ha]; ring
        _ = _ := by
          rw [exp_neg_three_mul, ← Real.exp_nat_mul]; congr 4; push_cast; ring
    have h7 : Real.sqrt (|v - lab i (r + 1) l| * Real.exp v) ≤ 2 * (Real.sqrt a + Real.exp (-h)) := by
      have h8 := Real.sq_sqrt ha0
      have h9 := Real.sqrt_nonneg a
      have h10 := Real.exp_pos (-h)
      refine Real.sqrt_le_iff.2 ⟨by positivity, h6.trans ?_⟩
      nlinarith only [h8, mul_nonneg h9 h10.le]
    linarith only [h7]

/-- The bound after a passage near the singular orbit. -/
theorem lpot_left {A h v : ℝ} (hA : 0 ≤ A) {i r : ℤ} {l : ℕ}
    (hv : |v - lab i r (l + 1)| ≤ Real.exp (-(3 * h))) (h1 : h - gdel - 1 / 50 ≤ v) (h2 : v ≤ h) :
    lpot A i r (l + 1) v ≤ (A + l + 1) * Real.exp (-(h / 4)) * Real.exp (1 / 4 * (gdel + 1 / 50))
      + 10 * Real.exp (-h) := by
  unfold lpot
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · rw [mul_assoc, ← Real.exp_add]; push_cast
    rw [← add_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h1])) (by positivity)
  · refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    calc |v - lab i r (l + 1)| * Real.exp v ≤ Real.exp (-(3 * h)) * Real.exp h := by gcongr
      _ = _ := by rw [exp_neg_three_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- On average the first term decreases. -/
theorem golden_rate : (Real.exp (-(1 / 4 * (49 / 50))) + Real.exp (1 / 4 * (gdel + 1 / 50))) / 2 ≤ 99 / 100 := by
  have h1 : Real.exp (1 / 4 * (gdel + 1 / 50)) ≤ 1 / (1 - 0.16) := by
    refine (Real.exp_le_exp.2 (by linarith only [gdel_bounds.2] : 1 / 4 * (gdel + 1 / 50) ≤ 0.16)).trans ?_
    exact Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4 * (49 / 50))
  have h3 : Real.exp (-(1 / 4 * (49 / 50))) ≤ 1 / 1.275 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h2)
  norm_num at h1 h3 ⊢
  linarith only [h1, h3]

/-- The arithmetic of one step. Here `w = e^{-h/4}`, `u₁` and `u₂` are the factors of the two moves, `σ`
is the root in the bound, and `E`, `η` are small. -/
theorem golden_arith {A l w u₁ u₂ σ E η C W Z δ : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hA : 0 ≤ A)
    (hu : (u₁ + u₂) / 2 ≤ 99 / 100) (hu1 : 0 ≤ u₁) (hE : E ≤ w) (hη : η ≤ w) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hZ : Z ≤ W * η) (hδ : δ ≤ C * η) (hAq : 100 * (16 + 3 * C + W) ≤ A) (hZ0 : 0 ≤ Z) :
    Real.pi * (min 1 ((A + l) * w * u₁ + 20 * (σ + E)) + min 1 ((A + l + 1) * w * u₂ + 10 * E + 6 * δ)) + Z
      ≤ 2 * Real.pi * ((A + l) * w + 10 * σ) := by
  have hpi := Real.pi_gt_three
  have h1 := min_le_right 1 ((A + l) * w * u₁ + 20 * (σ + E))
  have h2 := min_le_right 1 ((A + l + 1) * w * u₂ + 10 * E + 6 * δ)
  have h3 := mul_le_mul_of_nonneg_left hu (mul_nonneg (add_nonneg hA hl) hw)
  have h4 : w * u₂ ≤ w * 2 := mul_le_mul_of_nonneg_left (by linarith only [hu, hu1]) hw
  have h5 := mul_le_mul_of_nonneg_left hη hC
  have h6 := mul_le_mul_of_nonneg_left hη hW
  have h7 := mul_le_mul_of_nonneg_right hAq hw
  have h8 : 0 ≤ l * w := mul_nonneg hl hw
  have key : min 1 ((A + l) * w * u₁ + 20 * (σ + E)) + min 1 ((A + l + 1) * w * u₂ + 10 * E + 6 * δ) + 2 * Z
      ≤ 2 * ((A + l) * w + 10 * σ) := by
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, hE, hδ, hZ]
  have h9 := mul_le_mul_of_nonneg_left key (by linarith only [hpi] : 0 ≤ Real.pi)
  have h10 := mul_le_mul_of_nonneg_right hpi.le hZ0
  linarith only [h9, h10, hZ0]

end ExpEscape
