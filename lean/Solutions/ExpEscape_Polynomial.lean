import Solutions.ExpEscape_TheoremB
import Solutions.ExpEscape_Fast

/-! Corollary 1.2: if `|s_n|` lies between `exp^[j] (n ^ α)` and `exp^[j] (n ^ β)`, the map is not
ergodic. The heights of `n ^ α` and `n` differ by `O(1 / log log n)`. So condition (G) holds with `δ = 0`
if `j = 0`, and condition (F) holds with `g n = H(n) + j` if `j ≥ 1`. -/

open Filter Topology Set

namespace ExpEscape

theorem height_iterate_exp (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.exp^[j] x ∧ height (Real.exp^[j] x) = height x + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)), ?_⟩
    rw [height_exp (hx.trans ih.1), ih.2]; push_cast; ring

/-- The height hardly changes under a fixed power. -/
theorem height_rpow_close {x a : ℝ} (ha : 0 < a) (hx : 1 < x) (h1 : 4 ≤ Real.log (Real.log x))
    (h2 : 2 * |Real.log a| ≤ Real.log (Real.log x)) :
    |height (x ^ a) - height x| ≤ 2 * |Real.log a| / Real.log (Real.log x) := by
  set L := Real.log (Real.log x) with hL
  have hx0 : 0 < x := one_pos.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hL0 : 0 < L := by linarith only [h1]
  have h3 : 1 < L + Real.log a := by linarith only [h1, h2, neg_abs_le (Real.log a)]
  have e1 : Real.log (x ^ a) = a * Real.log x := Real.log_rpow hx0 a
  have e2 : Real.log (a * Real.log x) = L + Real.log a := by
    rw [Real.log_mul ha.ne' hl.ne', add_comm]
  have h4 : 1 < a * Real.log x := by
    by_contra hcon
    have := Real.log_nonpos (mul_pos ha hl).le (not_lt.1 hcon)
    linarith only [this, e2, h3]
  have h5 : 1 < Real.log x := by
    by_contra hcon
    have := Real.log_nonpos hl.le (not_lt.1 hcon)
    linarith only [this, hL0, hL]
  have e3 : height (x ^ a) = height (Real.log (L + Real.log a)) + 1 + 1 + 1 := by
    rw [height_log (Real.one_lt_rpow hx ha), e1, height_log h4, e2, height_log h3]
  have e4 : height x = height (Real.log L) + 1 + 1 + 1 := by
    rw [height_log hx, height_log h5, ← hL, height_log (by linarith only [h1])]
  have e5 : height (x ^ a) - height x = height (Real.log (L + Real.log a)) - height (Real.log L) := by
    rw [e3, e4]; ring
  have e6 : (L + Real.log a) / L - 1 = Real.log a / L := by field_simp; ring
  have e7 : |Real.log a / L| = |Real.log a| / L := by rw [abs_div, abs_of_pos hL0]
  rw [e5]
  refine (abs_height_sub_le (Real.log_pos h3).le (Real.log_pos (by linarith only [h1])).le).trans ?_
  rw [← Real.log_div (by linarith only [h3]) hL0.ne']
  refine (abs_log_le ?_).trans (le_of_eq ?_)
  · rw [e6, e7, div_le_iff₀ hL0]; linarith only [h2]
  · rw [e6, e7]; ring

/-- The error for polynomial speeds, in terms of the height of `n`. -/
theorem poly_height {lam : ℂ} {j : ℕ} {al be : ℝ} (hal : 0 < al)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp^[j] ((n : ℝ) ^ al) ≤ ‖orb lam n‖ ∧
      ‖orb lam n‖ ≤ Real.exp^[j] ((n : ℝ) ^ be)) :
    Escaping lam ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |height ‖orb lam n‖ - (height n + j)| ≤ K / (height n + 1) ^ 2 ∧
      height ((n + 1 : ℕ) : ℝ) - height n ≤ K / (height n + 1) ^ 2 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp hcast
  have hbe : 0 < be := by
    obtain ⟨n, h1, h2⟩ := (h.and (eventually_gt_atTop 1)).exists
    have h3 : (1 : ℝ) < n := by exact_mod_cast h2
    by_contra hcon
    have h4 : (n : ℝ) ^ be < (n : ℝ) ^ al := Real.rpow_lt_rpow_of_exponent_lt h3 (by linarith only [hal, hcon])
    exact ((Real.exp_strictMono.iterate j) h4).not_ge (h1.1.trans h1.2)
  have hinf : Tendsto (fun n : ℕ => ‖orb lam n‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hal).comp hcast)
    filter_upwards [h] with n h1
    exact (height_iterate_exp j (Real.rpow_nonneg (Nat.cast_nonneg n) _)).1.trans h1.1
  have hlam : lam ≠ 0 := by
    rintro rfl
    obtain ⟨n, h1, h2⟩ := ((hinf.eventually_gt_atTop 0).and (eventually_ge_atTop 1)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one, orb_succ] at h1
    simp at h1
  refine ⟨⟨hlam, hinf⟩, ?_⟩
  set D := 2 * |Real.log al| + 2 * |Real.log be| with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨4 * D + 4, by positivity, ?_⟩
  have hLL := loglog_tendsto.comp hcast
  filter_upwards [h, hLL.eventually_ge_atTop 4, hLL.eventually_ge_atTop D, hcast.eventually_gt_atTop 1,
    hht.eventually (pow_le_tower 2 2 1), hht.eventually (pow_le_tower 0 2 1), hht.eventually_ge_atTop 2]
    with n h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp] at h2 h3
  push_cast at h5 h6
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set v := height n with hv
  set L := Real.log (Real.log (n : ℝ)) with hL
  have hv0 : 0 < v := by linarith only [h7]
  have hL0 : 0 < L := by linarith only [h2]
  have hTn : tower v = n := tower_height hn0
  have hLT : L = tower (v - 2) := by
    rw [hL, ← hTn, log_tower (by linarith only [h7]), log_tower (by linarith only [h7])]; congr 1; ring
  have h8 : 1 / v ^ 2 ≤ 4 / (v + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h7]
  have hL2 : v ^ 2 ≤ L := by rw [hLT]; linarith only [h5]
  have h9 : 1 / L ≤ 1 / v ^ 2 := one_div_le_one_div_of_le (by positivity) hL2
  constructor
  · have p1 := height_rpow_close hal h4 h2 (by linarith only [h3, hD, abs_nonneg (Real.log be)])
    have p2 := height_rpow_close hbe h4 h2 (by linarith only [h3, hD, abs_nonneg (Real.log al)])
    have q1 := height_iterate_exp j (Real.rpow_nonneg hn0 al)
    have q2 := height_iterate_exp j (Real.rpow_nonneg hn0 be)
    have r1 := height_mono ((Real.rpow_nonneg hn0 al).trans q1.1) h1.1
    have r2 := height_mono (norm_nonneg _) h1.2
    have s1 : D / L ≤ (4 * D + 4) / (v + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (h9.trans h8) hD0
      have e1 : D * (1 / L) = D / L := by ring
      have e2 : (4 * D + 4) / (v + 1) ^ 2 = D * (4 / (v + 1) ^ 2) + 4 / (v + 1) ^ 2 := by ring
      have e3 : 0 ≤ 4 / (v + 1) ^ 2 := by positivity
      linarith only [this, e1, e2, e3]
    have s2 : D / L = 2 * |Real.log al| / L + 2 * |Real.log be| / L := by rw [hD]; ring
    have s3 : 0 ≤ 2 * |Real.log al| / L := by positivity
    have s4 : 0 ≤ 2 * |Real.log be| / L := by positivity
    refine (abs_le.2 ⟨?_, ?_⟩ : _ ≤ D / L).trans s1
    · linarith only [(abs_le.1 p1).1, q1.2, r1, s2, s4]
    · linarith only [(abs_le.1 p2).2, q2.2, r2, s2, s3]
  · have hn1 : (0 : ℝ) < n := one_pos.trans h4
    have e1 : height ((n + 1 : ℕ) : ℝ) = height (Real.log ((n : ℝ) + 1)) + 1 := by
      push_cast; exact height_log (by linarith only [h4])
    have e2 : v = height (Real.log (n : ℝ)) + 1 := height_log h4
    have e3 := height_sub_le (Real.log_pos h4).le (Real.log_le_log hn1 (by linarith only : (n : ℝ) ≤ n + 1))
    have e4 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by linarith only [hn1]) hn1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have e5 : 1 / (n : ℝ) ≤ 1 / v ^ 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← hTn]; simpa using h6
    have e6 : 4 / (v + 1) ^ 2 ≤ (4 * D + 4) / (v + 1) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hD0]) (by positivity)
    linarith only [e1, e2, e3, e4, e5, e6, h8]

/-- **Corollary 1.2.** Polynomial speeds and their iterated exponentials give maps that are not
ergodic. -/
theorem corollary_1_2 (lam : ℂ) (j : ℕ) (al be : ℝ) (hal : 0 < al)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp^[j] ((n : ℝ) ^ al) ≤ ‖orb lam n‖ ∧
      ‖orb lam n‖ ≤ Real.exp^[j] ((n : ℝ) ^ be)) :
    ¬ IsErgodic (expMap lam) := by
  obtain ⟨hesc, K, hK, hKe⟩ := poly_height hal h
  have hsum : Summable fun k : ℕ => K / ((k : ℝ) + 1) ^ 2 := by
    have h1 : Summable fun k : ℕ => 1 / ((k : ℝ)) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left K
    refine h2.congr fun k => ?_
    push_cast; ring
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine theorem_B_i lam 0 hesc (by norm_num) (by norm_num) ⟨_, hsum, ?_⟩
    filter_upwards [hKe] with n hn k hk
    have h1 := hn.1
    have h2 : height ‖orb lam n‖ - height n + ((0 : ℚ) : ℝ) = height ‖orb lam n‖ - (height n + (0 : ℕ)) := by
      push_cast; ring
    rw [h2]
    exact h1.trans (div_le_div_of_nonneg_left hK (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [hk]) 2))
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hom : ∀ n : ℕ, K / (max (height n + j - j) 0 + 1) ^ 2 = K / (height n + 1) ^ 2 := fun n => by
      rw [add_sub_cancel_right, max_eq_left (height_nonneg (Nat.cast_nonneg n))]
    refine theorem_C lam (fun n => height n + j) (fun x => K / (max (x - j) 0 + 1) ^ 2) hesc ?_ ?_ ?_ ?_
    · intro m n hmn
      have := height_mono (Nat.cast_nonneg m) (Nat.cast_le (α := ℝ).2 hmn)
      simpa using this
    · intro x y hxy
      refine div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
      linarith only [max_le_max_right 0 (sub_le_sub_right hxy (j : ℝ))]
    · refine (summable_nat_add_iff j).1 (hsum.congr fun k => ?_)
      push_cast
      rw [add_sub_cancel_right, max_eq_left (Nat.cast_nonneg k)]
    · filter_upwards [hKe] with n hn
      simp only [hom]
      have h0 : 0 ≤ K / (height n + 1) ^ 2 := by positivity
      exact ⟨by linarith only [h0, hj1], by linarith only [hn.2], hn.1⟩

end ExpEscape
