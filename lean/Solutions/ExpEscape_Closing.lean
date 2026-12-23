import Solutions.ExpEscape_Rescale

/-! The inequality that closes the induction above the critical speed. -/

open Filter Topology

namespace ExpEscape

/-- `(log v)^(-k)` is Lipschitz on `[3, ∞)`. -/
theorem log_rpow_neg_sub_le {k v w : ℝ} (hk : 0 < k) (hv : 3 ≤ v) (hvw : v ≤ w) :
    Real.log v ^ (-k) - Real.log w ^ (-k) ≤ k * (w - v) := by
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hx1 : 1 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le hv0]; linarith [Real.exp_one_lt_three]
  have hxy : Real.log v ≤ Real.log w := Real.log_le_log hv0 hvw
  set x := Real.log v with hx
  set y := Real.log w with hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : y - x ≤ w - v := by
    rw [hy, hx, ← Real.log_div (by linarith) hv0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
    nlinarith
  have h2 : 1 - k * (y - x) ≤ (y / x) ^ (-k) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h3 : Real.log (y / x) ≤ y - x := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
      nlinarith
    nlinarith
  have h4 : y ^ (-k) = x ^ (-k) * (y / x) ^ (-k) := by
    rw [← Real.mul_rpow hx0.le (by positivity)]; congr 1; field_simp
  have h5 : x ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h6 : 0 < x ^ (-k) := Real.rpow_pos_of_pos hx0 _
  have h7 : 0 ≤ k * (y - x) := by nlinarith
  calc x ^ (-k) - y ^ (-k) = x ^ (-k) * (1 - (y / x) ^ (-k)) := by rw [h4]; ring
    _ ≤ x ^ (-k) * (k * (y - x)) := by gcongr; linarith
    _ ≤ 1 * (k * (y - x)) := by gcongr
    _ ≤ k * (w - v) := by rw [one_mul]; gcongr

/-- The left step is a step of size about one. -/
theorem leftStep_bounds {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h : ℝ in atTop, h - 1 ≤ leftStep b h ∧ leftStep b h ≤ h := by
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (2 * b)] with h h1 h2
  have h3 : (1 : ℝ) ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_three]
  have h4 : 0 ≤ 1 / h := by positivity
  have h5 : 0 ≤ b / (h * Real.log h) := by positivity
  have h6 : 1 / h ≤ 1 / 4 := by gcongr
  have h7 : b / (h * Real.log h) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold leftStep
  constructor <;> linarith

theorem closing {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {b k : ℝ} (hk : 0 < k) (hkb : k < b - 1)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop,
      3 ≤ leftStep b (Θ h) ∧ leftStep b (Θ h) ≤ Θ h + 1 - K * (6 / tower (h - 2)) ∧
      (Real.log (Θ h + 1 - K * (6 / tower (h - 2))) ^ (-k) + Real.log (leftStep b (Θ h)) ^ (-k)) / 2
        + C / Real.sqrt (tower (h - 2) / 2) ≤ Real.log (Θ h) ^ (-k) := by
  have hK1 := hΘ.one_le
  have hKp : 0 < K := by linarith
  obtain ⟨m, hm⟩ := exists_nat_ge k
  set d := k * (b - 1 - k) / 4 with hd
  have hd0 : 0 < d := by
    have : 0 < b - 1 - k := by linarith
    positivity
  set R := (6 * k * K + 2 * C) / d with hR
  have hR0 : 0 ≤ R := by positivity
  filter_upwards [hΘ.tendsto.eventually (drift_transient_log hk hkb),
    hΘ.tendsto.eventually (leftStep_bounds (by linarith : 0 < b)),
    hΘ.tendsto.eventually_ge_atTop 4, pow_le_tower 2 0 (6 * K), hΘ.pow_le 2 (2 * (m + 4)) (R ^ 2)]
    with u h1 h2 h4 h5 h6
  set h := Θ u with hh
  set T := tower (u - 2) with hT
  have h5' : 6 * K ≤ T := by simpa using h5
  have hT0 : 0 < T := by linarith
  have h7 : K * (6 / T) ≤ 1 := by rw [← mul_div_assoc, div_le_one hT0]; linarith
  have h70 : 0 ≤ K * (6 / T) := by positivity
  have hl1 : (1 : ℝ) ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_three]
  have hlh : Real.log h ≤ h := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨by linarith [h2.1], by linarith [h2.2], ?_⟩
  have h8 := log_rpow_neg_sub_le hk (v := h + 1 - K * (6 / T)) (w := h + 1) (by linarith) (by linarith)
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  -- the two errors are at most `K d / √T`
  have h9 : K * (6 / T) ≤ K * (6 / Real.sqrt T) := by
    gcongr
    calc Real.sqrt T ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hT0.le
  have h10 : C / Real.sqrt (T / 2) ≤ 2 * C / Real.sqrt T := by
    rw [div_le_div_iff₀ (by positivity) hs]
    have h11 : Real.sqrt T ≤ 2 * Real.sqrt (T / 2) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
      refine Real.sqrt_le_sqrt ?_
      rw [this]; linarith
    nlinarith
  -- the gain
  have h12 : R * h ^ (m + 4) ≤ Real.sqrt T := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (R * h ^ (m + 4)) ^ 2 = R ^ 2 * h ^ (2 * (m + 4)) := by ring
      _ ≤ T := h6
  have h13 : 1 / h ^ (m + 4) ≤ Real.log h ^ (-k) / (h * Real.log h) ^ 2 := by
    have h14 : 1 / h ^ m ≤ Real.log h ^ (-k) := by
      rw [Real.rpow_neg (by linarith), ← one_div]
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) ?_
      calc Real.log h ^ k ≤ Real.log h ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 hm
        _ = Real.log h ^ m := Real.rpow_natCast _ _
        _ ≤ h ^ m := by gcongr
    have h15 : (h * Real.log h) ^ 2 ≤ h ^ 4 := by
      calc (h * Real.log h) ^ 2 ≤ (h * h) ^ 2 := by gcongr
        _ = h ^ 4 := by ring
    calc 1 / h ^ (m + 4) = 1 / h ^ m / h ^ 4 := by rw [pow_add]; field_simp
      _ ≤ Real.log h ^ (-k) / (h * Real.log h) ^ 2 := by gcongr
  have h16 : (6 * k * K + 2 * C) / Real.sqrt T ≤ d * (Real.log h ^ (-k) / (h * Real.log h) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h13 hd0.le)
    rw [mul_one_div, div_le_div_iff₀ hs (by positivity)]
    calc (6 * k * K + 2 * C) * h ^ (m + 4) = d * (R * h ^ (m + 4)) := by rw [hR]; field_simp
      _ ≤ d * Real.sqrt T := by gcongr
  have h17 : Real.log h ^ (-k) * (1 - k * (b - 1 - k) / 4 / (h * Real.log h) ^ 2)
      = Real.log h ^ (-k) - d * (Real.log h ^ (-k) / (h * Real.log h) ^ 2) := by rw [hd]; ring
  rw [h17] at h1
  have h18 : (6 * k * K + 2 * C) / Real.sqrt T = k * (K * (6 / Real.sqrt T)) + 2 * C / Real.sqrt T := by ring
  have h19 : k * (h + 1 - (h + 1 - K * (6 / T))) ≤ k * (K * (6 / Real.sqrt T)) := by gcongr; linarith
  have h20 : 0 ≤ k * (K * (6 / Real.sqrt T)) := by positivity
  linarith

end ExpEscape
