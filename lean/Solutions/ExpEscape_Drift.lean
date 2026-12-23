import Definitions.Def_ExpEscape

open Filter Topology Asymptotics Set

namespace ExpEscape

/-- Second-order expansion of `(1 + x) ^ p` at `0`. -/
theorem one_add_rpow_isLittleO (p : ℝ) :
    (fun x : ℝ => (1 + x) ^ p - 1 - p * x - p * (p - 1) / 2 * x ^ 2) =o[𝓝 0] fun x => x ^ 2 := by
  have hd : ∀ q : ℝ, ∀ x : ℝ, -1 < x →
      HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + x) ^ (q - 1)) x := by
    intro q x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have h2 := h1.rpow_const (p := q) (Or.inl (by linarith : (1 : ℝ) + x ≠ 0))
    convert h2 using 1
    ring
  -- first order for the derivative
  have h1 : (fun x : ℝ => p * (1 + x) ^ (p - 1) - p - p * (p - 1) * x) =o[𝓝 0] fun x => x := by
    have h2 := (hd (p - 1) 0 (by norm_num)).const_mul p
    rw [hasDerivAt_iff_isLittleO] at h2
    simp only [add_zero, Real.one_rpow, mul_one, sub_zero, smul_eq_mul] at h2
    refine h2.congr_left fun x => ?_
    ring
  rw [isLittleO_iff] at h1 ⊢
  intro c hc
  obtain ⟨d, hd0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1 hc)
  have hd1 : 0 < min d (1 / 2) := lt_min hd0 (by norm_num)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd1] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  set G : ℝ → ℝ := fun x => (1 + x) ^ p - 1 - p * x - p * (p - 1) / 2 * x ^ 2 with hG
  have hG' : ∀ y ∈ segment ℝ 0 x, HasDerivWithinAt G
      (p * (1 + y) ^ (p - 1) - p - p * (p - 1) * y) (segment ℝ 0 x) y := by
    intro y hy
    have hy1 : |y| ≤ |x| := by
      rw [segment_eq_uIcc] at hy
      have := abs_sub_left_of_mem_uIcc hy
      simpa using this
    have hy2 : -1 < y := by
      have := (abs_lt.1 (lt_of_le_of_lt hy1 (hx.trans_le (min_le_right _ _)))).1
      linarith
    have e1 := (((hd p y hy2).sub_const 1).sub ((hasDerivAt_id y).const_mul p)).sub
      (((hasDerivAt_id y).pow 2).const_mul (p * (p - 1) / 2))
    refine (e1.congr_deriv ?_).hasDerivWithinAt
    simp
    ring
  have hb : ∀ y ∈ segment ℝ 0 x, ‖p * (1 + y) ^ (p - 1) - p - p * (p - 1) * y‖ ≤ c * |x| := by
    intro y hy
    have hy1 : |y| ≤ |x| := by
      rw [segment_eq_uIcc] at hy
      have := abs_sub_left_of_mem_uIcc hy
      simpa using this
    have := hball y (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_le_of_lt hy1 (hx.trans_le (min_le_left _ _)))
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    gcongr
  have h3 := (convex_segment (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le hG' hb
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  have hG0 : G 0 = 0 := by simp [hG]
  rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs x] at h3
  calc ‖G x‖ ≤ c * |x| * |x| := h3
    _ = c * ‖x ^ 2‖ := by rw [Real.norm_eq_abs, abs_pow, mul_assoc, ← sq]

/-- The averaged second difference: with steps `+1` and `-1 + c/h`, the drift of `h ^ p`
is `p (p - 1 + c) / 2 * h ^ (p - 2)` to leading order. -/
theorem drift_tendsto (p c : ℝ) :
    Tendsto (fun h : ℝ => h ^ 2 * (((h + 1) ^ p + (h - 1 + c / h) ^ p) / 2 / h ^ p - 1))
      atTop (𝓝 (p * (p - 1 + c) / 2)) := by
  have hinv : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu : Tendsto (fun h : ℝ => -h⁻¹ + c * (h⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.neg.add ((hinv.pow 2).const_mul c)
  have E := one_add_rpow_isLittleO p
  have e1 := E.comp_tendsto hinv
  have e2 : (fun h : ℝ => (1 + (-h⁻¹ + c * (h⁻¹) ^ 2)) ^ p - 1 - p * (-h⁻¹ + c * (h⁻¹) ^ 2)
      - p * (p - 1) / 2 * (-h⁻¹ + c * (h⁻¹) ^ 2) ^ 2) =o[atTop] fun h => (h⁻¹) ^ 2 := by
    refine (E.comp_tendsto hu).trans_isBigO ?_
    refine IsBigO.of_bound ((1 + |c|) ^ 2) ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have h0 : 0 < h := by linarith
    have hi1 : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
    have hi0 : 0 < h⁻¹ := inv_pos.2 h0
    simp only [Function.comp, norm_pow, Real.norm_eq_abs, abs_of_pos hi0]
    rw [← mul_pow]
    gcongr
    calc |(-h⁻¹ + c * h⁻¹ ^ 2)| ≤ |(-h⁻¹)| + |c * h⁻¹ ^ 2| := abs_add_le _ _
      _ = h⁻¹ + |c| * (h⁻¹ * h⁻¹) := by
        rw [abs_neg, abs_of_pos hi0, abs_mul, abs_of_pos (pow_pos hi0 2), sq]
      _ ≤ h⁻¹ + |c| * (1 * h⁻¹) := by gcongr
      _ = (1 + |c|) * h⁻¹ := by ring
  have e3 := (e1.add e2).tendsto_div_nhds_zero
  have e4 : Tendsto (fun h : ℝ => p * (p - 1) / 2 * (- 2 * c * h⁻¹ + c ^ 2 * (h⁻¹) ^ 2)) atTop
      (𝓝 0) := by
    simpa using ((hinv.const_mul (-2 * c)).add ((hinv.pow 2).const_mul (c ^ 2))).const_mul
      (p * (p - 1) / 2)
  have e5 := ((e3.add e4).const_mul (1 / 2)).add_const (p * (p - 1 + c) / 2)
  simp only [add_zero, mul_zero, zero_add] at e5
  refine e5.congr' ?_
  filter_upwards [eventually_gt_atTop (max 2 (|c| + 1))] with h hh
  have h2 : 2 < h := (le_max_left _ _).trans_lt hh
  have hc : |c| + 1 < h := (le_max_right _ _).trans_lt hh
  have h0 : 0 < h := by linarith
  have hne : h ≠ 0 := h0.ne'
  have hcc : -1 ≤ c / h := by
    rw [le_div_iff₀ h0]; linarith [neg_abs_le c, abs_nonneg c]
  have r1 : (h + 1) ^ p = h ^ p * (1 + h⁻¹) ^ p := by
    rw [← Real.mul_rpow h0.le (by positivity)]; congr 1; field_simp
  have r2 : (h - 1 + c / h) ^ p = h ^ p * (1 + (-h⁻¹ + c * (h⁻¹) ^ 2)) ^ p := by
    rw [← Real.mul_rpow h0.le]
    · congr 1; field_simp; ring
    · have : 0 ≤ (h - 1 + c / h) / h := div_nonneg (by linarith) h0.le
      convert this using 1
      field_simp
      ring
  have hpp : h ^ p ≠ 0 := (Real.rpow_pos_of_pos h0 p).ne'
  rw [r1, r2]
  simp only [Function.comp]
  field_simp
  ring

/-- Above the threshold: for `c > 1` and `0 < k < c - 1` the potential `h ^ (-k)` decreases on
average by at least a fixed multiple of `h ^ (-k - 2)`. -/
theorem drift_transient {k c : ℝ} (hk : 0 < k) (hkc : k < c - 1) :
    ∀ᶠ h : ℝ in atTop, ((h + 1) ^ (-k) + (h - 1 + c / h) ^ (-k)) / 2
      ≤ h ^ (-k) * (1 - k * (c - 1 - k) / 4 / h ^ 2) := by
  have h1 := drift_tendsto (-k) c
  have h2 : -k * (-k - 1 + c) / 2 < -(k * (c - 1 - k) / 4) := by nlinarith [mul_pos hk (sub_pos.2 hkc)]
  filter_upwards [h1.eventually_lt_const h2, eventually_gt_atTop 0] with h hh h0
  have hp : 0 < h ^ (-k) := Real.rpow_pos_of_pos h0 _
  have hs : 0 < h ^ 2 := by positivity
  have h3 : ((h + 1) ^ (-k) + (h - 1 + c / h) ^ (-k)) / 2 / h ^ (-k) - 1
      < -(k * (c - 1 - k) / 4) / h ^ 2 := by
    rw [lt_div_iff₀ hs]; linarith
  have h4 : ((h + 1) ^ (-k) + (h - 1 + c / h) ^ (-k)) / 2 / h ^ (-k)
      ≤ 1 - k * (c - 1 - k) / 4 / h ^ 2 := by
    rw [neg_div] at h3; linarith
  rw [div_le_iff₀ hp] at h4
  linarith

/-- Below the threshold: for `c < 1` and `0 < g < 1 - c` the potential `B h ^ g - 1 / h` decreases
on average by at least `h ^ (-3) / 4`, uniformly in `B ≥ 0`. -/
theorem drift_recurrent {g c : ℝ} (hg : 0 < g) (hgc : g < 1 - c) :
    ∀ᶠ h : ℝ in atTop, ∀ B : ℝ, 0 ≤ B →
      ((B * (h + 1) ^ g - 1 / (h + 1)) + (B * (h - 1 + c / h) ^ g - 1 / (h - 1 + c / h))) / 2
        ≤ B * h ^ g - 1 / h - 1 / (4 * h ^ 3) := by
  have h1 := drift_tendsto g c
  have h2 : g * (g - 1 + c) / 2 < 0 := by nlinarith
  have h3 := drift_tendsto (-1) c
  have h4 : (1 : ℝ) / 4 < -1 * (-1 - 1 + c) / 2 := by linarith
  filter_upwards [h1.eventually_lt_const h2, h3.eventually_const_lt h4,
    eventually_gt_atTop (|c| + 1)] with h e1 e2 hh B hB
  have h0 : 0 < h := by linarith [abs_nonneg c]
  have hs : 0 < h ^ 2 := by positivity
  have hp : 0 < h ^ g := Real.rpow_pos_of_pos h0 _
  have a1 : ((h + 1) ^ g + (h - 1 + c / h) ^ g) / 2 ≤ h ^ g := by
    have : ((h + 1) ^ g + (h - 1 + c / h) ^ g) / 2 / h ^ g - 1 < 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg hs.le hcon]
    have h5 : ((h + 1) ^ g + (h - 1 + c / h) ^ g) / 2 / h ^ g ≤ 1 := by linarith
    rwa [div_le_one hp] at h5
  have a2 : 1 / h + 1 / (4 * h ^ 3) ≤ (1 / (h + 1) + 1 / (h - 1 + c / h)) / 2 := by
    have b1 : ∀ x : ℝ, x ^ (-1 : ℝ) = 1 / x := fun x => by rw [Real.rpow_neg_one, one_div]
    rw [b1, b1, b1] at e2
    have b2 : 1 / 4 / h ^ 2 < (1 / (h + 1) + 1 / (h - 1 + c / h)) / 2 / (1 / h) - 1 := by
      rw [div_lt_iff₀ hs]; linarith
    have b3 : (1 / (h + 1) + 1 / (h - 1 + c / h)) / 2 / (1 / h)
        = h * ((1 / (h + 1) + 1 / (h - 1 + c / h)) / 2) := by field_simp
    rw [b3] at b2
    have b4 : 1 / h + 1 / (4 * h ^ 3) = (1 + 1 / 4 / h ^ 2) / h := by field_simp
    rw [b4, div_le_iff₀ h0]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left a1 hB]

end ExpEscape
