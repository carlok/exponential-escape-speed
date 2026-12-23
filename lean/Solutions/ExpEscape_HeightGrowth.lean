import Solutions.ExpEscape_Height
import Solutions.ExpEscape_LogDrift

/-! Quantitative facts about the height, used in the proof of Theorem A (ii). -/

open Set Filter Topology

namespace ExpEscape

/-- The height is `1`-Lipschitz on `[0, ∞)`. -/
theorem height_sub_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : height x - height y ≤ x - y := by
  have h1 := sub_le_tower_sub (height y) (height_nonneg hy) (height x)
    (height_strictMonoOn.monotoneOn (mem_Ici.2 hy) (mem_Ici.2 (hy.trans hxy)) hxy)
  rwa [tower_height hy, tower_height (hy.trans hxy)] at h1

theorem height_mono {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : height y ≤ height x :=
  height_strictMonoOn.monotoneOn (mem_Ici.2 hy) (mem_Ici.2 (hy.trans hxy)) hxy

/-- Taking a root changes the height very little. -/
theorem height_rpow {x a : ℝ} (hx : 1 < x) (ha : 0 < a) (ha1 : a ≤ 1) (hla : -3 ≤ Real.log a)
    (hL : 8 ≤ Real.log (Real.log x)) :
    height x - 6 / Real.log (Real.log x) ≤ height (x ^ a) := by
  have hlx0 : 0 < Real.log x := Real.log_pos hx
  have hlx : 1 < Real.log x := by
    by_contra hcon
    have := Real.log_nonpos hlx0.le (not_lt.1 hcon)
    linarith only [hL, this]
  set L := Real.log (Real.log x) with hLdef
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h1 : Real.log (x ^ a) = a * Real.log x := Real.log_rpow hx0 a
  have h2 : Real.log (a * Real.log x) = Real.log a + L := Real.log_mul ha.ne' hlx0.ne'
  have hpos : 0 < a * Real.log x := mul_pos ha hlx0
  have h3 : 1 < a * Real.log x := by
    by_contra hcon
    have := Real.log_nonpos hpos.le (not_lt.1 hcon)
    linarith only [hla, hL, h2, this]
  have h4 : 1 < x ^ a := Real.one_lt_rpow hx ha
  have hla0 : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
  have e1 : height x = height (Real.log L) + 3 := by
    rw [height_log hx, height_log hlx, height_log (by linarith only [hL] : 1 < Real.log (Real.log x))]; ring
  have e2 : height (x ^ a) = height (Real.log (Real.log a + L)) + 3 := by
    rw [height_log h4, h1, height_log h3, h2, height_log (by linarith only [hla, hL] : 1 < Real.log a + L)]; ring
  have hL' : 0 < Real.log a + L := by linarith only [hla, hL]
  have h5 := height_sub_le (x := Real.log L) (y := Real.log (Real.log a + L))
    (Real.log_nonneg (by linarith only [hla, hL])) (Real.log_le_log hL' (by linarith only [hla0]))
  have h6 : Real.log L - Real.log (Real.log a + L) ≤ 6 / L := by
    rw [← Real.log_div (by linarith only [hL]) hL'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (Nat.ofNat_pos.trans_le hL) hL')).trans ?_
    rw [div_sub_one hL'.ne', div_le_div_iff₀ hL' (by linarith only [hL])]
    linarith only [mul_nonneg (by linarith only [hla] : 0 ≤ Real.log a + 3) (by linarith only [hL] : 0 ≤ L), hla, hL]
  rw [e1, e2]; linarith only [h5, h6]

theorem log_tower {h : ℝ} (hh : 1 ≤ h) : Real.log (tower h) = tower (h - 1) := by
  have := tower_add_one (h := h - 1) (sub_nonneg.2 hh)
  rw [sub_add_cancel] at this
  rw [this, Real.log_exp]

/-- The tower function grows faster than every power, also after a shift. -/
theorem pow_le_tower (j m : ℕ) (C : ℝ) : ∀ᶠ h : ℝ in atTop, C * h ^ m ≤ tower (h - j) := by
  have h1 : Tendsto (fun h : ℝ => C * Real.exp (j + 1) * (h ^ m * Real.exp (-h))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (C * Real.exp (j + 1))
  filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop ((j : ℝ) + 1)] with h h2 h3
  have h4 : tower (h - j) = Real.exp (tower (h - j - 1)) := by
    have := tower_add_one (h := h - j - 1) (by linarith only [h3])
    rwa [sub_add_cancel] at this
  rw [h4]
  refine le_trans ?_ (Real.exp_le_exp.2 (le_tower (h - j - 1) (by linarith only [h3])))
  have h5 : Real.exp (h - j - 1) = Real.exp h * Real.exp (-(j + 1)) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : C * h ^ m = (C * Real.exp (j + 1) * (h ^ m * Real.exp (-h))) *
      (Real.exp h * Real.exp (-(j + 1))) := by
    have e1 : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp ((j : ℝ) + 1) * Real.exp (-(j + 1)) = 1 := by rw [← Real.exp_add]; simp
    calc C * h ^ m = C * h ^ m * (Real.exp (-h) * Real.exp h) *
          (Real.exp ((j : ℝ) + 1) * Real.exp (-(j + 1))) := by rw [e1, e2]; ring
      _ = _ := by ring
  rw [h6, h5]
  exact mul_le_of_le_one_left (by positivity) h2

/-- The left step is almost monotone. -/
theorem leftStep_le {b h v t : ℝ} (hb : 0 ≤ b) (hh : 4 ≤ h) (hbh : 1 + 2 * b ≤ h) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hv : h - t ≤ v) : leftStep b h - t ≤ leftStep b v := by
  have e1 : (1 : ℝ) ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le (zero_lt_four.trans_le hh)]
    linarith only [Real.exp_one_lt_three, hh]
  have hv3 : 3 ≤ v := by linarith only [hh, ht1, hv]
  have e2 : (1 : ℝ) ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith only [hh, ht1, hv])]
    linarith only [Real.exp_one_lt_three, hh, ht1, hv]
  unfold leftStep
  rcases le_total v h with hvh | hvh
  · have h1 : 1 / h ≤ 1 / v := one_div_le_one_div_of_le (by linarith only [hh, ht1, hv]) hvh
    have h2 : b / (h * Real.log h) ≤ b / (v * Real.log v) := by
      have := Real.log_le_log (by linarith only [hh, ht1, hv] : 0 < v) hvh
      gcongr
    linarith only [hv, h1, h2]
  · have h1 : 1 / h - 1 / v ≤ (v - h) / h := by
      rw [div_sub_div _ _ (by linarith only [hh]) (by linarith only [hh, ht1, hv]), div_le_div_iff₀ (mul_pos (zero_lt_four.trans_le hh) (by linarith only [hh, ht1, hv])) (zero_lt_four.trans_le hh)]
      have h0 : 0 ≤ h := by linarith only [hh]
      linarith only [mul_nonneg (sub_nonneg.2 hvh) (mul_nonneg h0 (by linarith only [hv3] : 0 ≤ v - 1))]
    have h2 : b / (h * Real.log h) - b / (v * Real.log v) ≤ 2 * b * (v - h) / h / 3 := by
      have hlog : Real.log v - Real.log h ≤ (v - h) / h := by
        rw [← Real.log_div (by linarith only [hh, ht1, hv]) (by linarith only [hh])]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h3 : v * Real.log v - h * Real.log h ≤ (v - h) * (2 * Real.log v) := by
        have : h * (Real.log v - Real.log h) ≤ v - h := by
          calc h * (Real.log v - Real.log h) ≤ h * ((v - h) / h) := by gcongr
            _ = v - h := by field_simp
        linarith only [this, mul_nonneg (sub_nonneg.2 hvh) (by exact sub_nonneg.2 e2 : 0 ≤ Real.log v - 1)]
      have h4 : b / (h * Real.log h) - b / (v * Real.log v)
          = b * (v * Real.log v - h * Real.log h) / (h * Real.log h * (v * Real.log v)) := by
        field_simp
      rw [h4]
      calc b * (v * Real.log v - h * Real.log h) / (h * Real.log h * (v * Real.log v))
          ≤ b * ((v - h) * (2 * Real.log v)) / (h * 1 * (3 * Real.log v)) := by
            have : 0 ≤ v - h := sub_nonneg.2 hvh
            gcongr
        _ = 2 * b * (v - h) / h / 3 := by field_simp
    have h5 : (v - h) / h * (1 + 2 * b) ≤ v - h := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_four.trans_le hh)]
      exact mul_le_mul_of_nonneg_left hbh (sub_nonneg.2 hvh)
    have h6 : 2 * b * (v - h) / h / 3 ≤ (v - h) / h * (2 * b) := by
      have : 0 ≤ (v - h) / h * (2 * b) :=
        mul_nonneg (div_nonneg (sub_nonneg.2 hvh) (by linarith only [hh])) (by linarith only [hb])
      have e : 2 * b * (v - h) / h / 3 = (v - h) / h * (2 * b) / 3 := by ring
      rw [e]; linarith only [this]
    linarith only [ht, h1, h2, h5, h6]

theorem rpow_third_le (l : ℝ) : ∀ᶠ y : ℝ in atTop, y ^ (1 / 3 : ℝ) ≤ Real.sqrt y + l := by
  have h1 : Tendsto (fun y : ℝ => y ^ (1 / 6 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [h1.eventually_ge_atTop 2, h1.eventually_ge_atTop (-l), eventually_ge_atTop 1]
    with y h2 h3 h4
  have h5 : y ^ (1 / 3 : ℝ) = (y ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans h4)]; norm_num
  have h6 : Real.sqrt y = (y ^ (1 / 6 : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans h4)]; norm_num
  rw [h5, h6]
  nlinarith [mul_nonneg (sq_nonneg (y ^ (1 / 6 : ℝ))) (by exact sub_nonneg.2 h2 : 0 ≤ y ^ (1 / 6 : ℝ) - 2),
    mul_nonneg (by linarith only [h2] : 0 ≤ y ^ (1 / 6 : ℝ)) (by exact sub_nonneg.2 h2 : 0 ≤ y ^ (1 / 6 : ℝ) - 2)]

theorem log_third : -3 ≤ Real.log (1 / 3) ∧ -3 ≤ Real.log (1 / 4) ∧ -3 ≤ Real.log (1 / 8) := by
  have h : ∀ x : ℝ, 0 < x → x ≤ 8 → -3 ≤ Real.log (1 / x) := by
    intro x hx hx8
    rw [one_div, Real.log_inv, neg_le_neg_iff, Real.log_le_iff_le_exp hx]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc x ≤ 2 ^ 3 := by linarith only [hx8]
      _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith only [h1]
  exact ⟨h 3 (by norm_num) (by norm_num), h 4 (by norm_num) (by norm_num),
    h 8 (by norm_num) (by norm_num)⟩

/-- After a right turn the height goes up by almost `1`. -/
theorem right_height (l : ℝ) : ∀ᶠ h : ℝ in atTop,
    h + 1 - 6 / tower (h - 2) ≤ height (Real.exp (Real.sqrt (tower h) + l)) := by
  filter_upwards [eventually_ge_atTop 3, tower_tendsto.eventually (rpow_third_le l),
    tower_tendsto.eventually_gt_atTop 1, pow_le_tower 2 0 8] with h h3 h4 h5 h6
  have e : Real.log (Real.log (tower h)) = tower (h - 2) := by
    rw [log_tower (by linarith only [h3]), log_tower (by linarith only [h3])]; ring_nf
  have h7 := height_rpow h5 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) log_third.1
    (by rw [e]; simpa using h6)
  rw [e, height_tower h (by linarith only [h3])] at h7
  have h8 : 0 ≤ tower h ^ (1 / 3 : ℝ) := by positivity
  have h9 := height_mono (Real.exp_nonneg _) (Real.exp_le_exp.2 h4)
  rw [height_exp h8] at h9
  linarith only [h7, h9]

end ExpEscape
