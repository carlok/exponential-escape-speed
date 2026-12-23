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

set_option maxHeartbeats 1000000 in
/-- After a left turn that lands near `s_n`, the height is at least the left step. Here `A` is
`|s_n|`, and `n` is large or `|s_n|` is. -/
theorem left_height {b b' : ℝ} (hb' : 1 < b') (hbb : b' < b) (l : ℝ) : ∀ᶠ h : ℝ in atTop,
    ∀ (n : ℕ) (A : ℝ), 0 < A → leftStep b (height n) ≤ height A →
      (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) →
      tower (h - 2) / 2 ≤ Real.log A ∧
      leftStep b' h ≤ height (Real.exp (Real.sqrt (Real.log A) + l)) := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (rpow_third_le l)
  have hq : Tendsto (fun h : ℝ => tower (h - 2)) atTop atTop :=
    tower_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hsq : ∀ᶠ q : ℝ in atTop, Real.log (Real.log q) / 2 ≤ Real.log (Real.log (q / 2)) ∧
      8 ≤ Real.log (Real.log (q / 2)) := by
    have t1 : Tendsto (fun q : ℝ => Real.log (Real.log (q / 2))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos))
    filter_upwards [t1.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_ge_atTop 4,
      eventually_gt_atTop 2] with q h1 h2 h3
    refine ⟨?_, h1⟩
    have h4 : Real.log (q / 2) = Real.log q - Real.log 2 := Real.log_div (by linarith only [h3]) (by norm_num)
    have h5 := Real.log_two_lt_d9
    have h6 : Real.log q / 2 ≤ Real.log (q / 2) := by rw [h4]; linarith only [h2, h5]
    have h7 : Real.log (Real.log q / 2) ≤ Real.log (Real.log (q / 2)) :=
      Real.log_le_log (by linarith only [h2]) h6
    rw [Real.log_div (by linarith only [h2]) (by norm_num)] at h7
    have h8 : 2 * Real.log 2 ≤ Real.log (Real.log q) := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num; exact h2)
    linarith only [h1, h5, h7]
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (1 + 2 * b), pow_le_tower 2 0 8,
    pow_le_tower 4 2 (18 / (b - b')), pow_le_tower 4 0 18, hq.eventually hsq,
    tower_tendsto.eventually_gt_atTop 1, hq.eventually_ge_atTop (2 * Y), hq.eventually_ge_atTop 6,
    pow_le_tower 2 0 2]
    with h h5 hbh h8 hpow h18 hsq' ht1 hqY hq6 hq2 n A hA hstep hcase
  have hb0 : 0 < b := by linarith only [hb', hbb]
  set q := tower (h - 2) with hqdef
  have e1 : Real.log (tower h) = tower (h - 1) := log_tower (by linarith only [hb', hbb, hbh])
  have e2 : Real.log (Real.log (tower h)) = q := by
    rw [e1, log_tower (by linarith only [hb', hbb, hbh]), hqdef]; ring_nf
  have e4 : Real.log (Real.log q) = tower (h - 4) := by
    rw [hqdef, log_tower (by linarith only [hb', hbb, hbh]), log_tower (by linarith only [hb', hbb, h5, hbh])]; ring_nf
  have h8' : (8 : ℝ) ≤ q := by simpa using h8
  have r8 := height_rpow ht1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) log_third.2.2
    (by rw [e2]; exact h8')
  have r4 := height_rpow ht1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) log_third.2.1
    (by rw [e2]; exact h8')
  rw [e2, height_tower h (by linarith only [hb', hbb, hbh])] at r8 r4
  have hq0 : 0 < q := by linarith only [h8']
  have h6q : 6 / q ≤ 1 := by rw [div_le_one hq0]; exact hq6
  have hlt0 : 0 < Real.log (tower h) := Real.log_pos ht1
  have hrp8 : 0 ≤ tower h ^ (1 / 8 : ℝ) := by positivity
  have hrp4 : 0 ≤ tower h ^ (1 / 4 : ℝ) := by positivity
  -- lower bounds for `log A` and for the height of `A`
  obtain ⟨hy, hHA⟩ : q / 2 ≤ Real.log A ∧ leftStep b h - 6 / q ≤ height A := by
    rcases hcase with hn | hA4
    · have hn1 : height (tower h ^ (1 / 8 : ℝ)) ≤ height n := height_mono hrp8 hn
      have hnh : h - 6 / q ≤ height n := r8.trans hn1
      have h9 := leftStep_le hb0.le (by linarith only [hb', hbb, h5, hbh] : (4 : ℝ) ≤ h) hbh (by positivity) h6q hnh
      refine ⟨?_, h9.trans hstep⟩
      have hn2 : (1 : ℝ) < n := lt_of_lt_of_le (Real.one_lt_rpow ht1 (by norm_num)) hn
      have h10 : height (Real.log n) ≤ height A := by
        have h11 := height_log hn2
        refine le_trans ?_ hstep
        have h12 : 4 ≤ height n := by linarith only [h5, r8, h6q, hn1]
        have h13 : 0 ≤ 1 / height n + b / (height n * Real.log (height n)) := by
          have := Real.log_nonneg (by linarith only [hb', hbb, hbh, r8, h6q, hn1] : 1 ≤ height n)
          exact (add_pos_of_pos_of_nonneg (div_pos one_pos (Nat.ofNat_pos.trans_le h12)) (div_nonneg hb0.le (mul_nonneg (Nat.ofNat_pos.trans_le h12).le this))).le
        unfold leftStep; linarith only [h11, h13]
      have h14 : Real.log n ≤ A := (height_strictMonoOn.le_iff_le
        (mem_Ici.2 (Real.log_nonneg hn2.le)) (mem_Ici.2 hA.le)).1 h10
      have h15 : 1 / 8 * Real.log (tower h) ≤ A := by
        rw [← Real.log_rpow (zero_lt_one.trans ht1)]
        exact (Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _) hn).trans h14
      have h16 := Real.log_le_log (by positivity) h15
      rw [Real.log_mul (by norm_num) hlt0.ne', e2] at h16
      linarith only [log_third.2.2, h8', h16]
    · have h9 : q / 2 ≤ tower h ^ (1 / 4 : ℝ) := by
        have h10 : Real.log q ≤ q / 2 := by
          have := Real.log_le_sub_one_of_pos (by exact div_pos hq0 Nat.ofNat_pos : 0 < q / 4)
          rw [Real.log_div hq0.ne' (by norm_num)] at this
          have h4 : Real.log 4 ≤ 2 * 0.7 := by
            have : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
            rw [this, Real.log_rpow (by norm_num)]
            have := Real.log_two_lt_d9
            linarith only [this]
          linarith only [h8', this, h4]
        have h11 : 0 ≤ tower h ^ (1 / 4 : ℝ) := hrp4
        have h12 : Real.log (tower h ^ (1 / 4 : ℝ)) = 1 / 4 * Real.exp q := by
          rw [Real.log_rpow (zero_lt_one.trans ht1), ← e2, Real.exp_log hlt0]
        have h13 : q / 2 ≤ 1 / 4 * Real.exp q := by
          nlinarith only [Real.quadratic_le_exp_of_nonneg hq0.le, h8', hq0, hq6]
        calc q / 2 ≤ Real.log (tower h ^ (1 / 4 : ℝ)) := by rw [h12]; exact h13
          _ ≤ tower h ^ (1 / 4 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _)
          _ ≤ _ := by linarith only
      refine ⟨h9.trans hA4, ?_⟩
      have h10 : height A = height (Real.log A) + 1 := by
        have := height_exp (hrp4.trans hA4)
        rwa [Real.exp_log hA] at this
      have h11 := height_mono hrp4 hA4
      have h12 : leftStep b h ≤ h + 1 := by
        have h13 : 1 ≤ Real.log h := by
          rw [Real.le_log_iff_exp_le (by linarith only [hb', hbb, hbh])]
          linarith only [Real.exp_one_lt_three, hb', hbb, hbh]
        have h14 : 1 / h ≤ 1 := by rw [div_le_one (by linarith only [hb', hbb, hbh])]; linarith only [hb', hbb, hbh]
        have h15 : b / (h * Real.log h) ≤ 1 := by
          rw [div_le_one (by nlinarith only [hb', hbb, hbh, h13, h5])]
          nlinarith only [hb', hbb, hbh, h13, h5]
        unfold leftStep; linarith only [h14, h15]
      rw [h10]; linarith only [r4, h11, h12]
  refine ⟨hy, ?_⟩
  set y := Real.log A with hydef
  have hyY : Y ≤ y := by linarith only [hqY, hy]
  have hy1 : 1 < y := by linarith only [h8', hy]
  have h20 := hY y hyY
  have h21 : Real.log (Real.log (q / 2)) ≤ Real.log (Real.log y) := by
    have h22 : 1 < q / 2 := by linarith only [h8']
    exact Real.log_le_log (Real.log_pos h22) (Real.log_le_log (by linarith only [h8']) hy)
  have h23 := height_rpow hy1 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) log_third.1
    (hsq'.2.trans h21)
  have h24 : height A = height y + 1 := by
    have := height_exp (by linarith only [h8', hy] : 0 ≤ y)
    rwa [hydef, Real.exp_log hA] at this
  have h25 : height (y ^ (1 / 3 : ℝ)) + 1 ≤ height (Real.exp (Real.sqrt y + l)) := by
    rw [← height_exp (by positivity)]
    exact height_mono (Real.exp_nonneg _) (Real.exp_le_exp.2 h20)
  have ht4 : 18 ≤ tower (h - 4) := by simpa using h18
  have h26 : 6 / Real.log (Real.log y) ≤ 12 / tower (h - 4) := by
    have h27 : tower (h - 4) / 2 ≤ Real.log (Real.log y) := by
      rw [← e4]; exact hsq'.1.trans h21
    calc 6 / Real.log (Real.log y) ≤ 6 / (tower (h - 4) / 2) := by gcongr
      _ = 12 / tower (h - 4) := by field_simp; norm_num
  have h28 : 6 / q ≤ 6 / tower (h - 4) := by
    have : tower (h - 4) ≤ q := by
      have h29 := Real.log_le_sub_one_of_pos hq0
      have h30 : 0 < Real.log q := Real.log_pos (by linarith only [h8'])
      have h31 := Real.log_le_sub_one_of_pos h30
      rw [← e4]; linarith
    gcongr
  have h32 : 18 / tower (h - 4) ≤ (b - b') / (h * Real.log h) := by
    have hd : 0 < b - b' := sub_pos.2 hbb
    have hl1 : 0 < Real.log h := Real.log_pos (by linarith only [hb', hbb, hbh])
    have hl2 : Real.log h ≤ h := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < h)]
    rw [div_le_div_iff₀ (by linarith only [ht4]) (mul_pos (Nat.ofNat_pos.trans_le h5) hl1)]
    have h33 : 18 * h ^ 2 ≤ (b - b') * tower (h - 4) := by
      have := mul_le_mul_of_nonneg_left hpow hd.le
      calc 18 * h ^ 2 = (b - b') * (18 / (b - b') * h ^ 2) := by field_simp
        _ ≤ _ := by simpa using this
    calc 18 * (h * Real.log h) ≤ 18 * h ^ 2 := by rw [pow_two]; gcongr
      _ ≤ _ := h33
  have h34 : leftStep b' h = leftStep b h - (b - b') / (h * Real.log h) := by
    unfold leftStep; ring
  have h35 : 12 / tower (h - 4) + 6 / tower (h - 4) = 18 / tower (h - 4) := by ring
  rw [h34]
  linarith only [hHA, h23, h24, h25, h26, h28, h32, h35]

end ExpEscape
