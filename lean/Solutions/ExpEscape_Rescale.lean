import Solutions.ExpEscape_HeightGrowth

/-! Other heights. The paper allows every height `Θ ∘ H`, where `Θ` is increasing and commutes with
`x ↦ x + 1`. We only need that `Θ` is Lipschitz, not that it is differentiable. -/

open Set Filter Topology

namespace ExpEscape

/-- A change of the height, with Lipschitz constant `K`. -/
structure Rescaling (Θ : ℝ → ℝ) (K : ℝ) : Prop where
  mono : StrictMono Θ
  add_one : ∀ x, Θ (x + 1) = Θ x + 1
  zero : Θ 0 = 0
  lip : ∀ x y, x ≤ y → Θ y - Θ x ≤ K * (y - x)

/-- The height `Θ ∘ H`. -/
noncomputable def ht (Θ : ℝ → ℝ) (x : ℝ) : ℝ := Θ (height x)

theorem rescaling_id : Rescaling (fun x => x) 1 :=
  ⟨strictMono_id, fun _ => rfl, rfl, fun x y _ => by rw [one_mul]⟩

/-- The heights of the paper: `Θ` is increasing, continuously differentiable, and commutes with
`x ↦ x + 1`. -/
theorem rescaling_of_contDiff {Θ : ℝ → ℝ} (hmono : StrictMono Θ) (hadd : ∀ x, Θ (x + 1) = Θ x + 1)
    (h0 : Θ 0 = 0) (hsm : ContDiff ℝ 1 Θ) : ∃ K, Rescaling Θ K := by
  have hper : Function.Periodic (deriv Θ) 1 := fun x => by
    rw [← deriv_comp_add_const, funext hadd, deriv_add_const]
  obtain ⟨K, hK⟩ := (hper.isBounded_of_continuous one_ne_zero (hsm.continuous_deriv le_rfl)).bddAbove
  exact ⟨K, hmono, hadd, h0, fun x y hxy => image_sub_le_mul_sub_of_deriv_le
    (hsm.differentiable one_ne_zero) (fun t => hK ⟨t, rfl⟩) hxy⟩

namespace Rescaling

variable {Θ : ℝ → ℝ} {K : ℝ}

theorem one_le (hΘ : Rescaling Θ K) : 1 ≤ K := by
  have h1 := hΘ.lip 0 (0 + 1) (by norm_num)
  rw [hΘ.add_one] at h1
  linarith only [h1]

theorem natCast (hΘ : Rescaling Θ K) (n : ℕ) : Θ n = n := by
  induction n with
  | zero => simpa using hΘ.zero
  | succ n ih => push_cast; rw [hΘ.add_one, ih]

/-- `Θ` moves no point by more than one. -/
theorem near (hΘ : Rescaling Θ K) {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ Θ x ∧ Θ x ≤ x + 1 := by
  have h1 := hΘ.mono.monotone (Nat.floor_le hx)
  have h2 := hΘ.mono.monotone (Nat.lt_floor_add_one x).le
  rw [hΘ.natCast] at h1
  rw [hΘ.add_one, hΘ.natCast] at h2
  constructor
  · linarith only [h1, Nat.lt_floor_add_one x]
  · linarith only [h2, Nat.floor_le hx]

theorem nonneg (hΘ : Rescaling Θ K) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Θ x := by
  have := hΘ.mono.monotone hx
  rwa [hΘ.zero] at this

theorem le_of_le (hΘ : Rescaling Θ K) {c x : ℝ} (h0 : 0 ≤ Θ x) (h : c + 1 ≤ Θ x) : c ≤ x := by
  have hx : 0 ≤ x := by
    by_contra hcon
    have := hΘ.mono (not_le.1 hcon)
    rw [hΘ.zero] at this
    linarith only [h0, this]
  linarith only [(hΘ.near hx).2, h]

theorem tendsto (hΘ : Rescaling Θ K) : Tendsto Θ atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact (hΘ.near hx).1

/-- A bound from below survives, with the error multiplied by `K`. -/
theorem lower (hΘ : Rescaling Θ K) {x y t : ℝ} (ht : 0 ≤ t) (h : x - t ≤ y) : Θ x - K * t ≤ Θ y := by
  have h1 := hΘ.lip (x - t) x (by linarith only [ht])
  have h2 := hΘ.mono.monotone h
  have h3 : K * (x - (x - t)) = K * t := by ring
  linarith only [h1, h2, h3]

theorem pow_le (hΘ : Rescaling Θ K) (j m : ℕ) (C : ℝ) :
    ∀ᶠ h : ℝ in atTop, C * Θ h ^ m ≤ tower (h - j) := by
  filter_upwards [pow_le_tower j m (|C| * 2 ^ m), eventually_ge_atTop 1] with h h1 h2
  have h3 := hΘ.nonneg (by linarith only [h2] : 0 ≤ h)
  have h4 : Θ h ≤ 2 * h := by linarith only [(hΘ.near (by linarith only [h2] : 0 ≤ h)).2, h2]
  calc C * Θ h ^ m ≤ |C| * (2 * h) ^ m := by
        gcongr
        exact le_abs_self C
    _ = |C| * 2 ^ m * h ^ m := by rw [mul_pow]; ring
    _ ≤ _ := h1

theorem ht_exp (hΘ : Rescaling Θ K) {x : ℝ} (hx : 0 ≤ x) : ht Θ (Real.exp x) = ht Θ x + 1 := by
  unfold ht; rw [height_exp hx, hΘ.add_one]

theorem ht_log (hΘ : Rescaling Θ K) {x : ℝ} (hx : 1 < x) : ht Θ x = ht Θ (Real.log x) + 1 := by
  unfold ht; rw [height_log hx, hΘ.add_one]

theorem ht_strictMonoOn (hΘ : Rescaling Θ K) : StrictMonoOn (ht Θ) (Ici 0) :=
  fun _ hx _ hy hxy => hΘ.mono (height_strictMonoOn hx hy hxy)

theorem ht_mono (hΘ : Rescaling Θ K) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : ht Θ y ≤ ht Θ x :=
  hΘ.mono.monotone (height_mono hy hxy)

theorem ht_tower (_ : Rescaling Θ K) {h : ℝ} (hh : 0 ≤ h) : ht Θ (tower h) = Θ h := by
  unfold ht; rw [height_tower h hh]

theorem ht_tendsto (hΘ : Rescaling Θ K) : Tendsto (ht Θ) atTop atTop :=
  hΘ.tendsto.comp height_tendsto

/-- Taking a root changes the height very little. -/
theorem ht_rpow (hΘ : Rescaling Θ K) {x a : ℝ} (hx : 1 < x) (ha : 0 < a) (ha1 : a ≤ 1)
    (hla : -3 ≤ Real.log a) (hL : 8 ≤ Real.log (Real.log x)) :
    ht Θ x - K * (6 / Real.log (Real.log x)) ≤ ht Θ (x ^ a) :=
  hΘ.lower (div_nonneg (by norm_num) (by linarith only [hL])) (height_rpow hx ha ha1 hla hL)

theorem right_height (hΘ : Rescaling Θ K) (l : ℝ) : ∀ᶠ h : ℝ in atTop,
    Θ h + 1 - K * (6 / tower (h - 2)) ≤ ht Θ (Real.exp (Real.sqrt (tower h) + l)) := by
  filter_upwards [ExpEscape.right_height l, eventually_ge_atTop 2] with h h1 h2
  rw [← hΘ.add_one]
  exact hΘ.lower (div_nonneg (by norm_num) (tower_nonneg (by linarith only [h2]))) h1

set_option maxHeartbeats 1000000 in
/-- After a left turn that lands near `s_n`, the height is at least the left step. Here `A` is
`|s_n|`, and `n` is large or `|s_n|` is. -/
theorem left_height (hΘ : Rescaling Θ K) {b b' : ℝ} (hb' : 1 < b') (hbb : b' < b) (l : ℝ) :
    ∀ᶠ h : ℝ in atTop,
    ∀ (n : ℕ) (A : ℝ), 0 < A → leftStep b (ht Θ n) ≤ ht Θ A →
      (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) →
      tower (h - 2) / 2 ≤ Real.log A ∧
      leftStep b' (Θ h) ≤ ht Θ (Real.exp (Real.sqrt (Real.log A) + l)) := by
  have hK := hΘ.one_le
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
  filter_upwards [hΘ.tendsto.eventually_ge_atTop 5, hΘ.tendsto.eventually_ge_atTop (1 + 2 * b), pow_le_tower 2 0 8,
    hΘ.pow_le 4 2 (18 * K / (b - b')), pow_le_tower 4 0 18, hq.eventually hsq,
    tower_tendsto.eventually_gt_atTop 1, hq.eventually_ge_atTop (2 * Y), hq.eventually_ge_atTop (6 * K),
    pow_le_tower 2 0 2, eventually_ge_atTop 5]
    with h h5 hbh h8 hpow h18 hsq' ht1 hqY hq6 hq2 hh5 n A hA hstep hcase
  set v := Θ h with hv
  have hb0 : 0 < b := by linarith only [hb', hbb]
  set q := tower (h - 2) with hqdef
  have e1 : Real.log (tower h) = tower (h - 1) := log_tower (by linarith only [hh5])
  have e2 : Real.log (Real.log (tower h)) = q := by
    rw [e1, log_tower (by linarith only [hh5]), hqdef]; ring_nf
  have e4 : Real.log (Real.log q) = tower (h - 4) := by
    rw [hqdef, log_tower (by linarith only [hh5]), log_tower (by linarith only [hh5])]; ring_nf
  have h8' : (8 : ℝ) ≤ q := by simpa using h8
  have r8 := hΘ.ht_rpow ht1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) log_third.2.2
    (by rw [e2]; exact h8')
  have r4 := hΘ.ht_rpow ht1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) log_third.2.1
    (by rw [e2]; exact h8')
  rw [e2, hΘ.ht_tower (by linarith only [hh5])] at r8 r4
  have hq0 : 0 < q := by linarith only [h8']
  have h6q : K * (6 / q) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hq0]; linarith only [hq6]
  have h6q0 : 0 ≤ K * (6 / q) := mul_nonneg (by linarith only [hK]) (by positivity)
  have hq6' : 6 ≤ q := by linarith only [hq6, hK]
  have hlt0 : 0 < Real.log (tower h) := Real.log_pos ht1
  have hrp8 : 0 ≤ tower h ^ (1 / 8 : ℝ) := by positivity
  have hrp4 : 0 ≤ tower h ^ (1 / 4 : ℝ) := by positivity
  -- lower bounds for `log A` and for the height of `A`
  obtain ⟨hy, hHA⟩ : q / 2 ≤ Real.log A ∧ leftStep b v - K * (6 / q) ≤ ht Θ A := by
    rcases hcase with hn | hA4
    · have hn1 : ht Θ (tower h ^ (1 / 8 : ℝ)) ≤ ht Θ n := hΘ.ht_mono hrp8 hn
      have hnh : v - K * (6 / q) ≤ ht Θ n := r8.trans hn1
      have h9 := leftStep_le hb0.le (by linarith only [h5] : (4 : ℝ) ≤ v) hbh h6q0 h6q hnh
      refine ⟨?_, h9.trans hstep⟩
      have hn2 : (1 : ℝ) < n := lt_of_lt_of_le (Real.one_lt_rpow ht1 (by norm_num)) hn
      have h10 : ht Θ (Real.log n) ≤ ht Θ A := by
        have h11 := hΘ.ht_log hn2
        refine le_trans ?_ hstep
        have h12 : 4 ≤ ht Θ n := by linarith only [h5, r8, h6q, hn1]
        have h13 : 0 ≤ 1 / ht Θ n + b / (ht Θ n * Real.log (ht Θ n)) := by
          have := Real.log_nonneg (by linarith only [h12] : 1 ≤ ht Θ n)
          exact (add_pos_of_pos_of_nonneg (div_pos one_pos (Nat.ofNat_pos.trans_le h12)) (div_nonneg hb0.le (mul_nonneg (Nat.ofNat_pos.trans_le h12).le this))).le
        unfold leftStep; linarith only [h11, h13]
      have h14 : Real.log n ≤ A := (hΘ.ht_strictMonoOn.le_iff_le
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
          nlinarith only [Real.quadratic_le_exp_of_nonneg hq0.le, h8', hq0]
        calc q / 2 ≤ Real.log (tower h ^ (1 / 4 : ℝ)) := by rw [h12]; exact h13
          _ ≤ tower h ^ (1 / 4 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _)
          _ ≤ _ := by linarith only
      refine ⟨h9.trans hA4, ?_⟩
      have h10 : ht Θ A = ht Θ (Real.log A) + 1 := by
        have := hΘ.ht_exp (hrp4.trans hA4)
        rwa [Real.exp_log hA] at this
      have h11 := hΘ.ht_mono hrp4 hA4
      have h12 : leftStep b v ≤ v + 1 := by
        have h13 : 1 ≤ Real.log v := by
          rw [Real.le_log_iff_exp_le (by linarith only [hb', hbb, hbh])]
          linarith only [Real.exp_one_lt_three, hb', hbb, hbh]
        have h14 : 1 / v ≤ 1 := by rw [div_le_one (by linarith only [hb', hbb, hbh])]; linarith only [hb', hbb, hbh]
        have h15 : b / (v * Real.log v) ≤ 1 := by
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
  have h23 := hΘ.ht_rpow hy1 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) log_third.1
    (hsq'.2.trans h21)
  have h24 : ht Θ A = ht Θ y + 1 := by
    have := hΘ.ht_exp (by linarith only [h8', hy] : 0 ≤ y)
    rwa [hydef, Real.exp_log hA] at this
  have h25 : ht Θ (y ^ (1 / 3 : ℝ)) + 1 ≤ ht Θ (Real.exp (Real.sqrt y + l)) := by
    rw [← hΘ.ht_exp (by positivity)]
    exact hΘ.ht_mono (Real.exp_nonneg _) (Real.exp_le_exp.2 h20)
  have ht4 : 18 ≤ tower (h - 4) := by simpa using h18
  have h26 : K * (6 / Real.log (Real.log y)) ≤ K * (12 / tower (h - 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hK])
    have h27 : tower (h - 4) / 2 ≤ Real.log (Real.log y) := by
      rw [← e4]; exact hsq'.1.trans h21
    calc 6 / Real.log (Real.log y) ≤ 6 / (tower (h - 4) / 2) := by gcongr
      _ = 12 / tower (h - 4) := by field_simp; norm_num
  have h28 : K * (6 / q) ≤ K * (6 / tower (h - 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hK])
    have : tower (h - 4) ≤ q := by
      have h29 := Real.log_le_sub_one_of_pos hq0
      have h30 : 0 < Real.log q := Real.log_pos (by linarith only [h8'])
      have h31 := Real.log_le_sub_one_of_pos h30
      rw [← e4]; linarith
    gcongr
  have h32 : 18 * K / tower (h - 4) ≤ (b - b') / (v * Real.log v) := by
    have hd : 0 < b - b' := sub_pos.2 hbb
    have hl1 : 0 < Real.log v := Real.log_pos (by linarith only [h5])
    have hl2 : Real.log v ≤ v := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < v)]
    rw [div_le_div_iff₀ (by linarith only [ht4]) (mul_pos (Nat.ofNat_pos.trans_le h5) hl1)]
    have h33 : 18 * K * v ^ 2 ≤ (b - b') * tower (h - 4) := by
      have := mul_le_mul_of_nonneg_left hpow hd.le
      calc 18 * K * v ^ 2 = (b - b') * (18 * K / (b - b') * v ^ 2) := by field_simp
        _ ≤ _ := by simpa using this
    calc 18 * K * (v * Real.log v) ≤ 18 * K * v ^ 2 := by rw [pow_two]; gcongr
      _ ≤ _ := h33
  have h34 : leftStep b' v = leftStep b v - (b - b') / (v * Real.log v) := by
    unfold leftStep; ring
  have h35 : K * (12 / tower (h - 4)) + K * (6 / tower (h - 4)) = 18 * K / tower (h - 4) := by ring
  rw [h34]
  linarith only [hHA, h23, h24, h25, h26, h28, h32, h35]

end Rescaling

end ExpEscape
