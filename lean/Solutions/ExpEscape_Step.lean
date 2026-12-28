import Solutions.ExpEscape_OneStep

/-! The one-step inequality averaged over short windows of heights. In the height variable the map
`u ↦ v e^u + l` is a translation by `1`, up to a tiny error, and `u ↦ v T(H(u) - δ) + l` is a
translation by `-δ`. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

theorem continuous_tower : Continuous tower := by
  refine continuous_iff_continuousAt.2 fun h => ?_
  rcases lt_or_ge 0 h with hh | hh
  · exact continuousAt_tower hh
  · refine (continuousAt_id (x := h)).congr ?_
    filter_upwards [Iio_mem_nhds (show h < 1 by linarith only [hh])] with y hy
    have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.2 hy
    simp [tower, this]

/-- The fraction as a function of the height. -/
noncomputable def gh (E : Set ℂ) (x : ℝ) : ℝ := frac E (tower x)

theorem gh_nonneg (E : Set ℂ) (x : ℝ) : 0 ≤ gh E x := frac_nonneg _ _
theorem gh_le_one (E : Set ℂ) (x : ℝ) : gh E x ≤ 1 := frac_le_one _ _
theorem continuous_gh {E : Set ℂ} (hE : MeasurableSet E) : Continuous (gh E) :=
  (continuous_frac hE).comp continuous_tower

/-- In the height variable, `w = v T + l` is close to `T`, together with the derivative. -/
theorem shift_map (l : ℝ) {k : ℝ} (hk1 : -1 < k) : ∀ᶠ x : ℝ in atTop,
    ∀ s, x ≤ s → ∀ v, 1 / x ^ 2 ≤ v → v ≤ 3 →
      1 ≤ tower (s + k) * v + l ∧ |height (tower (s + k) * v + l) - (s + k)| ≤ 1 / (100 * x ^ 2) ∧
      |hder (tower (s + k) * v + l) * ((hder (tower (s + k)))⁻¹ * v) - 1| ≤ 1 / (100 * x ^ 2) := by
  filter_upwards [eventually_ge_atTop 4, pow_le_tower 2 4 4000, pow_le_tower 1 4 (1000 * (|l| + 1))]
    with x hx e1 e2 s hs v hv1 hv2
  have hx0 : 0 < x := zero_lt_four.trans_le hx
  have hx2 : 0 < x ^ 2 := pow_pos hx0 _
  have hx16 : 16 ≤ x ^ 2 := by nlinarith only [hx]
  have hx4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
  push_cast at e1 e2
  set σ := tower (s + k - 1) with hσ
  have hσ1 : 4000 * x ^ 4 ≤ σ := e1.trans (tower_mono (by linarith only [hx]) (by linarith only [hk1, hs]))
  have hT1 : 1000 * (|l| + 1) * x ^ 4 ≤ tower (s + k) := e2.trans (tower_mono (by linarith only [hx]) (by linarith only [hk1, hs]))
  have hTσ : tower (s + k) = Real.exp σ := by
    have := tower_add_one (h := s + k - 1) (by linarith only [hk1, hx, hs])
    rwa [sub_add_cancel] at this
  have hTh : height (tower (s + k)) = s + k := height_tower _ (by linarith only [hk1, hx, hs])
  set T := tower (s + k) with hT
  have hT0 : 0 < T := by rw [hTσ]; exact Real.exp_pos _
  set w := T * v + l with hw
  have hl0 := abs_nonneg l
  have hl1 := neg_abs_le l
  have hl2 := le_abs_self l
  set z := x ^ 2 with hz
  rw [hx4] at hσ1 hT1
  have hv0 : 0 < v := lt_of_lt_of_le (div_pos one_pos hx2) hv1
  have hTv : T / z ≤ T * v := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hv1 hT0.le
  have hTz : 1000 * (|l| + 1) * z ≤ T / z := by
    rw [le_div_iff₀ hx2]; linarith only [hT1]
  have hlz : |l| ≤ |l| * z := le_mul_of_one_le_right hl0 (by linarith only [hx16])
  have hw1 : T / z / 2 ≤ w := by
    have : |l| * z ≤ T / z / 2 := by nlinarith only [hTz, hl0, hx2]
    linarith only [hw, hTv, this, hlz, hl1]
  have hw0 : 0 < w := lt_of_lt_of_le (div_pos (div_pos hT0 hx2) Nat.ofNat_pos) hw1
  have hw1' : 500 * z ≤ w := by nlinarith only [hw1, hTz, mul_nonneg hl0 hx2.le]
  have hw2 : w ≤ 4 * T := by
    have h1 : T * v ≤ T * 3 := mul_le_mul_of_nonneg_left hv2 hT0.le
    have h2 : |l| ≤ T := by
      have : 1000 * (|l| + 1) * 1 ≤ 1000 * (|l| + 1) * (z * z) := by gcongr; nlinarith only [hx16]
      linarith only [this, hT1, hl0]
    linarith only [hw, h1, h2, hl2]
  have hwone : 1 ≤ w := by linarith only [hl0, hl1, hx16, hTv, hTz, hlz]
  have hσ0 : 0 < σ := lt_of_lt_of_le (mul_pos Nat.ofNat_pos (mul_pos hx2 hx2)) hσ1
  -- logarithms
  have hlogT : Real.log T = σ := by rw [hTσ, Real.log_exp]
  set q := Real.log w with hq
  have hq1 : q - σ ≤ 2 * z := by
    have h1 : q ≤ Real.log (4 * T) := Real.log_le_log hw0 hw2
    rw [Real.log_mul (by norm_num) hT0.ne', hlogT] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith only [h1, h2, hx16]
  have hq2 : σ - q ≤ 2 * z := by
    have h1 : Real.log (T / (2 * z)) ≤ q :=
      Real.log_le_log (div_pos hT0 (mul_pos Nat.ofNat_pos hx2)) (by rw [mul_comm, ← div_div]; exact hw1)
    rw [Real.log_div hT0.ne' (by positivity), hlogT] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * z)
    linarith only [h1, h2]
  have hσz : 2 * z ≤ σ / (2000 * z) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hσ1]
  set t := 1 / (2000 * z) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 1000 := by
    rw [ht]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hx16])
  have hσt : σ / (2000 * z) = σ * t := by rw [ht]; ring
  rw [hσt] at hσz
  have hσbig : 100 ≤ σ := by nlinarith only [hσ1, hx16]
  have hqone : 1 ≤ q := by nlinarith only [hq2, hσz, ht1, hσbig]
  have hq0 : 0 < q := by linarith only [ht0, ht1, hqone]
  have hgoal : 1 / (100 * z) = 20 * t := by rw [ht]; field_simp; norm_num
  rw [hgoal]
  refine ⟨hwone, ?_, ?_⟩
  · have h1 : height w = height q + 1 := height_log' hwone
    have h2 : s + k = height σ + 1 := by
      rw [← hTh, height_log' (by linarith only [hTσ, Real.add_one_le_exp σ, hl0, hl1, hx16, hTv, hTz, hlz, hw2, ht0, ht1]), hlogT]
    rw [h1, h2, add_sub_add_right_eq_sub, abs_le]
    have hbd : ∀ a b : ℝ, σ / 2 ≤ b → b ≤ a → a - b ≤ 2 * z → height a - height b ≤ 20 * t := by
      intro a b hb hba hab
      refine (height_sub_le_div (by linarith only [ht0, ht1, hσbig, hb]) hba).trans ?_
      rw [div_le_iff₀ (by linarith only [ht0, ht1, hσbig, hb])]
      nlinarith only [hab, hσz, mul_le_mul_of_nonneg_left hb ht0.le, mul_pos hσ0 ht0]
    have hσ2 : σ / 2 ≤ q := by nlinarith only [hq2, hσz, ht1, hσ0]
    rcases le_total q σ with h | h
    · have h3 := hbd σ q hσ2 h hq2
      have h4 := height_mono hq0.le h
      constructor <;> linarith
    · have h3 := hbd q σ (by linarith only [ht0, ht1, hσbig]) h hq1
      have h4 := height_mono hσ0.le h
      constructor <;> linarith
  · have h1 : hder w = hder q / w := hder_log hwone
    have h2 : hder T = hder σ / T := by
      rw [hder_log (by linarith only [hTσ, Real.add_one_le_exp σ, hl0, hl1, hx16, hTv, hTz, hlz, hw2, ht0, ht1]), hlogT]
    have hdq := hder_pos q
    have hdσ := hder_pos σ
    have h3 : hder w * ((hder T)⁻¹ * v) = (T * v / w) * (hder q / hder σ) := by
      rw [h1, h2]; field_simp
    rw [h3]
    set A := T * v / w with hA
    set B := hder q / hder σ with hB
    have hA1 : |A - 1| ≤ 4 * t := by
      have : A - 1 = -l / w := by
        rw [hA, div_sub_one hw0.ne', show T * v - w = -l by linarith only [hw]]
      rw [this, abs_div, abs_neg, abs_of_pos hw0, div_le_iff₀ hw0]
      have h5 : t * (T / z / 2) ≤ t * w := mul_le_mul_of_nonneg_left hw1 ht0.le
      have h6 : t * (1000 * (|l| + 1) * z) ≤ t * (T / z) := mul_le_mul_of_nonneg_left hTz ht0.le
      have h7 : t * z = 1 / 2000 := by rw [ht]; field_simp
      have h8 : t * (1000 * (|l| + 1) * z) = 1000 * (|l| + 1) * (t * z) := by ring
      rw [h8, h7] at h6
      nlinarith only [h5, h6, hl0]
    have hB1 : |B - 1| ≤ 3 * t := by
      rcases le_total q σ with h | h
      · have h4 : 1 ≤ B := by rw [hB, one_le_div hdσ]; exact hder_antitone h
        have h5 : B ≤ (σ / q) ^ 2 := by rw [hB, div_le_iff₀ hdσ]; exact hder_ratio hqone h
        have h6 : σ / q ≤ 1 + 1.2 * t := by
          rw [div_le_iff₀ hq0]
          nlinarith only [hq2, hσz, ht1, ht0, hσ0, mul_pos hσ0 ht0, mul_le_mul_of_nonneg_left ht1 (mul_pos hσ0 ht0).le]
        have h7 : (σ / q) ^ 2 ≤ (1 + 1.2 * t) ^ 2 := by gcongr
        rw [abs_of_nonneg (by linarith only [h4])]
        nlinarith only [h5, h7, ht0, ht1]
      · have h4 : B ≤ 1 := by rw [hB, div_le_one hdσ]; exact hder_antitone h
        have h5 : 1 ≤ (q / σ) ^ 2 * B := by
          rw [hB, ← mul_div_assoc, one_le_div hdσ]; exact hder_ratio (by linarith only [ht0, ht1, hσbig]) h
        have h6 : q / σ ≤ 1 + t := by
          rw [div_le_iff₀ hσ0]; nlinarith only [hq1, hσz]
        have h7 : (q / σ) ^ 2 ≤ (1 + t) ^ 2 := by gcongr
        have hB0 : 0 < B := div_pos hdq hdσ
        rw [abs_of_nonpos (by linarith only [h4])]
        have h8 := mul_le_mul_of_nonneg_right h7 hB0.le
        have h10 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * t + t ^ 2)
        have h11 := mul_le_mul_of_nonneg_left ht1 ht0.le
        linarith only [h5, h8, h10, h11, ht0]
    have h9 : A * B - 1 = (A - 1) * B + (B - 1) := by ring
    rw [h9]
    have hB0 : 0 < B := div_pos hdq hdσ
    have hB2 : B ≤ 2 := by linarith only [(abs_le.1 hB1).2, ht0, ht1, hB1]
    calc |(A - 1) * B + (B - 1)| ≤ |(A - 1) * B| + |B - 1| := abs_add_le _ _
      _ ≤ 4 * t * 2 + 3 * t := by
          rw [abs_mul, abs_of_pos hB0]
          gcongr
      _ ≤ 20 * t := by linarith only [ht0]

/-- Averages of the fraction over a window of heights. -/
theorem window_nonneg (E : Set ℂ) {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ s in a..b, gh E s :=
  intervalIntegral.integral_nonneg hab fun _ _ => gh_nonneg _ _

theorem window_le {E : Set ℂ} (hE : MeasurableSet E) {a b : ℝ} (hab : a ≤ b) : ∫ s in a..b, gh E s ≤ b - a := by
  have h1 : ∫ s in a..b, gh E s ≤ ∫ _ in a..b, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hab ((continuous_gh hE).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun _ _ => gh_le_one _ _
  simpa using h1

/-- One window, seen through `s ↦ H(v T(s + k) + l)`. -/
theorem window_map (l : ℝ) {k : ℝ} (hk1 : -1 < k) : ∀ᶠ x : ℝ in atTop,
    ∀ E : Set ℂ, MeasurableSet E → ∀ c β : ℝ, 0 < c → 0 ≤ β →
      (∀ a c', |a - (x + k)| ≤ 1 / x ^ 2 → |c' - c| ≤ 1 / x ^ 2 * c → 0 < c' →
        ∫ s in a..a + c', gh E s ≤ β * c') →
      ∀ v, 1 / x ^ 2 ≤ v → v ≤ 3 →
        ∫ s in x..x + c, frac E (tower (s + k) * v + l) ≤ (β + 1 / x ^ 2) * c := by
  filter_upwards [shift_map l hk1, eventually_ge_atTop 4] with x hx hx4 E hE c β hc hβ hwin v hv1 hv2
  have hx0 : 0 < x := zero_lt_four.trans_le hx4
  set ε := 1 / (100 * x ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := by
    rw [hε]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hx4])
  have hεx : 1 / x ^ 2 = 100 * ε := by rw [hε]; field_simp
  rw [hεx] at hwin ⊢
  set y : ℝ → ℝ := fun s => height (tower (s + k) * v + l) with hy
  set y' : ℝ → ℝ := fun s => hder (tower (s + k) * v + l) * ((hder (tower (s + k)))⁻¹ * v) with hy'
  have hyd : ∀ s, x ≤ s → HasDerivAt y (y' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => tower (s + k)) (hder (tower (s + k)))⁻¹ s :=
      (hasDerivAt_tower (by linarith only [hk1, hx4, hε0, hε1, hs])).comp_add_const s k
    exact (hasDerivAt_height _).comp s ((h1.mul_const v).add_const l)
  have hyc : Continuous y' := by
    have h1 := continuous_tower
    have h2 := continuous_hder
    have h3 : Continuous fun s : ℝ => (hder (tower (s + k)))⁻¹ :=
      (h2.comp (h1.comp (continuous_id.add continuous_const))).inv₀ fun s => (hder_pos _).ne'
    exact (h2.comp (((h1.comp (continuous_id.add continuous_const)).mul continuous_const).add
      continuous_const)).mul (h3.mul continuous_const)
  have hcle : x ≤ x + c := le_add_of_nonneg_right hc.le
  have huI : uIcc x (x + c) = Icc x (x + c) := uIcc_of_le hcle
  have hy1 : ∀ s ∈ Icc x (x + c), 1 - ε ≤ y' s ∧ y' s ≤ 1 + ε := by
    intro s hs
    have := abs_le.1 (hx s hs.1 v hv1 hv2).2.2
    constructor <;> [linarith only [this.1]; linarith only [this.2]]
  -- the image window
  have hlen : ∫ s in x..x + c, y' s = y (x + c) - y x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hyd s (by rw [huI] at hs; exact hs.1))
      (hyc.intervalIntegrable _ _)
  have hlen1 : (1 - ε) * c ≤ y (x + c) - y x := by
    rw [← hlen]
    have : ∫ _ in x..x + c, (1 - ε) ≤ ∫ s in x..x + c, y' s :=
      intervalIntegral.integral_mono_on hcle (continuous_const.intervalIntegrable _ _)
        (hyc.intervalIntegrable _ _) fun s hs => (hy1 s hs).1
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
    linarith only [this]
  have hlen2 : y (x + c) - y x ≤ (1 + ε) * c := by
    rw [← hlen]
    have : ∫ s in x..x + c, y' s ≤ ∫ _ in x..x + c, (1 + ε) :=
      intervalIntegral.integral_mono_on hcle (hyc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s hs => (hy1 s hs).2
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
    linarith only [this]
  set c' := y (x + c) - y x with hc'
  have hεc : 0 < ε * c := mul_pos hε0 hc
  have hεc1 : ε * c ≤ 1 / 100 * c := mul_le_mul_of_nonneg_right hε1 hc.le
  have hc'0 : 0 < c' := by linarith only [hlen1, hεc1, hc]
  have hw1 : ∫ s in y x..y x + c', gh E s ≤ β * c' := by
    refine hwin (y x) c' ?_ ?_ hc'0
    · exact (hx x le_rfl v hv1 hv2).2.1.trans (by linarith only [hε0])
    · rw [abs_le]; constructor <;> linarith only [hlen1, hlen2, hεc]
  have hw2 : ∫ s in y x..y x + c', gh E s ≤ c' := by
    have := window_le hE (show y x ≤ y x + c' by linarith only [hlen1, hεc, hεc1])
    linarith only [this]
  -- change of variables
  have hcv : ∫ s in x..x + c, gh E (y s) * y' s = ∫ s in y x..y x + c', gh E s := by
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := x) (b := x + c) (f := y) (f' := y') (g := gh E)
      (fun s hs => hyd s (by rw [huI] at hs; exact hs.1)) hyc.continuousOn (continuous_gh hE)
    rw [hc', add_sub_cancel]
    exact h1
  have hge : ∀ s ∈ Icc x (x + c), gh E (y s) = frac E (tower (s + k) * v + l) := by
    intro s hs
    have := (hx s hs.1 v hv1 hv2).1
    simp only [gh, hy]
    rw [tower_height (by linarith only [hε0, hε1, this])]
  set I := ∫ s in x..x + c, frac E (tower (s + k) * v + l) with hI
  have hfc : Continuous fun s : ℝ => frac E (tower (s + k) * v + l) := by
    have h1 := continuous_tower
    have h2 := continuous_frac hE
    fun_prop
  have hyct : ContinuousOn (fun s => gh E (y s) * y' s) (Icc x (x + c)) := by
    refine ContinuousOn.mul (ContinuousOn.congr hfc.continuousOn hge) hyc.continuousOn
  have hle : (1 - ε) * I ≤ ∫ s in x..x + c, gh E (y s) * y' s := by
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hcle ((hfc.const_mul _).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (by rw [huI]; exact hyct)) fun s hs => ?_
    rw [hge s hs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hy1 s hs).1 (frac_nonneg _ _)
  rw [hcv] at hle
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hcle fun _ _ => frac_nonneg _ _
  rcases le_total β 1 with h1 | h1
  · have h2 : β * c' ≤ β * ((1 + ε) * c) := mul_le_mul_of_nonneg_left hlen2 hβ
    have h3 : β * (ε * c) ≤ 1 * (ε * c) := mul_le_mul_of_nonneg_right h1 hεc.le
    have h4 : ε * I ≤ 1 / 100 * I := mul_le_mul_of_nonneg_right hε1 hI0
    have h5 : I ≤ 2 * c := by
      have : β * c ≤ 1 * c := mul_le_mul_of_nonneg_right h1 hc.le
      linarith only [h2, h3, h4, hle, hw1, this, hεc1, hc]
    have h6 : ε * I ≤ ε * (2 * c) := mul_le_mul_of_nonneg_left h5 hε0.le
    linarith only [h2, h3, h6, hle, hw1, hεc]
  · have h4 : ε * I ≤ 1 / 100 * I := mul_le_mul_of_nonneg_right hε1 hI0
    have h5 : I ≤ 2 * c := by linarith only [h4, hle, hw2, hlen2, hεc1, hc]
    have h6 : ε * I ≤ ε * (2 * c) := mul_le_mul_of_nonneg_left h5 hε0.le
    have h7 : 1 * c ≤ β * c := mul_le_mul_of_nonneg_right h1 hc.le
    linarith only [h6, h7, hle, hw2, hlen2, hεc]

/-- The same, averaged over a parameter `v` that is rarely small. -/
theorem window_mean (l : ℝ) {k : ℝ} (hk1 : -1 < k) : ∀ᶠ x : ℝ in atTop,
    ∀ E : Set ℂ, MeasurableSet E → ∀ c β : ℝ, 0 < c → 0 ≤ β →
      (∀ a c', |a - (x + k)| ≤ 1 / x ^ 2 → |c' - c| ≤ 1 / x ^ 2 * c → 0 < c' →
        ∫ s in a..a + c', gh E s ≤ β * c') →
      ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (v : α → ℝ), Measurable v → (∀ ω, v ω ≤ 3) →
        ∫⁻ s in Icc x (x + c), ∫⁻ ω, ENNReal.ofReal (frac E (tower (s + k) * v ω + l)) ∂μ
          ≤ ENNReal.ofReal ((β + 1 / x ^ 2) * c) * μ univ + ENNReal.ofReal c * μ {ω | v ω < 1 / x ^ 2} := by
  filter_upwards [window_map l hk1, eventually_ge_atTop 4]
    with x hx hx4 E hE c β hc hβ hwin α _ μ _ v hv hv3
  have hfr := continuous_frac hE
  have hT := continuous_tower
  have hm : Measurable (Function.uncurry fun (s : ℝ) (ω : α) =>
      ENNReal.ofReal (frac E (tower (s + k) * v ω + l))) := by
    refine ENNReal.measurable_ofReal.comp (hfr.measurable.comp ?_)
    exact (((hT.measurable.comp (measurable_fst.add_const k)).mul (hv.comp measurable_snd)).add_const l)
  rw [lintegral_lintegral_swap (f := fun (s : ℝ) (ω : α) => ENNReal.ofReal (frac E (tower (s + k) * v ω + l)))
    hm.aemeasurable]
  have hms : MeasurableSet {ω | v ω < 1 / x ^ 2} := measurableSet_lt hv measurable_const
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal ((β + 1 / x ^ 2) * c)
        + {ω | v ω < 1 / x ^ 2}.indicator (fun _ => ENNReal.ofReal c) ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        have hcω : Continuous fun s : ℝ => frac E (tower (s + k) * v ω + l) := by fun_prop
        rw [lintegral_Icc_ofReal hcω (fun _ => frac_nonneg _ _) (le_add_of_nonneg_right hc.le)]
        rcases lt_or_ge (v ω) (1 / x ^ 2) with h | h
        · rw [indicator_of_mem (show ω ∈ {ω | v ω < 1 / x ^ 2} from h)]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) (self_le_add_left _ _)
          have h1 : ∫ s in x..x + c, frac E (tower (s + k) * v ω + l) ≤ ∫ _ in x..x + c, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (le_add_of_nonneg_right hc.le) (hcω.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun _ _ => frac_le_one _ _
          simpa using h1
        · rw [indicator_of_notMem (by simpa using h), add_zero]
          exact ENNReal.ofReal_le_ofReal (hx E hE c β hc hβ hwin (v ω) h (hv3 ω))
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hms]

theorem rbox_strip {ζ : ℂ} (hζ : ζ ∈ rbox) : 0 < ζ.im ∧ ζ.im ≤ 0 + 2 * Real.pi := by
  have h1 := hζ.1.2.2
  simpa using h1

theorem rbox_norm {ζ : ℂ} (hζ : ζ ∈ rbox) : 1 ≤ ‖Complex.exp ζ‖ ∧ ‖Complex.exp ζ‖ ≤ Real.exp 1 := by
  have h1 := hζ.1.1
  have h2 := hζ.1.2.1
  simp only [Complex.zero_re, zero_add] at h1 h2
  rw [Complex.norm_exp]
  exact ⟨Real.one_le_exp h1, Real.exp_le_exp.2 h2⟩

theorem volume_rbox_le : volume rbox ≤ ENNReal.ofReal Real.pi := by
  rw [← lintegral_exp_image 0 measurableSet_rbox (y := 0) fun ζ hζ => rbox_strip hζ]
  refine (lintegral_mono_set (t := {w : ℂ | (1 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * 1) ∧ 0 < w.re}) ?_).trans ?_
  · rintro w ⟨ζ, hζ, rfl⟩
    have h1 := rbox_norm hζ
    have h2 : 0 < (Complex.exp ζ).re := hζ.2
    simpa using ⟨h1, h2⟩
  · rw [← lintegral_halves_eq]
    exact lintegral_left_half_le one_pos

theorem volume_rbox_small {d : ℝ} (hd : 0 ≤ d) :
    volume (rbox ∩ {ζ | (Complex.exp ζ).re < d}) ≤ ENNReal.ofReal (32 * d) := by
  have hm : MeasurableSet (rbox ∩ {ζ | (Complex.exp ζ).re < d}) :=
    measurableSet_rbox.inter (measurableSet_lt (by fun_prop) measurable_const)
  rw [← lintegral_exp_image 0 hm (y := 0) fun ζ hζ => rbox_strip hζ.1]
  refine (lintegral_mono_set ?_).trans ((lintegral_strip_le one_pos (D := 0) (by norm_num)
    (measurableSet_Icc (a := (0 : ℝ)) (b := d)) hd (by rw [Real.volume_Icc, sub_zero])).trans
      (by rw [div_one]))
  rintro w ⟨ζ, hζ, rfl⟩
  have h1 := rbox_norm hζ.1
  have h2 : 0 < (Complex.exp ζ).re := hζ.1.2
  have h3 : (Complex.exp ζ).re < d := hζ.2
  simpa using ⟨h1, h2.le, h3.le⟩

set_option maxHeartbeats 1000000 in
/-- **The averaged step.** -/
theorem window_step {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hL : LogRegular lam del) : ∃ e : ℕ → ℝ, (∀ k, 0 ≤ e k) ∧ Summable e ∧
      ∀ᶠ x : ℝ in atTop, ∀ E : Set ℂ, MeasurableSet E → (∀ z, expMap lam z ∈ E ↔ z ∈ E) →
        ∀ c βR βL : ℝ, 0 < c → c ≤ 1 → 0 ≤ βR → 0 ≤ βL →
          (∀ a c', |a - (x + 1)| ≤ e ⌊x⌋₊ → |c' - c| ≤ e ⌊x⌋₊ * c → 0 < c' →
            ∫ s in a..a + c', gh E s ≤ βR * c') →
          (∀ a c', |a - (x - del)| ≤ e ⌊x⌋₊ → |c' - c| ≤ e ⌊x⌋₊ * c → 0 < c' →
            ∫ s in a..a + c', gh E s ≤ βL * c') →
          ∫ s in x..x + c, gh E s ≤ ((βR + βL) / 2 + e ⌊x⌋₊) * c := by
  obtain ⟨err, herr0, herrs, hone⟩ := one_step h h1 h2 hL
  set l := Real.log ‖lam‖ with hl
  obtain ⟨U, hU⟩ := eventually_atTop.1 hone
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine ⟨fun k => 40 * (1 / (k : ℝ) ^ 2) + (err k + err (k + 1)), fun k => ?_, ?_, ?_⟩
  · have := herr0 k
    have := herr0 (k + 1)
    positivity
  · exact ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 40).add
      (herrs.add ((summable_nat_add_iff 1).2 herrs))
  filter_upwards [window_mean l (k := 1) (by norm_num), window_mean l (k := -del) (by linarith only [h2]),
    eventually_ge_atTop 4, eventually_ge_atTop (height (max U 0))]
    with x hxR hxL hx4 hxU E hE hinv c βR βL hc hc1 hβR hβL hwR hwL
  have hx0 : 0 < x := zero_lt_four.trans_le hx4
  set k := ⌊x⌋₊ with hk
  set z := 1 / x ^ 2 with hz
  have hz0 : 0 < z := div_pos one_pos (pow_pos hx0 _)
  have hz1 : z ≤ 1 := by
    rw [hz]; exact (one_div_le_one_div_of_le one_pos (by nlinarith only [hx4])).trans (by norm_num)
  have hzk : z ≤ 1 / (k : ℝ) ^ 2 := by
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using (by linarith only [hx4] : (1 : ℝ) ≤ x))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ x := Nat.floor_le hx0.le
    rw [hz]; gcongr
  set η := err k + err (k + 1) with hη
  have hη0 : 0 ≤ η := add_nonneg (herr0 _) (herr0 _)
  have htol : z ≤ 40 * (1 / (k : ℝ) ^ 2) + η := by linarith only [hzk, hη0, hz0]
  have hfr := continuous_frac hE
  have hT := continuous_tower
  -- the two parameter spaces
  set vR : ℂ → ℝ := fun ζ => min 3 (Complex.exp ζ).re with hvR
  set vL : ℝ → ℝ := fun v => min 3 v with hvL
  have hvRm : Measurable vR := measurable_const.min (by fun_prop)
  have hvLm : Measurable vL := measurable_const.min measurable_id
  have hR := hxR E hE c βR hc hβR (fun a c' ha hc' h0 => hwR a c' (ha.trans htol)
    (hc'.trans (mul_le_mul_of_nonneg_right htol hc.le)) h0) (volume.restrict rbox) vR hvRm (fun _ => min_le_left _ _)
  have hLm := hxL E hE c βL hc hβL (fun a c' ha hc' h0 => hwL a c' (by rw [sub_eq_add_neg x del]; exact ha.trans htol)
    (hc'.trans (mul_le_mul_of_nonneg_right htol hc.le)) h0) (volume.restrict (Icc (0 : ℝ) 1)) vL hvLm
    (fun _ => min_le_left _ _)
  have hR1 : (volume.restrict rbox) univ ≤ ENNReal.ofReal Real.pi := by
    rw [Measure.restrict_apply_univ]; exact volume_rbox_le
  have hR2 : (volume.restrict rbox) {ζ | vR ζ < z} ≤ ENNReal.ofReal (32 * z) := by
    rw [Measure.restrict_apply (measurableSet_lt hvRm measurable_const)]
    refine (measure_mono ?_).trans (volume_rbox_small hz0.le)
    rintro ζ ⟨hζ1, hζ2⟩
    refine ⟨hζ2, ?_⟩
    rcases min_lt_iff.1 (show min 3 (Complex.exp ζ).re < z from hζ1) with h3 | h3
    · linarith only [hz1, h3]
    · exact h3
  have hL1 : (volume.restrict (Icc (0 : ℝ) 1)) univ ≤ ENNReal.ofReal 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have hL2 : (volume.restrict (Icc (0 : ℝ) 1)) {v | vL v < z} ≤ ENNReal.ofReal z := by
    rw [Measure.restrict_apply (measurableSet_lt hvLm measurable_const)]
    refine (measure_mono (t := Icc 0 z) ?_).trans (by rw [Real.volume_Icc, sub_zero])
    rintro v ⟨hv1, hv2⟩
    refine ⟨hv2.1, ?_⟩
    rcases min_lt_iff.1 (show min 3 v < z from hv1) with h3 | h3
    · linarith only [hz1, h3]
    · exact h3.le
  set R : ℝ → ℝ≥0∞ := fun s => ∫⁻ ζ in rbox, ENNReal.ofReal (frac E (tower (s + 1) * vR ζ + l)) with hRdef
  set Lf : ℝ → ℝ≥0∞ := fun s => ∫⁻ v in Icc (0 : ℝ) 1, ENNReal.ofReal (frac E (tower (s + -del) * vL v + l)) with hLdef
  have hRm : Measurable R := by
    have hm : Measurable (fun p : ℝ × ℂ => ENNReal.ofReal (frac E (tower (p.1 + 1) * vR p.2 + l))) := by
      refine ENNReal.measurable_ofReal.comp (hfr.measurable.comp ?_)
      exact ((hT.measurable.comp (measurable_fst.add_const 1)).mul (hvRm.comp measurable_snd)).add_const l
    exact hm.lintegral_prod_right'
  have hpt : ∀ s ∈ Icc x (x + c), ENNReal.ofReal (2 * Real.pi * gh E s)
      ≤ R s + (ENNReal.ofReal Real.pi * Lf s + ENNReal.ofReal (Real.pi * η)) := by
    intro s hs
    have hs0 : 0 ≤ s := hx0.le.trans hs.1
    have hsU : U ≤ tower s := by
      have h3 := tower_mono (height_nonneg (le_max_right U 0)) (hxU.trans hs.1)
      rw [tower_height (le_max_right U 0)] at h3
      exact (le_max_left _ _).trans h3
    have h3 := hU (tower s) hsU E hE hinv
    have h4 : lift (-del) (tower s) = tower (s + -del) := by unfold lift; rw [height_tower s hs0]
    rw [height_tower s hs0, h4, ← tower_add_one hs0] at h3
    have h5 : ∫⁻ ζ in rbox, ENNReal.ofReal (frac E (tower (s + 1) * (Complex.exp ζ).re + l)) = R s := by
      refine setLIntegral_congr_fun measurableSet_rbox fun ζ hζ => ?_
      have h6 : (Complex.exp ζ).re ≤ 3 :=
        (Complex.re_le_norm _).trans ((rbox_norm hζ).2.trans Real.exp_one_lt_three.le)
      simp only [hvR, min_eq_right h6]
    have h6 : ENNReal.ofReal (favg E l (tower (s + -del))) = Lf s := by
      unfold favg
      have hcY : Continuous fun v : ℝ => frac E (v * tower (s + -del) + l) := by fun_prop
      rw [← lintegral_Icc_ofReal hcY (fun _ => frac_nonneg _ _) zero_le_one]
      refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      have h7 : v ≤ 3 := by linarith only [hv.2]
      simp only [hvL, min_eq_right h7, mul_comm]
    have h7 : err ⌊s⌋₊ ≤ η := by
      have h8 : k ≤ ⌊s⌋₊ := Nat.floor_mono hs.1
      have h9 : ⌊s⌋₊ ≤ k + 1 := by
        rw [hk, ← Nat.floor_add_one hx0.le]
        exact Nat.floor_mono (by linarith only [hs.2, hc1])
      have h10 := herr0 k
      have h11 := herr0 (k + 1)
      rcases (by omega : ⌊s⌋₊ = k ∨ ⌊s⌋₊ = k + 1) with h12 | h12 <;> rw [h12, hη] <;> linarith
    rw [h5] at h3
    refine h3.trans (add_le_add le_rfl ?_)
    rw [← h6, ← ENNReal.ofReal_mul hpi.le, ← ENNReal.ofReal_add
      (mul_nonneg hpi.le (favg_nonneg _ _)) (mul_nonneg hpi.le hη0)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [mul_le_mul_of_nonneg_left h7 hpi.le]
  have hcg := continuous_gh hE
  set F := ∫ s in x..x + c, gh E s with hF
  have hF0 : 0 ≤ F := window_nonneg E (le_add_of_nonneg_right hc.le)
  have hmain : ENNReal.ofReal (2 * Real.pi * F) ≤ ENNReal.ofReal
      ((βR + z) * c * Real.pi + c * (32 * z) + (Real.pi * ((βL + z) * c * 1 + c * z) + Real.pi * η * c)) := by
    calc ENNReal.ofReal (2 * Real.pi * F) = ∫⁻ s in Icc x (x + c), ENNReal.ofReal (2 * Real.pi * gh E s) := by
          rw [lintegral_Icc_ofReal (by fun_prop) (fun s => mul_nonneg (by positivity) (gh_nonneg _ _))
            (le_add_of_nonneg_right hc.le), intervalIntegral.integral_const_mul]
      _ ≤ ∫⁻ s in Icc x (x + c), (R s + (ENNReal.ofReal Real.pi * Lf s + ENNReal.ofReal (Real.pi * η))) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = (∫⁻ s in Icc x (x + c), R s) + (ENNReal.ofReal Real.pi * (∫⁻ s in Icc x (x + c), Lf s)
            + ENNReal.ofReal (Real.pi * η) * ENNReal.ofReal c) := by
          rw [lintegral_add_left hRm, lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc,
            add_sub_cancel_left]
      _ ≤ (ENNReal.ofReal ((βR + z) * c) * ENNReal.ofReal Real.pi + ENNReal.ofReal c * ENNReal.ofReal (32 * z))
          + (ENNReal.ofReal Real.pi * (ENNReal.ofReal ((βL + z) * c) * ENNReal.ofReal 1
              + ENNReal.ofReal c * ENNReal.ofReal z) + ENNReal.ofReal (Real.pi * η) * ENNReal.ofReal c) := by
          gcongr
          · exact hR.trans (add_le_add (mul_le_mul' le_rfl hR1) (mul_le_mul' le_rfl hR2))
          · exact hLm.trans (add_le_add (mul_le_mul' le_rfl hL1) (mul_le_mul' le_rfl hL2))
      _ = _ := by
          rw [← ENNReal.ofReal_mul ((mul_pos (add_pos_of_nonneg_of_pos hβR hz0) hc).le), ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul ((mul_pos (add_pos_of_nonneg_of_pos hβL hz0) hc).le),
            ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (mul_nonneg hpi.le hη0),
            ← ENNReal.ofReal_add ((mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβR hz0) hc) hpi).le) ((mul_pos hc (mul_pos Nat.ofNat_pos hz0)).le), ← ENNReal.ofReal_add ((mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβL hz0) hc) one_pos).le) ((mul_pos hc hz0).le),
            ← ENNReal.ofReal_mul hpi.le, ← ENNReal.ofReal_add ((mul_pos hpi (add_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβL hz0) hc) one_pos) (mul_pos hc hz0))).le) (mul_nonneg (mul_nonneg hpi.le hη0) hc.le),
            ← ENNReal.ofReal_add ((add_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβR hz0) hc) hpi) (mul_pos hc (mul_pos Nat.ofNat_pos hz0))).le) ((add_pos_of_pos_of_nonneg (mul_pos hpi (add_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβL hz0) hc) one_pos) (mul_pos hc hz0))) (mul_nonneg (mul_nonneg hpi.le hη0) hc.le)).le)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff ((add_pos (add_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβR hz0) hc) hpi) (mul_pos hc (mul_pos Nat.ofNat_pos hz0))) (add_pos_of_pos_of_nonneg (mul_pos hpi (add_pos (mul_pos (mul_pos (add_pos_of_nonneg_of_pos hβL hz0) hc) one_pos) (mul_pos hc hz0))) (mul_nonneg (mul_nonneg hpi.le hη0) hc.le))).le)).1 hmain
  have hzc : 0 ≤ z * c := (mul_pos hz0 hc).le
  have hηc : 0 ≤ η * c := mul_nonneg hη0 hc.le
  have h3 : 3 * (z * c) ≤ Real.pi * (z * c) := mul_le_mul_of_nonneg_right hpi3.le hzc
  have h4 : Real.pi * F ≤ Real.pi * (((βR + βL) / 2 + (40 * z + η)) * c) := by
    have h5 : 0 ≤ Real.pi * (η * c) := mul_nonneg hpi.le hηc
    linarith only [hreal, h3, h5, hzc]
  have h5 := le_of_mul_le_mul_left h4 hpi
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
  linarith only [hzk]

end ExpEscape
