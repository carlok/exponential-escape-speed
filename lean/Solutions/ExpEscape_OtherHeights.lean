import Solutions.ExpEscape_Critical
import Solutions.ExpEscape_Recurrent

/-! Theorem A for the other heights of the paper, and Corollary 1.1: critical speeds with a periodic correction `p`. The height is changed by
`Θ(x) = p* ∫₀ˣ dt / p(t)`, where `p*` is the harmonic mean of `p`. The paper first replaces `p` by a
smooth function. This is not needed here, because `Θ` only has to be Lipschitz. -/

open MeasureTheory Filter Topology Set Function

namespace ExpEscape

variable {q : ℝ → ℝ}

/-- The change of height that belongs to `q = 1 / p`. -/
noncomputable def perScale (q : ℝ → ℝ) (x : ℝ) : ℝ := (∫ t in (0 : ℝ)..1, q t)⁻¹ * ∫ t in (0 : ℝ)..x, q t

theorem mean_pos (hq : Continuous q) (hpos : ∀ x, 0 < q x) : 0 < ∫ t in (0 : ℝ)..1, q t :=
  intervalIntegral.intervalIntegral_pos_of_pos (hq.intervalIntegrable _ _) hpos one_pos

theorem perScale_sub (hq : Continuous q) (x y : ℝ) :
    perScale q y - perScale q x = (∫ t in (0 : ℝ)..1, q t)⁻¹ * ∫ t in x..y, q t := by
  unfold perScale
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable _ _)
    (hq.intervalIntegrable _ _)]

theorem exists_le_of_periodic (hq : Continuous q) (hper : Periodic q 1) : ∃ M, ∀ x, q x ≤ M := by
  obtain ⟨M, hM⟩ := (hper.isBounded_of_continuous one_ne_zero hq).bddAbove
  exact ⟨M, fun x => hM ⟨x, rfl⟩⟩

theorem rescaling_perScale (hq : Continuous q) (hper : Periodic q 1) (hpos : ∀ x, 0 < q x) :
    ∃ K, Rescaling (perScale q) K := by
  obtain ⟨M, hM⟩ := exists_le_of_periodic hq hper
  have hI := mean_pos hq hpos
  refine ⟨(∫ t in (0 : ℝ)..1, q t)⁻¹ * M, fun x y hxy => ?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · rw [← sub_pos, perScale_sub hq]
    exact mul_pos (inv_pos.2 hI)
      (intervalIntegral.intervalIntegral_pos_of_pos (hq.intervalIntegrable _ _) hpos hxy)
  · have h1 := perScale_sub hq x (x + 1)
    rw [hper.intervalIntegral_add_eq x 0, zero_add, inv_mul_cancel₀ hI.ne'] at h1
    linarith only [h1]
  · simp [perScale]
  · rw [perScale_sub hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hI).le
    calc ∫ t in x..y, q t ≤ ∫ _ in x..y, M :=
          intervalIntegral.integral_mono_on hxy (hq.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => hM t
      _ = M * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- A modulus of continuity on `[0, 1]` holds everywhere. -/
theorem modulus_of_unit (hper : Periodic q 1) {s w : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |q (x + s) - q x| ≤ w) {x : ℝ} (hx : 0 ≤ x) : |q (x + s) - q x| ≤ w := by
  have h1 := h (x - ⌊x⌋₊) ⟨sub_nonneg.2 (Nat.floor_le hx), by linarith only [Nat.lt_floor_add_one x]⟩
  have h2 : ∀ y, q (y - ⌊x⌋₊) = q y := fun y => by
    have := hper.sub_nat_mul_eq (x := y) ⌊x⌋₊
    rwa [mul_one] at this
  rwa [h2, show x - ⌊x⌋₊ + s = x + s - ⌊x⌋₊ by ring, h2] at h1

theorem modulus_continuous (hq : Continuous q) (hper : Periodic q 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, 0 ≤ x → ∀ s, 0 ≤ s → s ≤ δ → |q (x + s) - q x| ≤ ε := by
  have h1 : UniformContinuousOn q (Icc 0 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hq.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 ε hε
  refine ⟨min δ 1, by positivity, fun x hx s hs0 hs => modulus_of_unit hper (fun y hy => ?_) hx⟩
  have hs1 := hs.trans (min_le_right _ _)
  have := h2 (y + s) ⟨by linarith only [hy.1, hs0], by linarith only [hy.2, hs1]⟩ y
    ⟨hy.1, by linarith only [hy.2]⟩ (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs0]; exact hs.trans (min_le_left _ _))
  rwa [Real.dist_eq] at this

theorem modulus_smooth (hq : ContDiff ℝ 1 q) (hper : Periodic q 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → ∀ s, 0 ≤ s → s ≤ 1 → |q (x + s) - q x| ≤ C * s := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hq.continuous_deriv le_rfl).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩),
    fun x hx s hs0 hs => modulus_of_unit hper (fun y hy => ?_) hx⟩
  have := (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hq.differentiable one_ne_zero) t) hC (x := y) (y := y + s)
    ⟨hy.1, by linarith only [hy.2]⟩ ⟨by linarith only [hy.1, hs0], by linarith only [hy.2, hs]⟩
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hs0] at this

/-- The integral of `q` over a short interval that starts at `x`. -/
theorem integral_short (hq : Continuous q) {x s w : ℝ} (hs : 0 ≤ s)
    (h : ∀ t, 0 ≤ t → t ≤ s → |q (x + t) - q x| ≤ w) :
    |(∫ t in x..x + s, q t) - s * q x| ≤ s * w := by
  have h1 : (∫ t in x..x + s, q t) - s * q x = ∫ t in x..x + s, (q t - q x) := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := w) fun t ht => ?_).trans
    (le_of_eq ?_)
  · rw [uIoc_of_le (by linarith only [hs])] at ht
    have := h (t - x) (by linarith only [ht.1]) (by linarith only [ht.2])
    rwa [add_sub_cancel] at this
  · rw [add_sub_cancel_left, abs_of_nonneg hs, mul_comm]

/-- The step `-1 + p(x) / x` in the new height. -/
theorem perScale_step (hq : Continuous q) (hper : Periodic q 1) (hpos : ∀ x, 0 < q x) (x s : ℝ) :
    perScale q (x - 1 + s) = perScale q x - 1
      + (∫ t in (0 : ℝ)..1, q t)⁻¹ * ∫ t in x..x + s, q t := by
  obtain ⟨K, hK⟩ := rescaling_perScale hq hper hpos
  have h1 := hK.add_one (x - 1 + s)
  rw [show x - 1 + s + 1 = x + s by ring] at h1
  have h2 := perScale_sub hq x (x + s)
  linarith only [h1, h2]

/-- The step in the new height, to first order. -/
theorem step_first_order (hq : Continuous q) (hper : Periodic q 1) (hpos : ∀ x, 0 < q x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop,
      |perScale q (x - 1 + 1 / q x / x) - (perScale q x - 1 + (∫ t in (0 : ℝ)..1, q t)⁻¹ / x)|
        ≤ ε / x := by
  set I := ∫ t in (0 : ℝ)..1, q t with hI
  have hI0 : 0 < I := mean_pos hq hpos
  have hpc : Continuous fun x => 1 / q x := continuous_const.div hq fun x => (hpos x).ne'
  obtain ⟨M, hM⟩ := exists_le_of_periodic hpc fun x => by simp only [hper x]
  have hM0 : 0 < M := (one_div_pos.2 (hpos 0)).trans_le (hM 0)
  obtain ⟨δ, hδ, hmod⟩ := modulus_continuous hq hper (show 0 < ε * I / M by positivity)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (M / δ)] with x hx1 hx2
  have hx0 : 0 < x := one_pos.trans_le hx1
  set s := 1 / q x / x with hs
  have hs0 : 0 ≤ s := div_nonneg (one_div_pos.2 (hpos x)).le hx0.le
  have hsM : s ≤ M / x := div_le_div_of_nonneg_right (hM x) hx0.le
  have hsδ : s ≤ δ := hsM.trans (by rw [div_le_iff₀ hx0]; rwa [div_le_iff₀' hδ] at hx2)
  have h1 := integral_short hq hs0 fun t ht0 ht => hmod x hx0.le t ht0 (ht.trans hsδ)
  have h2 : s * q x = 1 / x := by rw [hs]; have := (hpos x).ne'; field_simp
  rw [h2] at h1
  rw [perScale_step hq hper hpos, ← hI]
  have h3 : perScale q x - 1 + I⁻¹ * (∫ t in x..x + s, q t) - (perScale q x - 1 + I⁻¹ / x)
      = I⁻¹ * ((∫ t in x..x + s, q t) - 1 / x) := by ring
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hI0)]
  calc I⁻¹ * |(∫ t in x..x + s, q t) - 1 / x| ≤ I⁻¹ * (M / x * (ε * I / M)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ε / x := by field_simp

/-- The step in the new height, to second order, if `q` is smooth and has mean one. -/
theorem step_second_order (hq : ContDiff ℝ 1 q) (hper : Periodic q 1) (hpos : ∀ x, 0 < q x)
    (hI : ∫ t in (0 : ℝ)..1, q t = 1) : ∃ C, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      perScale q (x - 1 + 1 / q x / x) ≤ perScale q x - 1 + 1 / x + C / x ^ 2 := by
  have hpc : Continuous fun x => 1 / q x := continuous_const.div hq.continuous fun x => (hpos x).ne'
  obtain ⟨M, hM⟩ := exists_le_of_periodic hpc fun x => by simp only [hper x]
  have hM0 : 0 < M := (one_div_pos.2 (hpos 0)).trans_le (hM 0)
  obtain ⟨C, hC, hmod⟩ := modulus_smooth hq hper
  refine ⟨C * M ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop M] with x hx1 hx2
  have hx0 : 0 < x := one_pos.trans_le hx1
  set s := 1 / q x / x with hs
  have hs0 : 0 ≤ s := div_nonneg (one_div_pos.2 (hpos x)).le hx0.le
  have hsM : s ≤ M / x := div_le_div_of_nonneg_right (hM x) hx0.le
  have hs1 : s ≤ 1 := hsM.trans (by rwa [div_le_one hx0])
  have h1 := integral_short hq.continuous hs0 fun t ht0 ht =>
    (hmod x hx0.le t ht0 (ht.trans hs1)).trans (mul_le_mul_of_nonneg_left ht hC)
  have h2 : s * q x = 1 / x := by rw [hs]; have := (hpos x).ne'; field_simp
  rw [h2] at h1
  rw [perScale_step hq.continuous hper hpos, hI, inv_one, one_mul]
  have h3 : s * (C * s) ≤ C * M ^ 2 / x ^ 2 := by
    calc s * (C * s) = C * s ^ 2 := by ring
      _ ≤ C * (M / x) ^ 2 := by gcongr
      _ = C * M ^ 2 / x ^ 2 := by ring
  linarith only [(abs_le.1 h1).2, h3]

/-- Below the critical speed: comparison with the critical curve of the new height. -/
theorem compare_below {Θ : ℝ → ℝ} {K c : ℝ} (hΘ : Rescaling Θ K) (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, c / x ≤ 1 / Θ x + 0 / (Θ x * Real.log (Θ x)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (1 / (1 - c)),
    eventually_ge_atTop 0] with x hx hx1 hx0
  have h1 := hΘ.near hx0
  rw [zero_div, add_zero, div_le_div_iff₀ (by linarith only [hx]) (by linarith only [hx, h1.1])]
  rw [div_le_iff₀ (sub_pos.2 hc)] at hx1
  rcases le_total c 0 with h | h
  · nlinarith only [mul_nonneg (neg_nonneg.2 h) (by linarith only [hx, h1.1] : 0 ≤ Θ x), hx]
  · nlinarith only [mul_le_mul_of_nonneg_left h1.2 h, hx1, hc]

/-- At the critical speed the second-order term leaves room. -/
theorem compare_at {Θ : ℝ → ℝ} {K C : ℝ} (hΘ : Rescaling Θ K) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, 1 / x + C / x ^ 2 ≤ 1 / Θ x + 1 / 2 / (Θ x * Real.log (Θ x)) := by
  have hlog : ∀ᶠ v : ℝ in atTop, 2 * (1 + 2 * C) * Real.log v ≤ v - 1 := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4 * (1 + 2 * C)) by positivity)
    filter_upwards [h1, eventually_ge_atTop 2] with v h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith only [h3])), id,
      Real.norm_of_nonneg (by linarith only [h3]), one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h2
    linarith only [h2, h3]
  filter_upwards [eventually_ge_atTop 4, hΘ.tendsto.eventually hlog] with x hx h2
  have hx0 : 0 < x := by linarith only [hx]
  have h1 := hΘ.near hx0.le
  set v := Θ x with hv
  have hv0 : 0 < v := by linarith only [hx, h1.1]
  have hl : 0 < Real.log v := Real.log_pos (by linarith only [hx, h1.1])
  have e1 : 1 / x - 1 / v ≤ 1 / (x * v) := by
    rw [div_sub_div _ _ hx0.ne' hv0.ne']
    gcongr
    linarith only [h1.2]
  have e2 : C / x ^ 2 ≤ 2 * C / (x * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x * v ≤ 2 * x ^ 2 := by nlinarith only [h1.2, hx]
    nlinarith only [mul_le_mul_of_nonneg_left this hC]
  have e3 : 1 / (x * v) + 2 * C / (x * v) ≤ 1 / 2 / (v * Real.log v) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + 2 * C) * Real.log v ≤ 1 / 2 * x := by linarith only [h2, h1.2]
    nlinarith only [mul_le_mul_of_nonneg_left this hv0.le]
  linarith only [e1, e2, e3]

/-- Above the critical speed. -/
theorem compare_above {Θ : ℝ → ℝ} {K c : ℝ} (hΘ : Rescaling Θ K) (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, 1 / Θ x + 2 / (Θ x * Real.log (Θ x)) ≤ c / x := by
  have hd : 0 < c - 1 := sub_pos.2 hc
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp hΘ.tendsto).eventually_ge_atTop (8 / (c - 1)),
    hΘ.tendsto.eventually_ge_atTop (4 * c / (c - 1))] with x hx h2 h3
  simp only [comp_apply] at h2
  have hx0 : 0 < x := by linarith only [hx]
  have h1 := hΘ.near hx0.le
  set v := Θ x with hv
  have hv0 : 0 < v := by linarith only [hx, h1.1]
  have hl : 0 < Real.log v := Real.log_pos (by linarith only [hx, h1.1])
  have e1 : 2 / (v * Real.log v) ≤ (c - 1) / 4 / v := by
    rw [div_le_iff₀ hd] at h2
    rw [div_le_div_iff₀ (by positivity) hv0]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hv0.le]
  have e2 : (1 + (c - 1) / 4) / v ≤ c / x := by
    rw [div_le_div_iff₀ hv0 hx0]
    rw [div_le_iff₀ hd] at h3
    have h4 : (1 + (c - 1) / 4) * x ≤ (1 + (c - 1) / 4) * (v + 1) := by
      gcongr
      linarith only [h1.1]
    nlinarith only [h4, h3, hc]
  rw [add_div] at e2
  linarith only [e1, e2]



/-- **Corollary 1.1, at or below the critical speed.** -/
theorem corollary_periodic_below (lam : ℂ) (p : ℝ → ℝ) (h : Escaping lam) (hp : Continuous p)
    (hper : ∀ x, p (x + 1) = p x) (hpos : ∀ x, 0 < p x)
    (hm : (∫ x in (0 : ℝ)..1, 1 / p x)⁻¹ < 1 ∨
      ((∫ x in (0 : ℝ)..1, 1 / p x)⁻¹ = 1 ∧ ContDiff ℝ 1 p))
    (hH : ∀ᶠ n : ℕ in atTop, height ‖orb lam n‖ ≤ height n - 1 + p (height n) / height n) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  set q : ℝ → ℝ := fun x => 1 / p x with hqdef
  have hq : Continuous q := continuous_const.div hp fun x => (hpos x).ne'
  have hqper : Periodic q 1 := fun x => by simp only [hqdef, hper x]
  have hqpos : ∀ x, 0 < q x := fun x => one_div_pos.2 (hpos x)
  have hpq : ∀ x, 1 / q x = p x := fun x => one_div_one_div _
  obtain ⟨K, hK⟩ := rescaling_perScale hq hqper hqpos
  have hn : Tendsto (fun n : ℕ => height n) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, hstep⟩ : ∃ b < 1, ∀ᶠ x : ℝ in atTop, perScale q (x - 1 + p x / x) ≤
      perScale q x - 1 + 1 / perScale q x + b / (perScale q x * Real.log (perScale q x)) := by
    rcases hm with hm | ⟨hm, hsm⟩
    · set P := (∫ x in (0 : ℝ)..1, q x)⁻¹ with hP
      refine ⟨0, one_pos, ?_⟩
      filter_upwards [step_first_order hq hqper hqpos (ε := (1 - P) / 2) (by linarith only [hm]),
        compare_below hK (c := (1 + P) / 2) (by linarith only [hm])] with x h1 h2
      rw [hpq, ← hP] at h1
      have h3 := (abs_le.1 h1).2
      have h4 : P / x + (1 - P) / 2 / x = (1 + P) / 2 / x := by ring
      linarith only [h2, h3, h4]
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have hqs : ContDiff ℝ 1 q := contDiff_const.div hsm fun x => (hpos x).ne'
      obtain ⟨C, hC, h1⟩ := step_second_order hqs hqper hqpos (inv_eq_one.1 hm)
      filter_upwards [h1, compare_at hK hC] with x h1 h2
      rw [hpq] at h1
      linarith only [h1, h2]
  refine theorem_A_i_height hK lam b h hb ?_
  filter_upwards [hH, hn.eventually hstep] with n h1 h2
  exact (hK.mono.monotone h1).trans h2

/-- **Corollary 1.1, above the critical speed.** -/
theorem corollary_periodic_above (lam : ℂ) (p : ℝ → ℝ) (h : Escaping lam) (hp : Continuous p)
    (hper : ∀ x, p (x + 1) = p x) (hpos : ∀ x, 0 < p x)
    (hm : 1 < (∫ x in (0 : ℝ)..1, 1 / p x)⁻¹)
    (hH : ∀ᶠ n : ℕ in atTop, height n - 1 + p (height n) / height n ≤ height ‖orb lam n‖) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  set q : ℝ → ℝ := fun x => 1 / p x with hqdef
  have hq : Continuous q := continuous_const.div hp fun x => (hpos x).ne'
  have hqper : Periodic q 1 := fun x => by simp only [hqdef, hper x]
  have hqpos : ∀ x, 0 < q x := fun x => one_div_pos.2 (hpos x)
  have hpq : ∀ x, 1 / q x = p x := fun x => one_div_one_div _
  obtain ⟨K, hK⟩ := rescaling_perScale hq hqper hqpos
  have hn : Tendsto (fun n : ℕ => height n) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  set P := (∫ x in (0 : ℝ)..1, q x)⁻¹ with hP
  have hstep : ∀ᶠ x : ℝ in atTop, perScale q x - 1 + 1 / perScale q x
      + 2 / (perScale q x * Real.log (perScale q x)) ≤ perScale q (x - 1 + p x / x) := by
    filter_upwards [step_first_order hq hqper hqpos (ε := (P - 1) / 2) (by linarith only [hm]),
      compare_above hK (c := (1 + P) / 2) (by linarith only [hm])] with x h1 h2
    rw [hpq, ← hP] at h1
    have h3 := (abs_le.1 h1).1
    have h4 : P / x - (P - 1) / 2 / x = (1 + P) / 2 / x := by ring
    linarith only [h2, h3, h4]
  refine theorem_A_ii_height hK lam 2 h one_lt_two ?_
  filter_upwards [hH, hn.eventually hstep] with n h1 h2
  exact h2.trans (hK.mono.monotone h1)

/-- **Theorem A(i)** for the heights `Θ ∘ H` of the paper. -/
theorem theorem_A_i_smooth (Θ : ℝ → ℝ) (hmono : StrictMono Θ)
    (hadd : ∀ x, Θ (x + 1) = Θ x + 1) (h0 : Θ 0 = 0) (hsm : ContDiff ℝ 1 Θ) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, Θ (height ‖orb lam n‖) ≤ Θ (height n) - 1 + 1 / Θ (height n)
      + b / (Θ (height n) * Real.log (Θ (height n)))) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  obtain ⟨K, hK⟩ := rescaling_of_contDiff hmono hadd h0 hsm
  exact theorem_A_i_height hK lam b h hb hH

/-- **Theorem A(ii)** for the heights `Θ ∘ H` of the paper. -/
theorem theorem_A_ii_smooth (Θ : ℝ → ℝ) (hmono : StrictMono Θ)
    (hadd : ∀ x, Θ (x + 1) = Θ x + 1) (h0 : Θ 0 = 0) (hsm : ContDiff ℝ 1 Θ) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : 1 < b)
    (hH : ∀ᶠ n : ℕ in atTop, Θ (height n) - 1 + 1 / Θ (height n)
      + b / (Θ (height n) * Real.log (Θ (height n))) ≤ Θ (height ‖orb lam n‖)) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  obtain ⟨K, hK⟩ := rescaling_of_contDiff hmono hadd h0 hsm
  exact theorem_A_ii_height hK lam b h hb hH

end ExpEscape
