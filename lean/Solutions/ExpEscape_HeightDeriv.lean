import Solutions.ExpEscape_HeightGrowth

/-! The height is continuously differentiable, with a positive and decreasing derivative that varies
slowly. The maps `u ↦ T(H(u) + k)`, which add a constant to the height. -/

open Filter Topology Set

namespace ExpEscape

/-- The derivative of the height. -/
noncomputable def hder (x : ℝ) : ℝ := deriv height x

theorem log_induction {P : ℝ → Prop} (h0 : ∀ x, x ≤ 1 → P x)
    (h1 : ∀ x, 1 < x → P (Real.log x) → P x) : ∀ x, P x := by
  have key : ∀ n : ℕ, ∀ x, Real.log^[n] x ≤ 1 → P x := by
    intro n
    induction n with
    | zero => intro x hx; exact h0 x hx
    | succ n ih =>
      intro x hx
      rcases le_or_gt x 1 with h | h
      · exact h0 x h
      · exact h1 x h (ih _ (by rwa [Function.iterate_succ_apply] at hx))
  intro x
  obtain ⟨n, hn⟩ := exists_iter_log_le_one x
  exact key n x hn

theorem height_log' {x : ℝ} (hx : 1 ≤ x) : height x = height (Real.log x) + 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_one, height_of_le_one le_rfl, height_of_le_one zero_le_one, zero_add]
  · exact height_log h

theorem hasDerivAt_height_of_le {x : ℝ} (hx : x ≤ 1) : HasDerivAt height 1 x := by
  rcases hx.lt_or_eq with h | h
  · refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact height_of_le_one (le_of_lt hy)
  · subst h
    have h1 : HasDerivWithinAt height 1 (Iic 1) 1 :=
      (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr (fun y hy => height_of_le_one hy)
        (height_of_le_one le_rfl)
    have h0 : HasDerivAt height 1 (Real.log 1) := by
      rw [Real.log_one]
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
      exact height_of_le_one (le_of_lt hy)
    have h2 : HasDerivAt (fun y => height (Real.log y) + 1) 1 1 := by
      have := (h0.comp (1 : ℝ) (Real.hasDerivAt_log one_ne_zero)).add_const 1
      simpa using this
    have h3 : HasDerivWithinAt height 1 (Ici 1) 1 :=
      h2.hasDerivWithinAt.congr (fun y hy => height_log' hy) (height_log' le_rfl)
    have h4 := h1.union h3
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h4

theorem differentiableAt_height : ∀ x, DifferentiableAt ℝ height x := by
  refine log_induction (fun x hx => (hasDerivAt_height_of_le hx).differentiableAt) fun x hx ih => ?_
  have h1 : DifferentiableAt ℝ (fun y => height (Real.log y) + 1) x :=
    (ih.comp x (Real.differentiableAt_log (by linarith only [hx]))).add_const 1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact height_log hy

theorem hasDerivAt_height (x : ℝ) : HasDerivAt height (hder x) x :=
  (differentiableAt_height x).hasDerivAt

theorem continuous_height : Continuous height :=
  continuous_iff_continuousAt.2 fun x => (differentiableAt_height x).continuousAt

theorem hder_of_le {x : ℝ} (hx : x ≤ 1) : hder x = 1 := (hasDerivAt_height_of_le hx).deriv

theorem hder_log {x : ℝ} (hx : 1 ≤ x) : hder x = hder (Real.log x) / x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_one, hder_of_le le_rfl, hder_of_le zero_le_one, div_one]
  · have h1 : HasDerivAt (fun y => height (Real.log y) + 1) (hder (Real.log x) * x⁻¹) x :=
      ((hasDerivAt_height _).comp x (Real.hasDerivAt_log (by linarith only [h]))).add_const 1
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact height_log hy

theorem hder_pos : ∀ x, 0 < hder x := by
  refine log_induction (fun x hx => by rw [hder_of_le hx]; exact one_pos) fun x hx ih => ?_
  rw [hder_log hx.le]
  exact div_pos ih (zero_lt_one.trans hx)

theorem hder_le_one : ∀ x, hder x ≤ 1 := by
  refine log_induction (fun x hx => (hder_of_le hx).le) fun x hx ih => ?_
  rw [hder_log hx.le, div_le_one (zero_lt_one.trans hx)]
  exact (ih.trans_lt hx).le

theorem hder_antitone : Antitone hder := by
  have key : ∀ x, ∀ y ≤ x, hder x ≤ hder y := by
    refine log_induction (fun x hx y hy => ?_) fun x hx ih y hy => ?_
    · rw [hder_of_le hx, hder_of_le (hy.trans hx)]
    · rcases le_total y 1 with h | h
      · rw [hder_of_le h]; exact hder_le_one x
      · rw [hder_log hx.le, hder_log h]
        have h1 := ih (Real.log y) (Real.log_le_log (zero_lt_one.trans_le h) hy)
        have h2 := hder_pos (Real.log y)
        gcongr
  exact fun y x hy => key x y hy

theorem continuous_hder : Continuous hder := by
  rw [continuous_iff_continuousAt]
  refine log_induction (fun x hx => ?_) fun x hx ih => ?_
  · rcases hx.lt_or_eq with h | h
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (hder_of_le (le_of_lt hy)).symm
    · subst h
      have h1 : ContinuousWithinAt hder (Iic 1) 1 :=
        (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => hder_of_le hy) (hder_of_le le_rfl)
      have h0 : ContinuousAt hder (Real.log 1) := by
        rw [Real.log_one]
        refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
        exact (hder_of_le (le_of_lt hy)).symm
      have h2 : ContinuousAt (fun y => hder (Real.log y) / y) 1 :=
        (ContinuousAt.comp (g := hder) h0 (Real.continuousAt_log one_ne_zero)).div continuousAt_id
          one_ne_zero
      have h3 : ContinuousWithinAt hder (Ici 1) 1 :=
        h2.continuousWithinAt.congr (fun y hy => hder_log hy) (hder_log le_rfl)
      have h4 := h1.union h3
      rwa [Iic_union_Ici, continuousWithinAt_univ] at h4
  · have h2 : ContinuousAt (fun y => hder (Real.log y) / y) x :=
      (ContinuousAt.comp (g := hder) ih (Real.continuousAt_log (by linarith only [hx]))).div continuousAt_id
        (by linarith only [hx])
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hder_log (le_of_lt hy)).symm

/-- The logarithm of the derivative is `1`-Lipschitz. -/
theorem hder_le_exp_mul : ∀ x, ∀ y, 0 ≤ y → y ≤ x → hder y ≤ Real.exp (x - y) * hder x := by
  have he := Real.exp_one_gt_d9
  -- up to `e`
  have base : ∀ x, x ≤ Real.exp 1 → ∀ y, 0 ≤ y → y ≤ x → hder y ≤ Real.exp (x - y) * hder x := by
    have hform : ∀ x, x ≤ Real.exp 1 → hder x = 1 / max 1 x := by
      intro x hx
      rcases le_total x 1 with h | h
      · rw [hder_of_le h, max_eq_left h, div_one]
      · rw [hder_log h, max_eq_right h, hder_of_le]
        rw [← Real.log_exp 1]
        exact Real.log_le_log (zero_lt_one.trans_le h) hx
    intro x hx y hy hyx
    rw [hform x hx, hform y (hyx.trans hx), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    have h1 := Real.add_one_le_exp (x - y)
    rcases le_total x 1 with h | h
    · rw [max_eq_left h, max_eq_left (hyx.trans h), mul_one]; linarith only [hyx, h1]
    · rw [max_eq_right h]
      calc x ≤ (x - y + 1) * max 1 y := by
            have h2 := le_max_left 1 y
            have h3 := le_max_right 1 y
            nlinarith only [h3, hyx, h2]
        _ ≤ _ := by gcongr
  refine log_induction (fun x hx => base x (by linarith only [he, hx])) fun x hx ih y hy hyx => ?_
  rcases le_or_gt x (Real.exp 1) with h | h
  · exact base x h y hy hyx
  -- beyond `e`
  have step : ∀ y, Real.exp 1 ≤ y → y ≤ x → hder y ≤ Real.exp (x - y) * hder x := by
    intro y hy1 hyx
    have hy0 : 0 < y := by linarith only [he, hy1]
    have hx0 : 0 < x := by linarith only [he, h]
    have h1 := ih (Real.log y) (Real.log_nonneg (by linarith only [he, hy1])) (Real.log_le_log hy0 hyx)
    rw [hder_log (by linarith only [he, hy1] : 1 ≤ y), hder_log hx.le]
    have h2 : Real.exp (Real.log x - Real.log y) = x / y := by
      rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0]
    rw [h2] at h1
    have h3 : (x / y) ^ 2 ≤ Real.exp (x - y) := by
      have h4 : x / y ≤ Real.exp ((x - y) / y) := by
        have := Real.add_one_le_exp ((x - y) / y)
        have h5 : (x - y) / y + 1 = x / y := by field_simp; ring
        linarith only [this, h5]
      calc (x / y) ^ 2 ≤ Real.exp ((x - y) / y) ^ 2 := by gcongr
        _ = Real.exp (2 * ((x - y) / y)) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            rw [← mul_div_assoc, div_le_iff₀ hy0]
            nlinarith only [hyx, he, hy1]
    have h6 := hder_pos (Real.log x)
    calc hder (Real.log y) / y ≤ x / y * hder (Real.log x) / y := by gcongr
      _ = (x / y) ^ 2 * (hder (Real.log x) / x) := by field_simp
      _ ≤ _ := by gcongr
  rcases le_total (Real.exp 1) y with h1 | h1
  · exact step y h1 hyx
  · have h2 := base (Real.exp 1) le_rfl y hy h1
    have h3 := step (Real.exp 1) le_rfl h.le
    calc hder y ≤ Real.exp (Real.exp 1 - y) * hder (Real.exp 1) := h2
      _ ≤ Real.exp (Real.exp 1 - y) * (Real.exp (x - Real.exp 1) * hder x) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf

theorem hder_ratio {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) : hder y ≤ (x / y) ^ 2 * hder x := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx0 : 0 < x := by linarith only [hy, hyx]
  have h1 := hder_le_exp_mul (Real.log x) (Real.log y) (Real.log_nonneg hy) (Real.log_le_log hy0 hyx)
  rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0] at h1
  rw [hder_log hy, hder_log (hy.trans hyx)]
  calc hder (Real.log y) / y ≤ x / y * hder (Real.log x) / y := by gcongr
    _ = _ := by field_simp

theorem one_div_sq_le_hder {x : ℝ} (hx : 1 ≤ x) : 1 / x ^ 2 ≤ hder x := by
  have h1 := hder_ratio le_rfl hx
  rw [hder_of_le le_rfl, div_one] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1]

theorem hder_le_one_div {x : ℝ} (hx : 1 ≤ x) : hder x ≤ 1 / x := by
  rw [hder_log hx]
  have := hder_le_one (Real.log x)
  gcongr

theorem height_sub_le_div {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) : height x - height y ≤ (x - y) / y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  rw [height_log' hy, height_log' (hy.trans hyx)]
  have h1 := height_sub_le (Real.log_nonneg hy) (Real.log_le_log hy0 hyx)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (hy0.trans_le hyx) hy0)
  rw [Real.log_div (by linarith only [hy, hyx]) hy0.ne'] at h2
  have h3 : (x - y) / y = x / y - 1 := by field_simp
  linarith only [h1, h2, h3]

theorem hder_mul_le_height_sub {x y : ℝ} (hyx : y ≤ x) : hder x * (x - y) ≤ height x - height y := by
  rcases hyx.eq_or_lt with h | h
  · simp [h]
  · obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope height hder h continuous_height.continuousOn
      fun z _ => hasDerivAt_height z
    have h1 := hder_antitone hc.2.le
    rw [hc2, le_div_iff₀ (by linarith only [h])] at h1
    exact h1

/-! ### The inverse of the height, and adding a constant to the height -/

theorem continuousAt_tower {h : ℝ} (hh : 0 < h) : ContinuousAt tower h := by
  have hT0 : 0 < tower h := hh.trans_le (le_tower h hh.le)
  rw [Metric.continuousAt_iff']
  intro ε hε
  set e := min ε (tower h) / 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e < ε := by have := min_le_left ε (tower h); rw [he]; linarith only [hε, this]
  have he2 : e < tower h := by have := min_le_right ε (tower h); rw [he]; linarith only [hT0, this]
  have h1 : height (tower h - e) < h := by
    have := height_strictMonoOn (mem_Ici.2 (by exact sub_nonneg.2 he2.le : 0 ≤ tower h - e)) (mem_Ici.2 hT0.le)
      (by linarith only [he0])
    rwa [height_tower h hh.le] at this
  have h2 : h < height (tower h + e) := by
    have := height_strictMonoOn (mem_Ici.2 hT0.le) (mem_Ici.2 (by linarith only [he0, he2] : 0 ≤ tower h + e))
      (lt_add_of_pos_right _ he0)
    rwa [height_tower h hh.le] at this
  filter_upwards [Ioo_mem_nhds h1 h2] with k hk
  have hk0 : 0 ≤ k := (height_nonneg (by linarith only [he2])).trans hk.1.le
  have h3 : tower h - e < tower k := by
    have := tower_strictMonoOn (mem_Ici.2 (height_nonneg (by exact sub_nonneg.2 he2.le : 0 ≤ tower h - e)))
      (mem_Ici.2 hk0) hk.1
    rwa [tower_height (sub_nonneg.2 he2.le)] at this
  have h4 : tower k < tower h + e := by
    have := tower_strictMonoOn (mem_Ici.2 hk0)
      (mem_Ici.2 (height_nonneg (by linarith only [he0, he2] : 0 ≤ tower h + e))) hk.2
    rwa [tower_height (by linarith only [he0, he2])] at this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem hasDerivAt_tower {h : ℝ} (hh : 0 < h) : HasDerivAt tower (hder (tower h))⁻¹ h := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_tower hh) (hasDerivAt_height _)
    (hder_pos _).ne' ?_
  filter_upwards [Ioi_mem_nhds hh] with k hk
  exact height_tower k (le_of_lt hk)

theorem tower_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : tower a ≤ tower b :=
  tower_strictMonoOn.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab

theorem tower_pos {h : ℝ} (hh : 0 < h) : 0 < tower h := hh.trans_le (le_tower h hh.le)

/-- `lift k u` is the point whose height is `k` more than the height of `u`. -/
noncomputable def lift (k u : ℝ) : ℝ := tower (height u + k)

theorem lift_one {u : ℝ} (hu : 0 ≤ u) : lift 1 u = Real.exp u := by
  rw [lift, tower_add_one (height_nonneg hu), tower_height hu]

theorem height_lift {k u : ℝ} (h : 0 ≤ height u + k) : height (lift k u) = height u + k :=
  height_tower _ h

theorem hasDerivAt_lift {k u : ℝ} (h : 0 < height u + k) :
    HasDerivAt (lift k) ((hder (lift k u))⁻¹ * hder u) u :=
  (hasDerivAt_tower h).comp u ((hasDerivAt_height u).add_const k)

theorem lift_mono {k u u' : ℝ} (hu : 0 ≤ u) (h : 0 ≤ height u + k) (huu : u ≤ u') :
    lift k u ≤ lift k u' :=
  tower_mono h (by linarith only [height_mono hu huu, hu, huu])

theorem tower_one : tower 1 = 1 := by
  have := tower_add_one (le_refl (0 : ℝ))
  rwa [zero_add, tower_of_lt_one le_rfl one_pos, Real.exp_zero] at this

theorem tower_two : tower 2 = Real.exp 1 := by
  have := tower_add_one (zero_le_one : (0 : ℝ) ≤ 1)
  rwa [tower_one, one_add_one_eq_two] at this

/-- `lift k` varies slowly in relative terms. -/
theorem lift_sub_le {k u u' : ℝ} (hu : 1 ≤ u) (huu : u ≤ u') (h : 2 ≤ height u + k) :
    lift k u' - lift k u ≤ lift k u' * (Real.log (lift k u') ^ 2 * ((u' - u) / u)) := by
  have he := Real.exp_one_gt_d9
  have h0 := height_mono (zero_le_one.trans hu) huu
  have h1 : Real.exp 1 ≤ lift k u := by rw [← tower_two]; exact tower_mono zero_le_two h
  have h2 : lift k u ≤ lift k u' := lift_mono (zero_le_one.trans hu) (by linarith only [h]) huu
  have h3 : 0 < lift k u' := by linarith only [he, h1, h2]
  have h4 := hder_mul_le_height_sub h2
  rw [height_lift (by linarith only [h, h0]), height_lift (by linarith only [h])] at h4
  have h5 := height_sub_le_div hu huu
  rw [hder_log (by linarith only [he, h1, h2])] at h4
  have h6 : 1 ≤ Real.log (lift k u') := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (h1.trans h2)
  have h7 := one_div_sq_le_hder h6
  have h8 : lift k u' - lift k u ≤ lift k u' * (Real.log (lift k u') ^ 2 * (height u' - height u)) := by
    have h9 : 1 / Real.log (lift k u') ^ 2 / lift k u' * (lift k u' - lift k u) ≤ height u' - height u := by
      refine le_trans ?_ (h4.trans (by linarith only))
      have : 0 ≤ lift k u' - lift k u := sub_nonneg.2 h2
      gcongr
    rw [div_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h9
    linarith only [h9]
  refine h8.trans ?_
  gcongr

end ExpEscape
