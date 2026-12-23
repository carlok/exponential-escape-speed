import Solutions.ExpEscape_Drift

/-! The two drift inequalities at the critical speed, with logarithmic potentials. -/

open Filter Topology

namespace ExpEscape

/-- The left step below or at the critical speed. -/
noncomputable def leftStep (b h : ℝ) : ℝ := h - 1 + 1 / h + b / (h * Real.log h)

/-- Elementary bounds for the two steps, on the scale of `log h`. -/
theorem log_steps {b h : ℝ} (hh : 4 ≤ h) (hb : |b| ≤ Real.log h) :
    let e := 1 / h + b / (h * Real.log h)
    0 ≤ e ∧ e ≤ 2 / h ∧ 1 < leftStep b h ∧
    Real.log (h + 1) - Real.log h ≤ 1 / h ∧ 1 / (h + 1) ≤ Real.log (h + 1) - Real.log h ∧
    Real.log (leftStep b h) - Real.log h ≤ -((1 - e) / h) ∧
    -(1 / (h - 1)) ≤ Real.log (leftStep b h) - Real.log h ∧
    (Real.log (h + 1) - Real.log h) + (Real.log (leftStep b h) - Real.log h)
      = Real.log (1 + (b / Real.log h + e) / h ^ 2) := by
  intro e
  have h0 : 0 < h := by linarith
  have hl : 0 < Real.log h := Real.log_pos (by linarith)
  have c1 : -1 ≤ b / Real.log h := by
    rw [le_div_iff₀ hl]; linarith [neg_abs_le b]
  have c2 : b / Real.log h ≤ 1 := by
    rw [div_le_iff₀ hl]; linarith [le_abs_self b]
  have ee : e = (1 + b / Real.log h) / h := by simp only [e]; field_simp
  have e0 : 0 ≤ e := by rw [ee]; exact div_nonneg (by linarith) h0.le
  have e1 : e ≤ 2 / h := by rw [ee]; gcongr; linarith
  have els : leftStep b h = h - 1 + e := by simp only [leftStep, e]; ring
  have l1 : 1 < leftStep b h := by rw [els]; linarith
  have hx0 : 0 < leftStep b h := by linarith
  refine ⟨e0, e1, l1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.log_div (by linarith) h0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  · rw [← Real.log_div (by linarith) h0.ne']
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp; ring
  · rw [← Real.log_div hx0.ne' h0.ne', els]
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) h0)).trans (le_of_eq ?_)
    field_simp; ring
  · rw [← Real.log_div hx0.ne' h0.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hx0 h0))
    rw [inv_div]
    have : h / leftStep b h ≤ h / (h - 1) :=
      div_le_div_of_nonneg_left h0.le (by linarith) (by rw [els]; linarith)
    have h2 : h / (h - 1) = 1 + 1 / (h - 1) := by
      have : h - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  · rw [← Real.log_div (by linarith) h0.ne', ← Real.log_div hx0.ne' h0.ne',
      ← Real.log_mul (by positivity) (div_pos hx0 h0).ne', els]
    congr 1
    have : b / Real.log h = e * h - 1 := by rw [ee]; field_simp; ring
    rw [this]; field_simp; ring

/-- At or below the critical speed, `log log` is a supersolution. -/
theorem loglog_drift {b : ℝ} (hb : b < 1) :
    ∀ᶠ h : ℝ in atTop,
      (Real.log (Real.log (h + 1)) + Real.log (Real.log (leftStep b h))) / 2
        ≤ Real.log (Real.log h) := by
  have t1 : Tendsto (fun h : ℝ => 2 * (Real.log h / h) + 2 / h + 1 / (h + 1)) atTop (𝓝 0) := by
    have a := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have a2 : Tendsto (fun h : ℝ => 2 / h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have a3 : Tendsto (fun h : ℝ => 1 / (h + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    simpa using ((a.const_mul 2).add a2).add a3
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually_ge_atTop |b|,
    t1.eventually_lt_const (show 0 < 1 - b by linarith)] with h hh hl ht
  obtain ⟨e0, e1, l1, -, a2, b1, -, hs⟩ := log_steps hh hl
  set e := 1 / h + b / (h * Real.log h)
  set A := Real.log (h + 1) - Real.log h
  set B := Real.log (leftStep b h) - Real.log h
  have h0 : 0 < h := by linarith
  have hlp : 0 < Real.log h := Real.log_pos (by linarith)
  have hA : Real.log (h + 1) = Real.log h + A := by simp only [A]; ring
  have hB : Real.log (leftStep b h) = Real.log h + B := by simp only [B]; ring
  have hAp : 0 < Real.log (h + 1) := Real.log_pos (by linarith)
  have hBp : 0 < Real.log (leftStep b h) := Real.log_pos l1
  have hh2 : 0 < h ^ 2 := by positivity
  have s1 : A + B ≤ (b / Real.log h + e) / h ^ 2 := by
    rw [hs]
    have hpos : 0 < 1 + (b / Real.log h + e) / h ^ 2 := by
      have : -1 ≤ b / Real.log h := by rw [le_div_iff₀ hlp]; linarith [neg_abs_le b]
      have : -(1 / h ^ 2) ≤ (b / Real.log h + e) / h ^ 2 := by
        rw [← neg_div]; gcongr; linarith
      have : 1 / h ^ 2 < 1 := by rw [div_lt_one hh2]; nlinarith only [hh]
      linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  have e2 : e ≤ 1 := e1.trans (by rw [div_le_one h0]; linarith)
  have s2 : A * B ≤ -((1 - e) / (h * (h + 1))) := by
    have p1 : 0 ≤ 1 / (h + 1) := by positivity
    have p2 : 0 ≤ (1 - e) / h := div_nonneg (by linarith) h0.le
    have p3 : 1 / (h + 1) * ((1 - e) / h) ≤ A * (-B) :=
      mul_le_mul a2 (by linarith) p2 (p1.trans a2)
    have p4 : 1 / (h + 1) * ((1 - e) / h) = (1 - e) / (h * (h + 1)) := by
      field_simp
    linarith
  have key : Real.log h * (A + B) + A * B ≤ 0 := by
    have q1 : Real.log h * (A + B) ≤ (b + Real.log h * e) / h ^ 2 := by
      refine (mul_le_mul_of_nonneg_left s1 hlp.le).trans (le_of_eq ?_)
      field_simp
    have q2 : (1 - e - 1 / (h + 1)) / h ^ 2 ≤ (1 - e) / (h * (h + 1)) := by
      have : (1 - e) / (h * (h + 1)) = ((1 - e) * (1 - 1 / (h + 1))) / h ^ 2 := by
        field_simp; ring
      rw [this]; gcongr
      have : 0 ≤ e * (1 / (h + 1)) := by positivity
      nlinarith only [this]
    have q3 : Real.log h * e ≤ 2 * (Real.log h / h) := by
      refine (mul_le_mul_of_nonneg_left e1 hlp.le).trans (le_of_eq ?_)
      ring
    have q4 : (b + Real.log h * e) / h ^ 2 ≤ (1 - e - 1 / (h + 1)) / h ^ 2 := by
      gcongr; linarith
    linarith
  have fin : Real.log (h + 1) * Real.log (leftStep b h) ≤ Real.log h ^ 2 := by
    rw [hA, hB]; nlinarith only [key]
  have := Real.log_le_log (mul_pos hAp hBp) fin
  rw [Real.log_mul hAp.ne' hBp.ne', Real.log_pow] at this
  push_cast at this
  linarith

/-- The drift inequality in the proof of Theorem A (i), uniformly in the weight `B ≥ 0`. -/
theorem drift_recurrent_log {b : ℝ} (hb : b < 1) :
    ∀ᶠ h : ℝ in atTop, ∀ B : ℝ, 0 ≤ B →
      ((B * Real.log (Real.log (h + 1)) - 1 / (h + 1))
        + (B * Real.log (Real.log (leftStep b h)) - 1 / leftStep b h)) / 2
        ≤ B * Real.log (Real.log h) - 1 / h - 1 / (4 * h ^ 3) := by
  have h3 := drift_tendsto (-1) (7 / 5)
  have h4 : (1 : ℝ) / 4 < -1 * (-1 - 1 + 7 / 5) / 2 := by norm_num
  filter_upwards [loglog_drift hb, h3.eventually_const_lt h4, eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop |b|,
    Real.tendsto_log_atTop.eventually_ge_atTop (5 / 2 * |b|)] with h e1 e2 hh hl hl2 B hB
  obtain ⟨-, -, l1, -⟩ := log_steps hh hl
  have h0 : 0 < h := by linarith only [hh]
  have hs : 0 < h ^ 2 := by positivity
  have hlp : 0 < Real.log h := Real.log_pos (by linarith only [hh])
  have a2 : 1 / h + 1 / (4 * h ^ 3) ≤ (1 / (h + 1) + 1 / leftStep b h) / 2 := by
    have b1 : ∀ x : ℝ, x ^ (-1 : ℝ) = 1 / x := fun x => by rw [Real.rpow_neg_one, one_div]
    rw [b1, b1, b1] at e2
    have b2 : 1 / 4 / h ^ 2 < (1 / (h + 1) + 1 / (h - 1 + 7 / 5 / h)) / 2 / (1 / h) - 1 := by
      rw [div_lt_iff₀ hs]; linarith only [e2]
    have b3 : (1 / (h + 1) + 1 / (h - 1 + 7 / 5 / h)) / 2 / (1 / h)
        = h * ((1 / (h + 1) + 1 / (h - 1 + 7 / 5 / h)) / 2) := by field_simp
    rw [b3] at b2
    have b4 : 1 / h + 1 / (4 * h ^ 3) = (1 + 1 / 4 / h ^ 2) / h := by field_simp
    have b5 : 1 / (h - 1 + 7 / 5 / h) ≤ 1 / leftStep b h := by
      apply one_div_le_one_div_of_le (by linarith only [l1])
      have t1 : b / (h * Real.log h) ≤ 2 / 5 / h := by
        have hq : b / (h * Real.log h) = b / Real.log h / h := by field_simp
        have hq2 : b / Real.log h ≤ 2 / 5 := by
          rw [div_le_iff₀ hlp]; linarith only [hl2, le_abs_self b]
        rw [hq]; exact div_le_div_of_nonneg_right hq2 h0.le
      have t2 : (7 : ℝ) / 5 / h = 1 / h + 2 / 5 / h := by ring
      simp only [leftStep]; linarith only [t1, t2]
    have b6 : 1 / h + 1 / (4 * h ^ 3) ≤ (1 / (h + 1) + 1 / (h - 1 + 7 / 5 / h)) / 2 := by
      rw [b4, div_le_iff₀ h0]; linarith only [b2]
    linarith only [b5, b6]
  linarith only [mul_le_mul_of_nonneg_left e1 hB, a2]

/-- Lower bound for the first-order term. -/
theorem first_order_lower {b h : ℝ} (hh : 4 ≤ h) (hl : |b| ≤ Real.log h) (hl1 : 1 ≤ Real.log h)
    (hb0 : 0 < b) (ht7 : (b + 2) / h ≤ 1) :
    b / Real.log h / h ^ 2 * (1 - (b + 2) / h)
      ≤ (Real.log (h + 1) - Real.log h) + (Real.log (leftStep b h) - Real.log h) := by
  obtain ⟨e0, e1, -, -, -, -, -, hsum⟩ := log_steps hh hl
  rw [hsum]
  set e := 1 / h + b / (h * Real.log h)
  set L := Real.log h
  have h0 : 0 < h := by linarith
  set t := (b / L + e) / h ^ 2 with ht
  have bl : 0 < b / L := by positivity
  have t0 : 0 ≤ t := by positivity
  have t3 : t ≤ (b + 2) / h := by
    have h4 : b / L ≤ b := div_le_self hb0.le hl1
    have h5 : e ≤ 2 := e1.trans (by rw [div_le_iff₀ h0]; linarith)
    exact div_le_div₀ (by linarith) (by linarith) h0 (by nlinarith)
  have t4 : b / L / h ^ 2 ≤ t := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t5 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t by linarith)
  have t6 : t * (1 - t) ≤ 1 - (1 + t)⁻¹ := by
    have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [this, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg t0 (mul_nonneg t0 t0)]
  exact (mul_le_mul t4 (by linarith) (by linarith) t0).trans (t6.trans t5)

/-- Upper bound for the second-order terms. -/
theorem second_order_upper {b h s : ℝ} (hh : 4 ≤ h) (hl : |b| ≤ Real.log h)
    (ht1 : 2 * (1 / (h - 1)) + (1 / (h - 1)) ^ 2 ≤ s) :
    (Real.log (h + 1) - Real.log h) ^ 2 + (Real.log (leftStep b h) - Real.log h) ^ 2
      ≤ (2 + s) / h ^ 2 := by
  obtain ⟨-, e1, -, a1, a2, b1, b2, -⟩ := log_steps hh hl
  set e := 1 / h + b / (h * Real.log h)
  set A := Real.log (h + 1) - Real.log h
  set B := Real.log (leftStep b h) - Real.log h
  have h0 : 0 < h := by linarith
  have hh1 : h - 1 ≠ 0 := by linarith
  have nA : 0 ≤ A := le_trans (by positivity) a2
  have e2 : e ≤ 1 := e1.trans (by rw [div_le_one h0]; linarith)
  have nB : 0 ≤ -B := by
    have : 0 ≤ (1 - e) / h := div_nonneg (by linarith) h0.le
    linarith
  have q1 : A ^ 2 ≤ (1 / h) ^ 2 := pow_le_pow_left₀ nA a1 2
  have q2 : (-B) ^ 2 ≤ (1 / (h - 1)) ^ 2 := pow_le_pow_left₀ nB (by linarith) 2
  have q3 : (1 / (h - 1)) ^ 2 = (1 + (2 * (1 / (h - 1)) + (1 / (h - 1)) ^ 2)) / h ^ 2 := by
    field_simp; ring
  have q4 : (1 + (2 * (1 / (h - 1)) + (1 / (h - 1)) ^ 2)) / h ^ 2 ≤ (1 + s) / h ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have q5 : (2 + s) / h ^ 2 = (1 / h) ^ 2 + (1 + s) / h ^ 2 := by field_simp; ring
  have q6 : (-B) ^ 2 = B ^ 2 := neg_sq B
  rw [q5]; linarith

/-- The arithmetic at the end of the proof of `drift_transient_log`. -/
theorem drift_assemble {b k s N x y P Q : ℝ} (hk : 0 < k) (hd0 : 0 < b - 1 - k) (hN0 : 0 < N)
    (hs1 : s ≤ 1) (hsq : (k + 1) * s ≤ (b - 1 - k) / 4)
    (x1 : (b - (b - 1 - k) / 4) / N ≤ x + y) (x2 : x ^ 2 + y ^ 2 ≤ (2 + s) / N)
    (T1 : P - 1 - -k * x - -k * (-k - 1) / 2 * x ^ 2 ≤ k * (b - 1 - k) / 32 * x ^ 2)
    (T2 : Q - 1 - -k * y - -k * (-k - 1) / 2 * y ^ 2 ≤ k * (b - 1 - k) / 32 * y ^ 2) :
    (P + Q) / 2 ≤ 1 - k * (b - 1 - k) / 4 / N := by
  set d := b - 1 - k with hd
  set r : ℝ := k * d / 32 with hr
  have hr0 : 0 < r := by positivity
  have y1 := mul_le_mul_of_nonneg_left x1 hk.le
  have y2 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ k * (k + 1) / 2 + r by positivity)
  have y3 : (k * d / 2) / N ≤ (k * (b - d / 4) - (k * (k + 1) / 2 + r) * (2 + s)) / N := by
    apply div_le_div_of_nonneg_right _ hN0.le
    have z1 : k * ((k + 1) * s) ≤ k * (d / 4) := mul_le_mul_of_nonneg_left hsq hk.le
    have z2 : r * s ≤ r := mul_le_of_le_one_right hr0.le hs1
    have z3 : b = d + 1 + k := by rw [hd]; ring
    have z5 : 0 < k * d := mul_pos hk hd0
    rw [z3]
    have z6 : k * (d + 1 + k - d / 4) - (k * (k + 1) / 2 + r) * (2 + s)
        = k * d * (3 / 4) - k * ((k + 1) * s) / 2 - 2 * r - r * s := by ring
    rw [z6]; linarith
  have y4 : (k * (b - d / 4) - (k * (k + 1) / 2 + r) * (2 + s)) / N
      = k * ((b - d / 4) / N) - (k * (k + 1) / 2 + r) * ((2 + s) / N) := by ring
  have y5 : (k * d / 2) / N = 2 * (k * d / 4 / N) := by ring
  rw [y4, y5] at y3
  have y6 : (k * (k + 1) / 2 + r) * (x ^ 2 + y ^ 2)
      = -k * (-k - 1) / 2 * x ^ 2 + -k * (-k - 1) / 2 * y ^ 2 + r * x ^ 2 + r * y ^ 2 := by ring
  rw [y6] at y2
  have y7 : k * (x + y) = -(-k * x) - (-k * y) := by ring
  rw [y7] at y1
  linarith

/-- The drift inequality in the proof of Theorem A (ii): above the critical speed a negative power
of `log` is a strict supersolution. -/
theorem drift_transient_log {b k : ℝ} (hk : 0 < k) (hkb : k < b - 1) :
    ∀ᶠ h : ℝ in atTop,
      (Real.log (h + 1) ^ (-k) + Real.log (leftStep b h) ^ (-k)) / 2
        ≤ Real.log h ^ (-k) * (1 - k * (b - 1 - k) / 4 / (h * Real.log h) ^ 2) := by
  set d := b - 1 - k with hd
  have hd0 : 0 < d := by linarith
  -- the quadratic upper bound for `(1 + x) ^ (-k)`, with a small extra term
  set r : ℝ := k * d / 32 with hr
  have hr0 : 0 < r := by positivity
  have hT := (one_add_rpow_isLittleO (-k)).bound hr0
  have hlog := Real.tendsto_log_atTop
  have i1 : Tendsto (fun h : ℝ => 1 / (h - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have ix : Tendsto (fun h : ℝ => (Real.log (h + 1) - Real.log h) / Real.log h) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ i1
    filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop |b|,
      hlog.eventually_ge_atTop 1] with h hh hl hl1
    obtain ⟨-, -, -, a1, a2, -⟩ := log_steps hh hl
    have h0 : 0 < h := by linarith
    have n0 : 0 ≤ Real.log (h + 1) - Real.log h := le_trans (by positivity) a2
    rw [Real.norm_of_nonneg (div_nonneg n0 (by linarith))]
    refine (div_le_self n0 hl1).trans (a1.trans ?_)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have iy : Tendsto (fun h : ℝ => (Real.log (leftStep b h) - Real.log h) / Real.log h) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ i1
    filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop |b|,
      hlog.eventually_ge_atTop 1] with h hh hl hl1
    obtain ⟨-, e1, -, -, -, b1, b2, -⟩ := log_steps hh hl
    have h0 : 0 < h := by linarith
    have e2 : 1 / h + b / (h * Real.log h) ≤ 1 := e1.trans (by rw [div_le_one h0]; linarith)
    have n0 : Real.log (leftStep b h) - Real.log h ≤ 0 :=
      b1.trans (neg_nonpos.2 (div_nonneg (by linarith) h0.le))
    rw [norm_div, Real.norm_of_nonpos n0, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log h)]
    refine (div_le_self (by linarith) hl1).trans (by linarith)
  have t1 : Tendsto (fun h : ℝ => 2 * (1 / (h - 1)) + (1 / (h - 1)) ^ 2) atTop (𝓝 0) := by
    simpa using (i1.const_mul 2).add (i1.pow 2)
  set s : ℝ := min (d / (4 * (k + 1))) 1 with hs
  have hs0 : 0 < s := lt_min (by positivity) one_pos
  have t2 : Tendsto (fun h : ℝ => (b + 2) / h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop |b|, hlog.eventually_ge_atTop 1,
    ix.eventually hT, iy.eventually hT, t1.eventually_lt_const hs0,
    t2.eventually_lt_const (show 0 < min (d / (4 * (b + 1))) 1 from
      lt_min (by have : 0 < b + 1 := by linarith
                 positivity) one_pos)] with h hh hl hl1 T1 T2 ht1 ht2
  obtain ⟨e0, e1, l1, a1, a2, b1, b2, hsum⟩ := log_steps hh hl
  set e := 1 / h + b / (h * Real.log h)
  set A := Real.log (h + 1) - Real.log h with hA
  set B := Real.log (leftStep b h) - Real.log h with hB
  set L := Real.log h with hL
  have h0 : 0 < h := by linarith
  have hlp : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  have hAe : Real.log (h + 1) = L * (1 + A / L) := by rw [hA]; field_simp; ring
  have hBe : Real.log (leftStep b h) = L * (1 + B / L) := by rw [hB]; field_simp; ring
  have pA : 0 < 1 + A / L := by
    have : 0 < Real.log (h + 1) := Real.log_pos (by linarith)
    rw [hAe] at this; exact (pos_iff_pos_of_mul_pos this).1 hlp
  have pB : 0 < 1 + B / L := by
    have : 0 < Real.log (leftStep b h) := Real.log_pos l1
    rw [hBe] at this; exact (pos_iff_pos_of_mul_pos this).1 hlp
  have hLk : 0 < L ^ (-k) := Real.rpow_pos_of_pos hlp _
  rw [hAe, hBe, Real.mul_rpow hlp.le pA.le, Real.mul_rpow hlp.le pB.le]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at T1 T2
  have T1 := (abs_le.1 T1).2
  have T2 := (abs_le.1 T2).2
  have hh1 : 0 < h - 1 := by linarith
  have w0 : b / L / h ^ 2 * (1 - (b + 2) / h) ≤ A + B :=
    first_order_lower hh hl hl1 hb0 (ht2.trans_le (min_le_right _ _)).le
  have w1 : A ^ 2 + B ^ 2 ≤ (2 + s) / h ^ 2 := second_order_upper hh hl ht1.le
  have hbq : b * ((b + 2) / h) ≤ d / 4 := by
    have h5 := (ht2.trans_le (min_le_left _ _)).le
    have h6 : 0 < b + 1 := by linarith
    calc b * ((b + 2) / h) ≤ (b + 1) * (d / (4 * (b + 1))) :=
          mul_le_mul (by linarith) h5 (by positivity) h6.le
      _ = d / 4 := by field_simp
  have hsq : (k + 1) * s ≤ d / 4 := by
    calc (k + 1) * s ≤ (k + 1) * (d / (4 * (k + 1))) := by gcongr; exact min_le_left _ _
      _ = d / 4 := by field_simp
  have hs1 : s ≤ 1 := min_le_right _ _
  -- normalise
  set N := (h * L) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have x1 : (b - d / 4) / N ≤ A / L + B / L := by
    have : A / L + B / L = (A + B) / L := by ring
    rw [this, le_div_iff₀ hlp]
    refine le_trans ?_ w0
    have h7 : (b - d / 4) / N * L = (b - d / 4) / (L * h ^ 2) := by rw [hN]; field_simp
    have h8 : b / L / h ^ 2 * (1 - (b + 2) / h) = (b - b * ((b + 2) / h)) / (L * h ^ 2) := by
      field_simp
    rw [h7, h8]; gcongr
  have x2 : (A / L) ^ 2 + (B / L) ^ 2 ≤ (2 + s) / N := by
    have : (A / L) ^ 2 + (B / L) ^ 2 = (A ^ 2 + B ^ 2) / L ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    refine w1.trans (le_of_eq ?_)
    rw [hN]; field_simp
  have fin : ((1 + A / L) ^ (-k) + (1 + B / L) ^ (-k)) / 2 ≤ 1 - k * d / 4 / N :=
    drift_assemble hk hd0 hN0 hs1 hsq x1 x2 T1 T2
  have := mul_le_mul_of_nonneg_left fin hLk.le
  linarith

end ExpEscape
