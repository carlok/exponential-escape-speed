import Solutions.ExpEscape_Walk

/-! Two functions of the height, used for Theorem B(i).

The phase is the distance of `N h - c` to the integers. It does not change under the steps `+1` and
`-δ` when `N δ` is an integer. The Green sum `∑ E k min(1, e^{-γ(h - k)})` is a supersolution for the
walk with these two steps, and its excess at `h` is at least a multiple of `E (⌊h⌋ - 1)`. -/

open Filter Topology Set

namespace ExpEscape

/-- The distance of `N h - c` to the integers. -/
noncomputable def phase (N : ℕ) (c h : ℝ) : ℝ := ‖((N * h - c : ℝ) : UnitAddCircle)‖

theorem phase_nonneg (N : ℕ) (c h : ℝ) : 0 ≤ phase N c h := norm_nonneg _

theorem norm_circle_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

theorem circle_int (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The phase is Lipschitz. -/
theorem phase_le (N : ℕ) (c h h' : ℝ) : phase N c h' ≤ phase N c h + N * |h' - h| := by
  have h1 : ((N * h' - c : ℝ) : UnitAddCircle) =
      ((N * h - c : ℝ) : UnitAddCircle) + ((N * (h' - h) : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  rw [phase, h1]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_circle_le _).trans_eq ?_))
  rw [abs_mul, Nat.abs_cast]

theorem phase_shift (N : ℕ) (c h : ℝ) {x : ℝ} {n : ℤ} (hx : N * x = n) :
    phase N c (h + x) = phase N c h := by
  have h1 : ((N * (h + x) - c : ℝ) : UnitAddCircle) =
      ((N * h - c : ℝ) : UnitAddCircle) + ((n : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add, ← hx]; congr 1; ring
  rw [phase, h1, circle_int, add_zero, phase]

theorem phase_add_one (N : ℕ) (c h : ℝ) : phase N c (h + 1) = phase N c h :=
  phase_shift N c h (n := N) (by simp)

theorem phase_sub_rat (del : ℚ) (c h : ℝ) : phase del.den c (h - del) = phase del.den c h := by
  rw [sub_eq_add_neg]
  refine phase_shift _ c h (n := -del.num) ?_
  have h1 : (del.den : ℝ) ≠ 0 := by exact_mod_cast del.den_nz
  have h2 : (del : ℝ) = del.num / del.den := by exact_mod_cast (Rat.num_div_den del).symm
  rw [h2]; push_cast; field_simp

/-- The points of phase zero for `c` and for `c + 1/2` are far apart. -/
theorem phase_half {N : ℕ} {h : ℝ} (h1 : phase N 0 h ≤ 1 / 8) (h2 : phase N (1 / 2) h ≤ 1 / 8) : False := by
  have h3 : ((1 / 2 : ℝ) : UnitAddCircle) =
      ((N * h - 0 : ℝ) : UnitAddCircle) - ((N * h - 1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_sub]; congr 1; ring
  have h4 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    have := AddCircle.norm_half_period_eq (1 : ℝ)
    simpa using this
  rw [h3] at h4
  have h5 := norm_sub_le ((N * h - 0 : ℝ) : UnitAddCircle) ((N * h - 1 / 2 : ℝ) : UnitAddCircle)
  rw [phase] at h1 h2
  linarith only [h1, h2, h4, h5]

theorem phase_eq_zero {N : ℕ} (hN : N ≠ 0) (c : ℝ) (j : ℕ) : phase N c ((c + j) / N) = 0 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : (N * ((c + j) / N) - c : ℝ) = ((j : ℤ) : ℝ) := by push_cast; field_simp; ring
  rw [phase, h1, circle_int, norm_zero]

/-- The potential of one source. -/
noncomputable def spot (g x : ℝ) : ℝ := min 1 (Real.exp (-(g * x)))

theorem spot_nonneg (g x : ℝ) : 0 ≤ spot g x := le_min zero_le_one (Real.exp_pos _).le

theorem spot_le_one (g x : ℝ) : spot g x ≤ 1 := min_le_left _ _

theorem spot_anti {g : ℝ} (hg : 0 ≤ g) : Antitone (spot g) := fun _ _ hxy =>
  min_le_min_left _ (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hg)))

theorem spot_super {g d t k : ℝ}
    (hk : (Real.exp (-(g * (1 - t))) + Real.exp (g * (d + t))) / 2 ≤ 1 - k) (hk0 : 0 ≤ k) (x : ℝ) :
    (spot g (x + (1 - t)) + spot g (x - (d + t))) / 2 ≤ spot g x := by
  have h1 : spot g (x + (1 - t)) ≤ Real.exp (-(g * (1 - t))) * Real.exp (-(g * x)) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have h2 : spot g (x - (d + t)) ≤ Real.exp (g * (d + t)) * Real.exp (-(g * x)) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  refine le_min (by linarith only [spot_le_one g (x + (1 - t)), spot_le_one g (x - (d + t))]) ?_
  have h3 := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(g * x))).le
  have h4 := mul_nonneg hk0 (Real.exp_pos (-(g * x))).le
  linarith only [h1, h2, h3, h4]

theorem spot_super' {g d t k : ℝ} (hg : 0 < g)
    (hk : (Real.exp (-(g * (1 - t))) + Real.exp (g * (d + t))) / 2 ≤ 1 - k) (hk0 : 0 ≤ k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (spot g (x + (1 - t)) + spot g (x - (d + t))) / 2 + k * Real.exp (-(g * 2)) ≤ spot g x := by
  have h1 : spot g (x + (1 - t)) ≤ Real.exp (-(g * (1 - t))) * Real.exp (-(g * x)) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have h2 : spot g (x - (d + t)) ≤ Real.exp (g * (d + t)) * Real.exp (-(g * x)) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have h5 : spot g x = Real.exp (-(g * x)) :=
    min_eq_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hg.le hx0)))
  have h6 : Real.exp (-(g * 2)) ≤ Real.exp (-(g * x)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hx2 hg.le))
  have h3 := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(g * x))).le
  have h4 := mul_le_mul_of_nonneg_left h6 hk0
  rw [h5]
  linarith only [h1, h2, h3, h4]

/-- The Green sum with weights `E`. -/
noncomputable def green (E : ℕ → ℝ) (g h : ℝ) : ℝ := ∑' k : ℕ, E k * spot g (h - k)

variable {E : ℕ → ℝ}

theorem green_summable (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E) (g h : ℝ) :
    Summable fun k : ℕ => E k * spot g (h - k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hE0 k) (spot_nonneg _ _))
    (fun k => mul_le_of_le_one_right (hE0 k) (spot_le_one _ _)) hE

theorem green_nonneg (hE0 : ∀ k, 0 ≤ E k) (g h : ℝ) : 0 ≤ green E g h :=
  tsum_nonneg fun k => mul_nonneg (hE0 k) (spot_nonneg _ _)

theorem green_anti (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E) {g : ℝ} (hg : 0 ≤ g) : Antitone (green E g) :=
  fun x y hxy => (green_summable hE0 hE g y).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (spot_anti hg (by linarith only [hxy])) (hE0 k)) (green_summable hE0 hE g x)

theorem green_pos (hE0 : ∀ k, 0 < E k) (hE : Summable E) (g h : ℝ) : 0 < green E g h :=
  (green_summable (fun k => (hE0 k).le) hE g h).tsum_pos
    (fun k => mul_nonneg (hE0 k).le (spot_nonneg _ _)) 0 (mul_pos (hE0 0) (lt_min one_pos (Real.exp_pos _)))

theorem green_tendsto (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E) {g : ℝ} (hg : 0 < g) :
    Tendsto (green E g) atTop (𝓝 0) := by
  have h1 : Tendsto (fun h : ℝ => ∑' k : ℕ, E k * spot g (h - k)) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hE (fun k => ?_) (Eventually.of_forall fun h k => ?_)
    · have h2 : Tendsto (fun h : ℝ => Real.exp (-(g * (h - k)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_atTop_add_const_right _ (-(k : ℝ)) tendsto_id).const_mul_atTop hg)
      have h3 : Tendsto (fun h : ℝ => spot g (h - k)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => spot_nonneg _ _)
          fun _ => min_le_right _ _
      simpa using h3.const_mul (E k)
    · rw [Real.norm_of_nonneg (mul_nonneg (hE0 k) (spot_nonneg _ _))]
      exact mul_le_of_le_one_right (hE0 k) (spot_le_one _ _)
  rw [tsum_zero] at h1
  exact h1

/-- The Green sum is a supersolution, with a definite excess. -/
theorem green_super (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E) {g d t k : ℝ} (hg : 0 < g)
    (hk : (Real.exp (-(g * (1 - t))) + Real.exp (g * (d + t))) / 2 ≤ 1 - k) (hk0 : 0 ≤ k) {h : ℝ} {n : ℕ}
    (h1 : (n : ℝ) ≤ h) (h2 : h ≤ n + 2) :
    (green E g (h + (1 - t)) + green E g (h - (d + t))) / 2 + k * Real.exp (-(g * 2)) * E n ≤ green E g h := by
  classical
  have s1 := green_summable hE0 hE g (h + (1 - t))
  have s2 := green_summable hE0 hE g (h - (d + t))
  have s3 := green_summable hE0 hE g h
  have s4 : Summable fun j : ℕ => if j = n then k * Real.exp (-(g * 2)) * E n else 0 :=
    (hasSum_ite_eq n (k * Real.exp (-(g * 2)) * E n)).summable
  have e1 : k * Real.exp (-(g * 2)) * E n = ∑' j : ℕ, if j = n then k * Real.exp (-(g * 2)) * E n else 0 :=
    (tsum_ite_eq n fun _ => k * Real.exp (-(g * 2)) * E n).symm
  rw [green, green, green, e1, ← s1.tsum_add s2, ← tsum_div_const, ← ((s1.add s2).div_const 2).tsum_add s4]
  refine (((s1.add s2).div_const 2).add s4).tsum_le_tsum (fun j => ?_) s3
  have e2 : h + (1 - t) - j = h - j + (1 - t) := by ring
  have e3 : h - (d + t) - j = h - j - (d + t) := by ring
  rw [e2, e3]
  split_ifs with hj
  · subst hj
    have := mul_le_mul_of_nonneg_left
      (spot_super' hg hk hk0 (x := h - j) (by linarith only [h1]) (by linarith only [h2])) (hE0 j)
    linarith only [this]
  · have := mul_le_mul_of_nonneg_left (spot_super hk hk0 (h - j)) (hE0 j)
    linarith only [this]

end ExpEscape
