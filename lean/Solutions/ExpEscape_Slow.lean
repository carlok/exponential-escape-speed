import Solutions.ExpEscape_Existence

open Filter Topology Set

namespace ExpEscape

/-- There is an escaping exponential map whose singular orbit grows at most like `log n`. -/
theorem exists_slow_speed :
    ∃ lam : ℂ, Escaping lam ∧ ∀ᶠ n : ℕ in atTop, ‖orb lam n‖ ≤ Real.log n := by
  set k : ℕ → ℕ := fun n => ⌊Real.log (n + 1) / 20⌋₊ + 10 with hk
  have hlog0 : ∀ n : ℕ, 0 ≤ Real.log ((n : ℝ) + 1) := fun n =>
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hstep : ∀ n : ℕ, k (n + 1) ≤ k n + 1 := by
    intro n
    have h1 : Real.log (((n + 1 : ℕ) : ℝ) + 1) / 20 ≤ Real.log ((n : ℝ) + 1) / 20 + 1 := by
      have h2 : Real.log (((n + 1 : ℕ) : ℝ) + 1) ≤ Real.log (2 * ((n : ℝ) + 1)) := by
        apply Real.log_le_log (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      linarith [Real.log_two_lt_d9]
    have h3 := Nat.floor_le_floor h1
    rw [Nat.floor_add_one (div_nonneg (hlog0 n) (by norm_num))] at h3
    simp only [hk]
    omega
  obtain ⟨lam, h0, h⟩ := exists_orbit_near k (by simp [hk]) (fun n => by simp [hk])
    (fun n => by
      have h1 : (0 : ℝ) < k (n + 1) := by simp only [hk]; positivity
      have h2 := Real.log_le_sub_one_of_pos h1
      have h3 : (k (n + 1) : ℝ) ≤ k n + 1 := by exact_mod_cast hstep n
      linarith)
  have key : ∀ n : ℕ, (k n : ℝ) ≤ ‖orb lam (n + 1)‖ ∧ ‖orb lam (n + 1)‖ ≤ 10 * (k n : ℝ) := by
    intro n
    refine norm_bounds_of_near (b := Real.log (k (n + 1))) (by simp [hk]) ?_ ?_
    · have h1 : (0 : ℝ) < k (n + 1) := by simp only [hk]; positivity
      have h2 := Real.log_le_sub_one_of_pos h1
      have h3 : (k (n + 1) : ℝ) ≤ k n + 1 := by exact_mod_cast hstep n
      linarith
    · simpa using h n
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨lam, ⟨h0, ?_⟩, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_atTop_mono (fun n => ?_) (hlog.atTop_div_const (r := 20) (by norm_num))
    have h1 := (Nat.lt_floor_add_one (Real.log ((n : ℝ) + 1) / 20)).le
    have h2 := (key n).1
    simp only [hk] at h2
    push_cast at h2
    linarith
  · have h1 : ∀ᶠ n : ℕ in atTop, ‖orb lam (n + 1)‖ ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      filter_upwards [hlog.eventually_ge_atTop 200] with n hn
      have h2 := Nat.floor_le (div_nonneg (hlog0 n) (by norm_num : (0 : ℝ) ≤ 20))
      have h3 := (key n).2
      simp only [hk] at h3
      push_cast at h3 ⊢
      linarith
    exact (eventually_atTop.1 h1).elim fun N hN => eventually_atTop.2 ⟨N + 1, fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hN m (by omega)⟩

/-- The hypotheses of `recurrent_below` can be satisfied, by one map for all `b`. -/
theorem exists_below_critical :
    ∃ lam : ℂ, Escaping lam ∧ ∀ b : ℝ, ∀ᶠ n : ℕ in atTop,
      height ‖orb lam n‖ ≤
        height n - 1 + 1 / height n + b / (height n * Real.log (height n)) := by
  obtain ⟨lam, hesc, h⟩ := exists_slow_speed
  refine ⟨lam, hesc, fun b => ?_⟩
  have hH : Tendsto (fun n : ℕ => height (n : ℝ)) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_gt_atTop 1, hH.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hH).eventually_ge_atTop (max 1 (-b))] with n h1 h2 h3 h4
  have h2' : (1 : ℝ) < n := by exact_mod_cast h2
  have h5 : height ‖orb lam n‖ ≤ height (Real.log n) :=
    height_strictMonoOn.monotoneOn (norm_nonneg _) (Real.log_nonneg h2'.le) h1
  have h6 := height_log h2'
  have h7 : (1 : ℝ) ≤ Real.log (height n) := (le_max_left _ _).trans h4
  have h8 : -b ≤ Real.log (height n) := (le_max_right _ _).trans h4
  have h9 : 0 ≤ 1 / height n + b / (height n * Real.log (height n)) := by
    have : 1 / height n + b / (height n * Real.log (height n)) =
        (Real.log (height n) + b) / (height n * Real.log (height n)) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  linarith

end ExpEscape
