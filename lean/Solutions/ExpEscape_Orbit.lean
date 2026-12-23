import Definitions.Def_ExpEscape

open Filter Topology Set BoundedContinuousFunction

namespace ExpEscape

theorem norm_log_one_add_sub_le {w w' : ℂ} (h : ‖w‖ ≤ 1 / 4) (h' : ‖w'‖ ≤ 1 / 4) :
    ‖Complex.log (1 + w) - Complex.log (1 + w')‖ ≤ 2 * ‖w - w'‖ := by
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4),
      HasDerivWithinAt (fun z => Complex.log (1 + z)) (1 / (1 + z))
        (Metric.closedBall (0 : ℂ) (1 / 4)) z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 : (1 + z) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_of_norm_lt_one
      linarith
    exact (((hasDerivAt_id z).const_add 1).clog h1).hasDerivWithinAt
  have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4), ‖1 / (1 + z)‖ ≤ 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 : 1 / 2 ≤ ‖1 + z‖ := by
      have h2 := norm_sub_norm_le (1 : ℂ) (-z)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h2
      linarith
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  exact (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (mem_closedBall_zero_iff.2 h') (mem_closedBall_zero_iff.2 h)

/-- **Prescribed escape.** If `10 ≤ k 0 ≤ k n` and `log k (n+1) ≤ k n` for all `n`, there is a
parameter whose singular orbit satisfies `|f^(n+1)(0) - 2 π i k n - log (k (n+1) / k 0)| ≤ 1/2`. -/
theorem exists_orbit_near_half (k : ℕ → ℕ) (h10 : 10 ≤ k 0) (hmin : ∀ n, k 0 ≤ k n)
    (hlog : ∀ n, Real.log (k (n + 1)) ≤ k n) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ n : ℕ,
      ‖orb lam (n + 1) - 2 * Real.pi * Complex.I * (k n : ℂ) -
        (Real.log (k (n + 1) / k 0) : ℝ)‖ ≤ 1 / 2 := by
  have hk : ∀ n, (10 : ℝ) ≤ k n := fun n => by exact_mod_cast h10.trans (hmin n)
  have hkpos : ∀ n, (0 : ℝ) < k n := fun n => by linarith [hk n]
  have hpi := Real.pi_gt_three
  -- the centres and the main corrections
  set c : ℕ → ℂ := fun n => 2 * Real.pi * Complex.I * (k n : ℂ) with hc
  set t : ℕ → ℝ := fun n => Real.log (k (n + 1) / k 0) with ht
  have hcn : ∀ n, ‖c n‖ = 2 * Real.pi * k n := by
    intro n
    simp [hc, abs_of_pos Real.pi_pos]
  have hc0 : ∀ n, c n ≠ 0 := by
    intro n h
    have := hcn n
    rw [h, norm_zero] at this
    nlinarith [hkpos n, Real.pi_pos, mul_pos Real.pi_pos (hkpos n)]
  have ht0 : ∀ n, 0 ≤ t n := fun n =>
    Real.log_nonneg (by rw [le_div_iff₀ (hkpos 0), one_mul]; exact_mod_cast hmin (n + 1))
  have ht1 : ∀ n, t n ≤ Real.log (k (n + 1)) := by
    intro n
    simp only [ht]
    rw [Real.log_div (hkpos _).ne' (hkpos _).ne']
    linarith [Real.log_nonneg (by linarith [hk 0] : (1 : ℝ) ≤ k 0)]
  -- relative displacement
  set w : (ℕ →ᵇ ℂ) → ℕ → ℂ := fun u n => ((t n : ℂ) + u n) / c n with hw
  have hwb : ∀ u : ℕ →ᵇ ℂ, ‖u‖ ≤ 1 → ∀ n, ‖w u n‖ ≤ 1 / 4 := by
    intro u hu n
    simp only [hw]
    rw [norm_div, hcn, div_le_iff₀ (by have := hkpos n; positivity)]
    have h1 : ‖(t n : ℂ) + u n‖ ≤ k n + 1 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((u.norm_coe_le_norm n).trans hu))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht0 n)]
      exact (ht1 n).trans (hlog n)
    have h2 := hk n
    nlinarith
  have hwd : ∀ u v : ℕ →ᵇ ℂ, ∀ n, ‖w u n - w v n‖ ≤ ‖u - v‖ / 60 := by
    intro u v n
    have e : w u n - w v n = (u - v) n / c n := by
      simp only [hw, BoundedContinuousFunction.coe_sub, Pi.sub_apply]
      rw [← sub_div]; congr 1; ring
    rw [e, norm_div, hcn]
    have h1 := (u - v).norm_coe_le_norm n
    have h2 := hk n
    apply div_le_div₀ (norm_nonneg _) h1 (by norm_num)
    nlinarith
  -- the operator
  have hGb : ∀ u : ℕ →ᵇ ℂ, ‖u‖ ≤ 1 → ∀ n,
      ‖Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0)‖ ≤ 1 := by
    intro u hu n
    have h1 := norm_log_one_add_sub_le (hwb u hu (n + 1)) (hwb u hu 0)
    have h2 := norm_sub_le (w u (n + 1)) (w u 0)
    linarith [hwb u hu (n + 1), hwb u hu 0]
  classical
  set G : (ℕ →ᵇ ℂ) → (ℕ →ᵇ ℂ) := fun u =>
    if hu : ‖u‖ ≤ 1 then
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n => Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0)) 1 (hGb u hu)
    else 0 with hG
  have hGv : ∀ u : ℕ →ᵇ ℂ, ‖u‖ ≤ 1 → ∀ n,
      G u n = Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0) := by
    intro u hu n
    simp only [hG, dif_pos hu]
    rfl
  have hmaps : MapsTo G (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro n
    rw [hGv u hu]
    exact hGb u hu n
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict G _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [mem_closedBall_zero_iff] at hu hv
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [MapsTo.val_restrict_apply]
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro n
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hGv u hu, hGv v hv]
    have a1 := norm_log_one_add_sub_le (hwb u hu (n + 1)) (hwb v hv (n + 1))
    have a2 := norm_log_one_add_sub_le (hwb u hu 0) (hwb v hv 0)
    have b1 := hwd u v (n + 1)
    have b2 := hwd u v 0
    have e : Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0)
        - (Complex.log (1 + w v (n + 1)) - Complex.log (1 + w v 0))
        = (Complex.log (1 + w u (n + 1)) - Complex.log (1 + w v (n + 1)))
          - (Complex.log (1 + w u 0) - Complex.log (1 + w v 0)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h0 := norm_nonneg (u - v)
    push_cast
    linarith
  obtain ⟨u, hu, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (x := 0) (by simp) (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hu
  -- the orbit
  set s : ℕ → ℂ := fun n => c n + t n + u n with hs
  have hsw : ∀ n, s n = c n * (1 + w u n) := by
    intro n
    simp only [hs, hw]
    field_simp [hc0 n]
    ring
  have hne : ∀ n, 1 + w u n ≠ 0 := by
    intro n h
    have h1 := hwb u hu n
    have h2 : w u n = -1 := by linear_combination h
    rw [h2, norm_neg, norm_one] at h1
    norm_num at h1
  have hs0 : ∀ n, s n ≠ 0 := fun n => by rw [hsw]; exact mul_ne_zero (hc0 n) (hne n)
  have hstep : ∀ n, s 0 * Complex.exp (s n) = s (n + 1) := by
    intro n
    have h1 : u n = Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0) := by
      rw [← hGv u hu n]
      exact congrArg (fun v : ℕ →ᵇ ℂ => v n) hfix.symm
    have h2 : Complex.exp (c n) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k n, by simp only [hc]; push_cast; ring⟩
    have h3 : Complex.exp (t n : ℂ) = c (n + 1) / c 0 := by
      rw [← Complex.ofReal_exp]
      simp only [ht]
      rw [Real.exp_log (div_pos (hkpos _) (hkpos _))]
      have hk0 : (k 0 : ℂ) ≠ 0 := by exact_mod_cast (hkpos 0).ne'
      have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [hc]
      push_cast
      field_simp
    have h4 : Complex.exp (u n) = (1 + w u (n + 1)) / (1 + w u 0) := by
      rw [h1, Complex.exp_sub, Complex.exp_log (hne _), Complex.exp_log (hne _)]
    have h5 : Complex.exp (s n) = c (n + 1) / c 0 * ((1 + w u (n + 1)) / (1 + w u 0)) := by
      simp only [hs]
      rw [Complex.exp_add, Complex.exp_add, h2, h3, h4, one_mul]
    rw [h5, hsw 0, hsw (n + 1)]
    have := hc0 0
    have := hne 0
    field_simp
  refine ⟨s 0, hs0 0, ?_⟩
  have horb : ∀ n, orb (s 0) (n + 1) = s n := by
    intro n
    induction n with
    | zero => simp [orb, expMap]
    | succ n ih =>
      unfold orb at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      exact hstep n
  -- the sharper bound on the fixed point
  have hlog10 : 1 ≤ Real.log (k 0) := by
    rw [Real.le_log_iff_exp_le (hkpos 0)]
    linarith [Real.exp_one_lt_d9, hk 0]
  have hw6 : ∀ n, ‖w u n‖ ≤ 1 / 6 := by
    intro n
    simp only [hw]
    rw [norm_div, hcn, div_le_iff₀ (by have := hkpos n; positivity)]
    have h1 : ‖(t n : ℂ) + u n‖ ≤ k n := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht0 n)]
      have h2 := (u.norm_coe_le_norm n).trans hu
      have h3 : t n = Real.log (k (n + 1)) - Real.log (k 0) := by
        simp only [ht]
        rw [Real.log_div (hkpos _).ne' (hkpos _).ne']
      linarith [hlog n]
    nlinarith [hkpos n]
  have hlq : ∀ n, ‖Complex.log (1 + w u n)‖ ≤ 1 / 4 := by
    intro n
    have h1 := Complex.norm_log_one_add_le (z := w u n) (by linarith [hw6 n])
    have h2 : (1 - ‖w u n‖)⁻¹ ≤ 6 / 5 := by
      rw [inv_le_comm₀ (by linarith [hw6 n]) (by norm_num)]
      linarith [hw6 n]
    have h3 : ‖w u n‖ ^ 2 ≤ 1 / 36 := by nlinarith [hw6 n, norm_nonneg (w u n)]
    have h4 : ‖w u n‖ ^ 2 * (1 - ‖w u n‖)⁻¹ ≤ 1 / 36 * (6 / 5) :=
      mul_le_mul h3 h2 (inv_nonneg.2 (by linarith [hw6 n])) (by norm_num)
    linarith [hw6 n]
  intro n
  rw [horb]
  have e : s n - 2 * Real.pi * Complex.I * (k n : ℂ) - (Real.log (k (n + 1) / k 0) : ℝ) = u n := by
    simp only [hs, hc, ht]; ring
  have h1 : u n = Complex.log (1 + w u (n + 1)) - Complex.log (1 + w u 0) := by
    rw [← hGv u hu n]
    exact congrArg (fun v : ℕ →ᵇ ℂ => v n) hfix.symm
  rw [e, h1]
  refine (norm_sub_le _ _).trans ?_
  linarith [hlq (n + 1), hlq 0]

/-- The same map, with a simpler bound. -/
theorem exists_orbit_near (k : ℕ → ℕ) (h10 : 10 ≤ k 0) (hmin : ∀ n, k 0 ≤ k n)
    (hlog : ∀ n, Real.log (k (n + 1)) ≤ k n) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ n : ℕ,
      ‖orb lam (n + 1) - 2 * Real.pi * Complex.I * (k n : ℂ)‖ ≤ Real.log (k (n + 1)) + 1 := by
  obtain ⟨lam, h0, h⟩ := exists_orbit_near_half k h10 hmin hlog
  refine ⟨lam, h0, fun n => ?_⟩
  have hk : ∀ n, (10 : ℝ) ≤ k n := fun n => by exact_mod_cast h10.trans (hmin n)
  have h1 : 0 ≤ Real.log (k (n + 1) / k 0) :=
    Real.log_nonneg (by
      rw [le_div_iff₀ (by linarith [hk 0]), one_mul]; exact_mod_cast hmin (n + 1))
  have h2 : Real.log (k (n + 1) / k 0) ≤ Real.log (k (n + 1)) := by
    rw [Real.log_div (by linarith [hk (n + 1)]) (by linarith [hk 0])]
    linarith [Real.log_nonneg (by linarith [hk 0] : (1 : ℝ) ≤ k 0)]
  have e : orb lam (n + 1) - 2 * Real.pi * Complex.I * (k n : ℂ) =
      (orb lam (n + 1) - 2 * Real.pi * Complex.I * (k n : ℂ) -
        (Real.log (k (n + 1) / k 0) : ℝ)) + (Real.log (k (n + 1) / k 0) : ℝ) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
  linarith [h n]

end ExpEscape
