import Definitions.Def_ExpEscape
import Solutions.ExpEscape_Koebe

/-! Inverse branches of the iterates on discs that the singular orbit avoids, Koebe's theorems on
an arbitrary disc, and a three circles bound. -/

open MeasureTheory Filter Topology Set Metric

namespace ExpEscape

theorem differentiable_expMap (lam : ℂ) : Differentiable ℂ (expMap lam) := by
  unfold expMap; fun_prop

theorem differentiable_iterate (lam : ℂ) (n : ℕ) : Differentiable ℂ ((expMap lam)^[n]) :=
  (differentiable_expMap lam).iterate n

/-- A nowhere vanishing holomorphic function on a disc factors through `expMap lam`, with a
prescribed value at one point. -/
theorem exists_log_branch {lam : ℂ} {c : ℂ} {R : ℝ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball c R)) (hne : ∀ u ∈ ball c R, φ u ≠ 0) {a v : ℂ}
    (ha : a ∈ ball c R) (hv : expMap lam v = φ a) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c R) ∧ L a = v ∧
      ∀ u ∈ ball c R, expMap lam (L u) = φ u := by
  have h1 : DifferentiableOn ℂ (fun u => deriv φ u / φ u) (ball c R) :=
    (hφ.deriv isOpen_ball).div hφ hne
  obtain ⟨L, hLa, hL⟩ := h1.isExactOn_ball.with_val_at a v
  refine ⟨L, fun u hu => (hL u hu).differentiableAt.differentiableWithinAt, hLa, fun u hu => ?_⟩
  have hder : ∀ w ∈ ball c R, HasDerivAt (fun w => φ w * Complex.exp (-L w)) 0 w := by
    intro w hw
    have h2 := ((hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).mul (hL w hw).neg.cexp
    refine h2.congr_deriv ?_
    have h0 := hne w hw
    field_simp
    ring
  have h3 : φ u * Complex.exp (-L u) = φ a * Complex.exp (-L a) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hder w hw).deriv) hu ha
  rw [hLa, ← hv, expMap, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    mul_one] at h3
  rw [expMap, ← h3, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- On a disc that the singular orbit avoids, every iterate has a holomorphic inverse branch with
a prescribed value at one point. -/
theorem exists_branch {lam : ℂ} {c : ℂ} {R : ℝ}
    (hdisj : ∀ n, orb lam n ∉ ball c R) (m : ℕ) : ∀ {a v : ℂ}, a ∈ ball c R →
    (expMap lam)^[m] v = a → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧ g a = v ∧
      ∀ u ∈ ball c R, (expMap lam)^[m] (g u) = u := by
  induction m with
  | zero => intro a v _ hv; exact ⟨id, differentiableOn_id, by simpa using hv.symm, by simp⟩
  | succ m ih =>
    intro a v ha hv
    rw [Function.iterate_succ_apply] at hv
    obtain ⟨g, hg, hga, hgu⟩ := ih ha hv
    have hne : ∀ u ∈ ball c R, g u ≠ 0 := by
      intro u hu h0
      have := hgu u hu
      rw [h0] at this
      exact hdisj m (by rw [orb, this]; exact hu)
    obtain ⟨L, hL, hLa, hLu⟩ := exists_log_branch hg hne ha hga.symm
    exact ⟨L, hL, hLa, fun u hu => by rw [Function.iterate_succ_apply, hLu u hu, hgu u hu]⟩

/-- An inverse branch is injective, and its derivative is the inverse of the derivative. -/
theorem branch_props {F g : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (h : ∀ u ∈ ball c R, F (g u) = u) :
    InjOn g (ball c R) ∧ ∀ u ∈ ball c R, deriv F (g u) * deriv g u = 1 := by
  refine ⟨fun x hx y hy hxy => by rw [← h x hx, ← h y hy, hxy], fun u hu => ?_⟩
  have h1 := (hF (g u)).hasDerivAt.comp u (hg.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have h2 : HasDerivAt (F ∘ g) 1 u :=
    (hasDerivAt_id u).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun w hw => h w hw)
  exact h1.unique h2

/-- Koebe's theorems on an arbitrary disc, with constants for the concentric disc of half the
radius. -/
theorem koebe_disc {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hi : InjOn g (ball c R)) (hne : deriv g c ≠ 0) :
    (∀ u ∈ closedBall c (R / 2), 4 / 27 * ‖deriv g c‖ ≤ ‖deriv g u‖ ∧
      ‖deriv g u‖ ≤ 12 * ‖deriv g c‖) ∧
    ball (g c) (R * ‖deriv g c‖ / 4) ⊆ g '' ball c R := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd0 : 0 < ‖deriv g c‖ := norm_pos_iff.2 hne
  set F : ℂ → ℂ := fun x => (g (c + R * x) - g c) / (R * deriv g c) with hF
  have hmem : ∀ x ∈ ball (0 : ℂ) 1, c + R * x ∈ ball c R := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith only [hR, hx]
  have hder : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt F (deriv g (c + R * x) / deriv g c) x := by
    intro x hx
    have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt
    have h2 : HasDerivAt (fun x : ℂ => c + R * x) (R : ℂ) x := by
      simpa using ((hasDerivAt_id x).const_mul (R : ℂ)).const_add c
    have h3 := ((h1.comp x h2).sub_const (g c)).div_const (R * deriv g c)
    refine h3.congr_deriv ?_
    field_simp
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun x hx =>
    (hder x hx).differentiableAt.differentiableWithinAt
  have hFi : InjOn F (ball 0 1) := by
    intro x hx y hy hxy
    have h1 : g (c + R * x) = g (c + R * y) := by
      have := (div_left_inj' (mul_ne_zero hR' hne)).1 hxy
      exact sub_left_injective this
    have h2 := hi (hmem x hx) (hmem y hy) h1
    exact mul_left_cancel₀ hR' (add_left_cancel h2)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 : F 0 = 0 := by simp [hF]
  have hF1 : deriv F 0 = 1 := by rw [(hder 0 h00).deriv]; simp [hne]
  refine ⟨fun u hu => ?_, ?_⟩
  · set x : ℂ := (u - c) / R with hx
    have hxu : c + R * x = u := by rw [hx]; field_simp; ring
    have hxn : ‖x‖ ≤ 1 / 2 := by
      rw [hx, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
      rw [mem_closedBall_iff_norm] at hu
      linarith only [hu]
    clear_value x
    have hx1 : ‖x‖ < 1 := by linarith only [hxn]
    have hx0 := norm_nonneg x
    obtain ⟨h1, h2⟩ := OAI.StrictInverseFirstPower.derivative_distortion hFd hFi hF1 hx1
    rw [(hder x (mem_ball_zero_iff.2 hx1)).deriv, hxu, norm_div] at h1 h2
    have h3 : (4 / 27 : ℝ) ≤ (1 - ‖x‖) / (1 + ‖x‖) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 + ‖x‖) ^ 3 ≤ (3 / 2) ^ 3 := by gcongr; linarith only [hxn]
      linarith only [this, hxn]
    have h4 : (1 + ‖x‖) / (1 - ‖x‖) ^ 3 ≤ 12 := by
      rw [div_le_iff₀ (by apply pow_pos; linarith only [hx1])]
      have : (1 / 2 : ℝ) ^ 3 ≤ (1 - ‖x‖) ^ 3 := by gcongr; linarith only [hxn]
      linarith only [this, hxn]
    exact ⟨(le_div_iff₀ hd0).1 (h3.trans h1), (div_le_iff₀ hd0).1 (h2.trans h4)⟩
  · intro y hy
    have h1 := OAI.StrictInverseFirstPower.koebe_quarter hFd hFi hF0 hF1
    have h2 : (y - g c) / (R * deriv g c) ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        div_lt_iff₀ (by positivity)]
      rw [mem_ball_iff_norm] at hy
      linarith only [hy]
    obtain ⟨x, hx, hxy⟩ := h1 h2
    refine ⟨c + R * x, hmem x hx, ?_⟩
    exact sub_left_injective ((div_left_inj' (mul_ne_zero hR' hne)).1 hxy)

/-- A bounded holomorphic function on a disc that is small on a concentric disc is small on every
smaller concentric disc (Hadamard's three circles). -/
theorem small_of_small {a : ℂ} {ε T S M : ℝ} (hε : 0 < ε) (hεT : ε < T) (hTS : T < S)
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℂ → ℂ, DifferentiableOn ℂ E (ball a S) →
      (∀ u ∈ ball a S, ‖E u‖ ≤ M) → (∀ u ∈ closedBall a ε, ‖E u‖ ≤ δ) →
      ∀ u ∈ closedBall a T, ‖E u‖ ≤ η := by
  set S' := (T + S) / 2 with hS'
  have hT : 0 < T := hε.trans hεT
  have hTS' : T < S' := by rw [hS']; linarith only [hTS]
  have hS'S : S' < S := by rw [hS']; linarith only [hTS]
  have hS'0 : 0 < S' := hT.trans hTS'
  set l := Real.log ε with hl
  set r := Real.log S' with hr
  have hlr : l < r := Real.log_lt_log hε (hεT.trans hTS')
  set θ := (Real.log T - l) / (r - l) with hθ
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by linarith only [hlr])]
    linarith only [Real.log_lt_log hT hTS', hT, hTS']
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 < M' := zero_lt_one.trans_le hM'1
  refine ⟨min (min 1 η) ((η / M') ^ (1 / (1 - θ))), by positivity, fun E hE hM hs u hu => ?_⟩
  set δ := min (min 1 η) ((η / M') ^ (1 / (1 - θ))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  rcases le_or_gt ‖u - a‖ ε with h | h
  · exact (hs u (mem_closedBall_iff_norm.2 h)).trans hδη
  rw [mem_closedBall_iff_norm] at hu
  have hua : 0 < ‖u - a‖ := hε.trans h
  have hua0 : u - a ≠ 0 := norm_pos_iff.1 hua
  have hmap : ∀ w : ℂ, w.re ≤ r → a + Complex.exp w ∈ ball a S := by
    intro w hw
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp r := Real.exp_le_exp.2 hw
      _ = S' := Real.exp_log hS'0
      _ < S := hS'S
  have hdiff : ∀ w : ℂ, w.re ≤ r → DifferentiableAt ℂ (fun w => E (a + Complex.exp w)) w := by
    intro w hw
    have h1 := hE.differentiableAt (isOpen_ball.mem_nhds (hmap w hw))
    exact DifferentiableAt.comp w h1 (by fun_prop)
  have hz : Complex.log (u - a) ∈ Complex.HadamardThreeLines.verticalClosedStrip l r := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, Complex.log_re, mem_Icc]
    exact ⟨Real.log_le_log hε h.le, Real.log_le_log hua (hu.trans hTS'.le)⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun w => E (a + Complex.exp w)) (a := δ) (b := M') hlr hz ?_ ?_ ?_ ?_
  · rw [Complex.log_re] at key
    simp only [Complex.exp_log hua0, add_sub_cancel] at key
    set t := (Real.log ‖u - a‖ - l) / (r - l) with ht
    have htθ : t ≤ θ := by
      rw [ht, hθ]
      have := Real.log_le_log hua hu
      have h5 : 0 < r - l := by linarith only [hlr]
      gcongr
    have ht1 : t < 1 := htθ.trans_lt hθ1
    calc ‖E u‖ ≤ δ ^ (1 - t) * M' ^ t := key
      _ ≤ δ ^ (1 - θ) * M' ^ (1 : ℝ) := by
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith only [htθ]))
            (Real.rpow_le_rpow_of_exponent_le hM'1 ht1.le) (by positivity) (by positivity)
      _ ≤ ((η / M') ^ (1 / (1 - θ))) ^ (1 - θ) * M' := by
          rw [Real.rpow_one]
          have h6 : δ ≤ (η / M') ^ (1 / (1 - θ)) := min_le_right _ _
          have h7 : 0 ≤ 1 - θ := sub_nonneg.2 hθ1.le
          gcongr
      _ = η := by
          rw [← Real.rpow_mul ((div_pos hη hM'0).le), one_div, inv_mul_cancel₀ (by linarith only [hθ1]),
            Real.rpow_one]
          field_simp
  · refine ⟨fun w hw => (hdiff w ?_).differentiableWithinAt, fun w hw => ?_⟩
    · simp only [Complex.HadamardThreeLines.verticalStrip, mem_preimage, mem_Ioo] at hw
      exact hw.2.le
    · have h2 : closure (Complex.HadamardThreeLines.verticalStrip l r) ⊆ {w : ℂ | w.re ≤ r} := by
        apply closure_minimal _ (isClosed_le Complex.continuous_re continuous_const)
        intro w hw
        simp only [Complex.HadamardThreeLines.verticalStrip, mem_preimage, mem_Ioo] at hw
        exact hw.2.le
      exact (hdiff w (h2 hw)).continuousAt.continuousWithinAt
  · refine ⟨M', ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hw
    exact (hM _ (hmap w hw.2)).trans (le_max_left _ _)
  · intro w hw
    simp only [mem_preimage, mem_singleton_iff] at hw
    apply hs
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_exp, hw, hl, Real.exp_log hε]
  · intro w hw
    simp only [mem_preimage, mem_singleton_iff] at hw
    exact (hM _ (hmap w hw.le)).trans (le_max_left _ _)

end ExpEscape
