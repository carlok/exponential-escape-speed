import Solutions.ExpEscape_Univalent

/-! Two facts about an escaping map `f`, off the singular orbit: iterates of `f` do not converge to
the identity near a point, and a forward invariant set with density point `z` fills a disc about
every point that `z` is pulled back from. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- Arzelà–Ascoli for a bounded equi-Lipschitz sequence, as a statement about consecutive terms
of a subsequence. -/
theorem exists_subseq_close {K : Set ℂ} (hK : IsCompact K) (g : ℕ → ℂ → ℂ) {A B : ℝ}
    (hb : ∀ k, ∀ u ∈ K, ‖g k u‖ ≤ B) (hl : ∀ k, ∀ u ∈ K, ∀ v ∈ K, ‖g k u - g k v‖ ≤ A * ‖u - v‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ u ∈ K,
      ‖g (φ (k + 1)) u - g (φ k) u‖ ≤ η := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hlip : ∀ k, LipschitzWith A.toNNReal (fun u : K => g k u) := fun k =>
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact (hl k u u.2 v v.2).trans (by gcongr; exact Real.le_coe_toNNReal A)
  set G : ℕ → BoundedContinuousFunction K ℂ := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun u : K => g k u, (hlip k).continuous⟩ with hG
  have hcomp : IsCompact (closure (range G)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 B) (isCompact_closedBall 0 B)
      (range G) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.2 (hb k x x.2)
    · refine (LipschitzWith.uniformEquicontinuous _ A.toNNReal ?_).equicontinuous
      rintro ⟨_, k, rfl⟩
      exact hlip k
  obtain ⟨g₀, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (fun k => subset_closure (mem_range_self k) : ∀ k, G k ∈ closure (range G))
  refine ⟨φ, hφ, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq η hη
  filter_upwards [eventually_ge_atTop N] with k hk u hu
  have h1 := hN (k + 1) (by omega) k hk
  have h2 := (BoundedContinuousFunction.dist_coe_le_dist (f := G (φ (k + 1))) (g := G (φ k))
    ⟨u, hu⟩).trans h1.le
  rwa [dist_eq_norm] at h2

/-- The maps `F j` converge to the identity uniformly near `a`. -/
def NearId (F : ℕ → ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ u ∈ ball a ε, ‖F j u - u‖ ≤ η

theorem lipschitz_of_deriv {g : ℂ → ℂ} {s U : Set ℂ} (hU : IsOpen U) (hsU : s ⊆ U)
    (hg : DifferentiableOn ℂ g U) (hs : Convex ℝ s) {A : ℝ} (hA : ∀ u ∈ s, ‖deriv g u‖ ≤ A)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : ‖g x - g y‖ ≤ A * ‖x - y‖ :=
  hs.norm_image_sub_le_of_norm_deriv_le
    (fun _ hu => hg.differentiableAt (hU.mem_nhds (hsU hu))) hA hy hx

/-- Convergence of iterates to the identity spreads over discs that the singular orbit avoids. -/
theorem nearId_step {lam : ℂ} {p : ℕ → ℕ} {a b : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : ∀ n, orb lam n ∉ ball a R) (ha : NearId (fun j => (expMap lam)^[p j]) a)
    (hb : b ∈ ball a (R / 32)) : NearId (fun j => (expMap lam)^[p j]) b := by
  obtain ⟨ε, hε, hF⟩ := ha
  rw [mem_ball_iff_norm] at hb
  refine ⟨R / 4000, by exact div_pos hR Nat.ofNat_pos, fun η hη => ?_⟩
  set ε₁ := min (ε / 2) (R / 64) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁ε : ε₁ ≤ ε / 2 := min_le_left _ _
  have hε₁R : ε₁ ≤ R / 64 := min_le_right _ _
  set η₂ := min η (R / 4000) with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := small_of_small (a := a) (ε := ε₁) (T := R / 16) (S := R / 8)
    (M := 7 * R) hε₁0 (by linarith only [hε₁0, hε₁R]) (by linarith only [hε₁0, hε₁R]) hη₂0
  filter_upwards [hF (ε / 4) (by positivity), hF (R / 64) (by positivity),
    hF (δ / 24) (div_pos hδ Nat.ofNat_pos)] with j h1 h2 h3
  set F := (expMap lam)^[p j] with hFdef
  have hFd : Differentiable ℂ F := differentiable_iterate lam (p j)
  have haa : a ∈ ball a ε := mem_ball_self hε
  have ha1 : ‖F a - a‖ ≤ R / 64 := h2 a haa
  have haj : F a ∈ ball a R := mem_ball_iff_norm.2 (by linarith only [hε₁0, hε₁R, ha1])
  obtain ⟨h, hh, hha, hhu⟩ := exists_branch hdisj (p j) haj (rfl : F a = F a)
  obtain ⟨hinj, hprod⟩ := branch_props hFd hh hhu
  -- the derivative of `F` at `a` is close to `1`
  have hFa : ‖deriv F a - 1‖ ≤ 1 / 2 := by
    have h4 : deriv (fun u => F u - u) a = deriv F a - 1 :=
      ((hFd a).hasDerivAt.fun_sub (hasDerivAt_id' a)).deriv
    rw [← h4]
    have h5 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := a) (R := ε / 2)
      (C := ε / 4) (f := fun u => F u - u) (by positivity)
      ((hFd.sub differentiable_id).diffContOnCl) (fun u hu => h1 u (by
        rw [mem_sphere_iff_norm] at hu
        rw [mem_ball_iff_norm]; linarith only [hε₁0, hε₁ε, hu]))
    refine h5.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hd1 := hprod (F a) haj
  rw [hha] at hd1
  set d := ‖deriv h (F a)‖ with hd
  have hd2 : ‖deriv F a‖ * d = 1 := by rw [hd, ← norm_mul, hd1, norm_one]
  have hFa1 : ‖deriv F a‖ ≤ 3 / 2 := by
    have := norm_add_le (deriv F a - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith only [hFa, this]
  have hFa2 : 1 / 2 ≤ ‖deriv F a‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - deriv F a)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith only [hFa, this]
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdu : d ≤ 2 := by nlinarith only [hd2, hFa2, hd0]
  have hdl : 1 / 2 ≤ d := by nlinarith only [hd2, hFa1, hd0]
  -- Koebe's theorems about `F a`
  have hsub : ball (F a) (R / 2) ⊆ ball a R := by
    intro u hu
    rw [mem_ball_iff_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u (F a) a
    linarith only [hε₁0, hε₁R, ha1, hu, this]
  have hne : deriv h (F a) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd1; exact zero_ne_one hd1
  obtain ⟨hK1, hK2⟩ := koebe_disc (by exact div_pos hR Nat.ofNat_pos : 0 < R / 2) (hh.mono hsub) (hinj.mono hsub) hne
  rw [hha] at hK2
  have hmem8 : ∀ u ∈ closedBall a (R / 8), u ∈ closedBall (F a) (R / 2 / 2) := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u a (F a)
    rw [norm_sub_rev a (F a)] at this
    linarith only [hε₁0, hε₁R, ha1, hu, this]
  have hsub8 : closedBall a (R / 8) ⊆ ball a R := closedBall_subset_ball (by linarith only [hε₁0, hε₁R])
  have hlip : ∀ x ∈ closedBall a (R / 8), ∀ y ∈ closedBall a (R / 8),
      ‖h x - h y‖ ≤ 24 * ‖x - y‖ := fun x hx y hy =>
    lipschitz_of_deriv isOpen_ball hsub8 hh (convex_closedBall a _)
      (fun u hu => ((hK1 u (hmem8 u hu)).2).trans (by linarith only [hdu])) hx hy
  have hFa8 : F a ∈ closedBall a (R / 8) := mem_closedBall_iff_norm.2 (by linarith only [hε₁0, hε₁R, ha1])
  -- `h - id` is bounded on the disc of radius `R / 8` and small near `a`
  have hEs : ∀ u ∈ closedBall a (R / 16), ‖h u - u‖ ≤ η₂ := by
    refine hsmall (fun u => h u - u) ((hh.mono (ball_subset_ball (by linarith only [hε₁0, hε₁R]))).sub
      differentiableOn_id) (fun u hu => ?_) (fun v hv => ?_)
    · have hu8 := ball_subset_closedBall hu
      have h4 := hlip u hu8 (F a) hFa8
      rw [hha] at h4
      rw [mem_ball_iff_norm] at hu
      have h5 := norm_sub_le_norm_sub_add_norm_sub (h u) a u
      have h6 := norm_sub_le_norm_sub_add_norm_sub u a (F a)
      rw [norm_sub_rev a (F a)] at h6
      rw [norm_sub_rev a u] at h5
      linarith only [hε₁0, hε₁R, ha1, hu, h4, h5, h6]
    · rw [mem_closedBall_iff_norm] at hv
      have hvε : v ∈ ball a ε := mem_ball_iff_norm.2 (by linarith only [hε₁0, hε₁ε, hv])
      have hFv := h2 v hvε
      have hFv8 : F v ∈ closedBall a (R / 8) := by
        rw [mem_closedBall_iff_norm]
        have := norm_sub_le_norm_sub_add_norm_sub (F v) v a
        linarith only [hε₁0, hε₁R, hv, hFv, this]
      have hv8 : v ∈ closedBall a (R / 8) := mem_closedBall_iff_norm.2 (by linarith only [hε₁0, hε₁R, hv])
      obtain ⟨u, hu, huv⟩ := hK2 (show v ∈ ball a (R / 2 * d / 4) from
        mem_ball_iff_norm.2 (by nlinarith only [hε₁0, hε₁R, hv, hR, hdl]))
      have hhF : h (F v) = v := by
        rw [← huv, show F (h u) = u from hhu u (hsub hu)]
      have h4 := hlip v hv8 (F v) hFv8
      rw [hhF, norm_sub_rev v (F v)] at h4
      have h5 := h3 v hvε
      linarith only [h4, h5]
  -- Koebe's quarter theorem about `b`
  have hsubb : ball b (R / 32) ⊆ closedBall a (R / 16) := by
    intro u hu
    rw [mem_ball_iff_norm] at hu
    rw [mem_closedBall_iff_norm]
    have := norm_sub_le_norm_sub_add_norm_sub u b a
    linarith only [hb, hu, this]
  have h16 : closedBall a (R / 16) ⊆ ball a R := closedBall_subset_ball (by linarith only [hε₁0, hε₁R])
  have hbmem : b ∈ closedBall a (R / 16) := mem_closedBall_iff_norm.2 (by linarith only [hb, hε₁0, hε₁R])
  have hb1 := (hK1 b (hmem8 b (closedBall_subset_closedBall (by linarith only [hε₁0, hε₁R]) hbmem))).1
  have hbne : deriv h b ≠ 0 := by
    rw [← norm_pos_iff]
    have : 0 < 4 / 27 * d := by linarith only [hdl]
    exact this.trans_le hb1
  obtain ⟨-, hK3⟩ := koebe_disc (by positivity : 0 < R / 32) (hh.mono (hsubb.trans h16))
    (hinj.mono (hsubb.trans h16)) hbne
  intro v hv
  rw [mem_ball_iff_norm] at hv
  have h7 := hEs b hbmem
  have h8 : η₂ ≤ R / 4000 := min_le_right _ _
  obtain ⟨u, hu, huv⟩ := hK3 (show v ∈ ball (h b) (R / 32 * ‖deriv h b‖ / 4) from by
    rw [mem_ball_iff_norm]
    have h9 := norm_sub_le_norm_sub_add_norm_sub v b (h b)
    rw [norm_sub_rev b (h b)] at h9
    have h10 : 2 / 27 ≤ ‖deriv h b‖ := by linarith only [hdl, hb1]
    have h11 : R / 32 * (2 / 27) ≤ R / 32 * ‖deriv h b‖ := by gcongr
    linarith only [hη₂0, hv, h7, h8, h9, h11])
  have h12 : F v = u := by rw [← huv]; exact hhu u (h16 (hsubb hu))
  change ‖F v - v‖ ≤ η
  rw [h12, ← huv, norm_sub_rev]
  exact (hEs u (hsubb hu)).trans (min_le_left _ _)

theorem isPreconnected_compl_orb (lam : ℂ) : IsPreconnected (range (orb lam))ᶜ :=
  ((countable_range (orb lam)).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

theorem iterate_add_period (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    (expMap lam)^[n] (w + 2 * Real.pi * Complex.I) = (expMap lam)^[n] w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  rw [expMap, expMap, Complex.exp_periodic w]

/-- Iterates cannot converge to the identity near a point off the singular orbit: the convergence
would spread to two points that differ by `2πi`. -/
theorem not_nearId {lam : ℂ} (hcl : IsClosed (range (orb lam))) {p : ℕ → ℕ} (hp : ∀ j, 1 ≤ p j)
    {a : ℂ} (ha : a ∉ range (orb lam)) : ¬ NearId (fun j => (expMap lam)^[p j]) a := by
  intro hid
  have hall : ∀ b ∈ (range (orb lam))ᶜ, NearId (fun j => (expMap lam)^[p j]) b := by
    intro b hb
    refine (isPreconnected_compl_orb lam).induction₂' (fun x y =>
      NearId (fun j => (expMap lam)^[p j]) x → NearId (fun j => (expMap lam)^[p j]) y)
      (fun x hx => ?_) (fun x y z _ _ _ h1 h2 h => h2 (h1 h)) ha hb hid
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hx
    refine mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (ball_mem_nhds x (show 0 < R / 64 by positivity)) fun y hy => ?_)
    rw [mem_ball_iff_norm] at hy
    refine ⟨fun h => nearId_step hR (fun n hn => hball hn ⟨n, rfl⟩) h
      (mem_ball_iff_norm.2 (by linarith only [hR, hy])), fun h => nearId_step (R := R / 2) (by positivity)
      (fun n hn => hball ?_ ⟨n, rfl⟩) h (mem_ball_iff_norm.2 (by rw [norm_sub_rev]; linarith only [hy]))⟩
    rw [mem_ball_iff_norm] at hn ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (orb lam n) y x
    linarith only [hR, hy, hn, this]
  obtain ⟨w, hw⟩ : ((range (orb lam)) ∪
      (fun z : ℂ => z + 2 * Real.pi * Complex.I) ⁻¹' range (orb lam))ᶜ.Nonempty := by
    refine (Set.Countable.dense_compl ℝ ?_).nonempty
    exact (countable_range _).union ((countable_range _).preimage (add_left_injective _))
  rw [mem_compl_iff, mem_union, not_or] at hw
  obtain ⟨ε₁, hε₁, h1⟩ := hall w hw.1
  obtain ⟨ε₂, hε₂, h2⟩ := hall _ hw.2
  obtain ⟨j, h3, h4⟩ := ((h1 1 one_pos).and (h2 1 one_pos)).exists
  have h5 := h3 w (mem_ball_self hε₁)
  have h6 := h4 _ (mem_ball_self hε₂)
  simp only [iterate_add_period lam (hp j)] at h6
  have h7 := norm_sub_le_norm_sub_add_norm_sub (w + 2 * Real.pi * Complex.I)
    ((expMap lam)^[p j] w) w
  rw [norm_sub_rev] at h6
  have h8 : ‖w + 2 * Real.pi * Complex.I - w‖ = 2 * Real.pi := by
    rw [add_sub_cancel_left]; simp [abs_of_pos Real.pi_pos]
  have := Real.pi_gt_three
  linarith only [h5, h6, h7, h8, this]

/-- Moving the end point of an inverse branch inside a disc that the singular orbit avoids. -/
theorem branch_step {lam : ℂ} {a b v : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : ∀ n, orb lam n ∉ ball a R) (hb : b ∈ closedBall a (R / 2)) {m : ℕ}
    (hv : (expMap lam)^[m] v = a) : ∃ v' : ℂ, (expMap lam)^[m] v' = b ∧
      ‖v' - v‖ * ‖deriv ((expMap lam)^[m]) v‖ ≤ 6 * R ∧
      ‖deriv ((expMap lam)^[m]) v‖ ≤ 12 * ‖deriv ((expMap lam)^[m]) v'‖ ∧
      4 * ‖deriv ((expMap lam)^[m]) v'‖ ≤ 27 * ‖deriv ((expMap lam)^[m]) v‖ := by
  have haa : a ∈ ball a R := mem_ball_self hR
  obtain ⟨g, hg, hga, hgu⟩ := exists_branch hdisj m haa hv
  obtain ⟨hinj, hprod⟩ := branch_props (differentiable_iterate lam m) hg hgu
  have hsub : closedBall a (R / 2) ⊆ ball a R := closedBall_subset_ball (half_lt_self hR)
  have h1 := hprod a haa
  have h2 := hprod b (hsub hb)
  have hne : deriv g a ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  obtain ⟨hK, -⟩ := koebe_disc hR hg hinj hne
  have h3 : ‖deriv ((expMap lam)^[m]) v‖ * ‖deriv g a‖ = 1 := by
    rw [← hga, ← norm_mul, h1, norm_one]
  have h4 : ‖deriv ((expMap lam)^[m]) (g b)‖ * ‖deriv g b‖ = 1 := by
    rw [← norm_mul, h2, norm_one]
  have h5 : ‖g b - g a‖ ≤ 12 * ‖deriv g a‖ * ‖b - a‖ :=
    (convex_closedBall a (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => hg.differentiableAt (isOpen_ball.mem_nhds (hsub hu))) (fun u hu => (hK u hu).2)
      (mem_closedBall_self (by positivity)) hb
  obtain ⟨h6, h7⟩ := hK b hb
  have hb' := hsub hb
  rw [mem_closedBall_iff_norm] at hb
  set x := ‖deriv ((expMap lam)^[m]) v‖
  set y := ‖deriv ((expMap lam)^[m]) (g b)‖
  set s := ‖deriv g a‖
  set t := ‖deriv g b‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  refine ⟨g b, hgu b hb', ?_, ?_, ?_⟩
  · calc ‖g b - v‖ * x ≤ 12 * s * ‖b - a‖ * x := by rw [hga] at h5; gcongr
      _ = 12 * ‖b - a‖ * (x * s) := by ring
      _ ≤ 6 * R := by rw [h3]; linarith only [hb]
  · calc x = x * (y * t) := by rw [h4, mul_one]
      _ ≤ x * (y * (12 * s)) := by gcongr
      _ = 12 * y * (x * s) := by ring
      _ = 12 * y := by rw [h3, mul_one]
  · calc 4 * y = 27 * (y * (4 / 27 * s)) * x := by linear_combination (-4 * y) * h3
      _ ≤ 27 * (y * t) * x := by gcongr
      _ = 27 * x := by rw [h4, mul_one]

/-- The points `v k` are preimages of `w` under `f^(m k)` that tend to `z` at the rate at which
the derivatives grow. -/
def Pulls (lam z : ℂ) (m : ℕ → ℕ) (w : ℂ) : Prop :=
  ∃ (v : ℕ → ℂ) (C : ℝ), (∀ᶠ k in atTop, (expMap lam)^[m k] (v k) = w ∧
      ‖v k - z‖ * ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ C) ∧
    Tendsto (fun k => ‖deriv ((expMap lam)^[m k]) (v k)‖) atTop atTop

/-- `Pulls` for a sequence of end points `a k` near `b` gives `Pulls` at `b`. -/
theorem pulls_of_seq {lam z b : ℂ} {m : ℕ → ℕ} {R : ℝ} (hR : 0 < R) (a v : ℕ → ℂ) (C : ℝ)
    (h1 : ∀ᶠ k in atTop, (expMap lam)^[m k] (v k) = a k ∧
      ‖v k - z‖ * ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ C ∧ (∀ n, orb lam n ∉ ball (a k) R) ∧
      b ∈ closedBall (a k) (R / 2))
    (h2 : Tendsto (fun k => ‖deriv ((expMap lam)^[m k]) (v k)‖) atTop atTop) :
    Pulls lam z m b := by
  have hex : ∀ k, ∃ v' : ℂ, ((expMap lam)^[m k] (v k) = a k ∧
      ‖v k - z‖ * ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ C ∧ (∀ n, orb lam n ∉ ball (a k) R) ∧
      b ∈ closedBall (a k) (R / 2)) → (expMap lam)^[m k] v' = b ∧
      ‖v' - v k‖ * ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ 6 * R ∧
      ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ 12 * ‖deriv ((expMap lam)^[m k]) v'‖ ∧
      4 * ‖deriv ((expMap lam)^[m k]) v'‖ ≤ 27 * ‖deriv ((expMap lam)^[m k]) (v k)‖ := by
    intro k
    by_cases h : (expMap lam)^[m k] (v k) = a k ∧
      ‖v k - z‖ * ‖deriv ((expMap lam)^[m k]) (v k)‖ ≤ C ∧ (∀ n, orb lam n ∉ ball (a k) R) ∧
      b ∈ closedBall (a k) (R / 2)
    · obtain ⟨v', hv'⟩ := branch_step hR h.2.2.1 h.2.2.2 h.1
      exact ⟨v', fun _ => hv'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v' hv' using hex
  refine ⟨v', 27 / 4 * (6 * R + C), ?_, ?_⟩
  · filter_upwards [h1] with k hk
    obtain ⟨h3, h4, h5, h6⟩ := hv' k hk
    refine ⟨h3, ?_⟩
    have h7 := norm_sub_le_norm_sub_add_norm_sub (v' k) (v k) z
    have h8 := norm_nonneg (deriv ((expMap lam)^[m k]) (v k))
    have h9 := norm_nonneg (v' k - z)
    calc ‖v' k - z‖ * ‖deriv ((expMap lam)^[m k]) (v' k)‖
        ≤ ‖v' k - z‖ * (27 / 4 * ‖deriv ((expMap lam)^[m k]) (v k)‖) := by
          gcongr; linarith only [h6]
      _ ≤ (‖v' k - v k‖ + ‖v k - z‖) * (27 / 4 * ‖deriv ((expMap lam)^[m k]) (v k)‖) := by
          gcongr
      _ ≤ 27 / 4 * (6 * R + C) := by linarith only [hk.2.1, h4]
  · refine tendsto_atTop_mono' _ ?_ (h2.atTop_div_const (show (0 : ℝ) < 12 by norm_num))
    filter_upwards [h1] with k hk
    have := (hv' k hk).2.2.1
    linarith only [this]

/-- `Pulls` spreads over the complement of the singular orbit. -/
theorem pulls_all {lam z : ℂ} {m : ℕ → ℕ} (hcl : IsClosed (range (orb lam)))
    (hconn : IsPreconnected (range (orb lam))ᶜ) {a : ℂ} (ha : a ∉ range (orb lam))
    (h : Pulls lam z m a) : ∀ b ∉ range (orb lam), Pulls lam z m b := by
  intro b hb
  have key : ∀ (x y : ℂ) (R : ℝ), 0 < R → (∀ n, orb lam n ∉ ball x R) → ‖y - x‖ ≤ R / 2 →
      Pulls lam z m x → Pulls lam z m y := by
    intro x y R hR hd hy ⟨v, C, h1, h2⟩
    refine pulls_of_seq hR (fun _ => x) v C ?_ h2
    filter_upwards [h1] with k hk
    exact ⟨hk.1, hk.2, hd, mem_closedBall_iff_norm.2 hy⟩
  refine hconn.induction₂' (fun x y => Pulls lam z m x → Pulls lam z m y)
    (fun x hx => ?_) (fun x y z _ _ _ h1 h2 h => h2 (h1 h)) ha hb h
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hx
  refine mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (ball_mem_nhds x (show 0 < R / 4 by positivity)) fun y hy => ?_)
  rw [mem_ball_iff_norm] at hy
  refine ⟨key x y R hR (fun n hn => hball hn ⟨n, rfl⟩) (by linarith only [hR, hy]),
    key y x (R / 2) (by positivity) (fun n hn => hball ?_ ⟨n, rfl⟩)
      (by rw [norm_sub_rev]; linarith only [hy])⟩
  rw [mem_ball_iff_norm] at hn ⊢
  have := norm_sub_le_norm_sub_add_norm_sub (orb lam n) y x
  linarith only [hR, hy, hn, this]

/-- A holomorphic map with `‖F'‖ ≤ A` on `T` increases area by a factor of at most `A ^ 2`. -/
theorem volume_image_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {T : Set ℂ} (hT : MeasurableSet T)
    {A : ℝ} (hA : ∀ y ∈ T, ‖deriv F y‖ ≤ A) :
    volume (F '' T) ≤ ENNReal.ofReal (A ^ 2) * volume T := by
  set F' : ℂ → ℂ →L[ℝ] ℂ := fun y =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv F y)).restrictScalars ℝ with hF'
  have h1 : ∀ y ∈ T, HasFDerivWithinAt F (F' y) T y := fun y _ =>
    ((hF y).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ y, (F' y).det = ‖deriv F y‖ ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rw [ContinuousLinearMap.det]
    congr 1
    ext x
    simp [hF', mul_comm]
  calc volume (F '' T) ≤ ∫⁻ y in T, ENNReal.ofReal |(F' y).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hT h1
    _ ≤ ∫⁻ _ in T, ENNReal.ofReal (A ^ 2) := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        rw [hdet, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (by gcongr; exact hA y hy)
    _ = ENNReal.ofReal (A ^ 2) * volume T := by rw [setLIntegral_const]

/-- A forward invariant set with density point `z` fills a disc about every point that `z` is
pulled back from. -/
theorem null_of_pulls {lam z w : ℂ} {m : ℕ → ℕ} {X : Set ℂ} (hX : MeasurableSet X)
    (hfX : ∀ x ∈ X, expMap lam x ∈ X)
    (hz : Tendsto (fun r => volume (Xᶜ ∩ closedBall z r) / volume (closedBall z r)) (𝓝[>] 0)
      (𝓝 0)) {R : ℝ} (hR : 0 < R) (hdisj : ∀ n, orb lam n ∉ ball w R) (hw : Pulls lam z m w) :
    volume (Xᶜ ∩ closedBall w (R / 2)) = 0 := by
  obtain ⟨v, C, h1, h2⟩ := hw
  have hit : ∀ (n : ℕ), ∀ x ∈ X, (expMap lam)^[n] x ∈ X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (hfX x hx)
  set C' := |C| + 6 * R with hC'
  have hC'0 : 0 < C' := add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos Nat.ofNat_pos hR)
  set d : ℕ → ℝ := fun k => ‖deriv ((expMap lam)^[m k]) (v k)‖ with hd
  have hρ : Tendsto (fun k => C' / d k) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h2.const_div_atTop C', ?_⟩
    filter_upwards [h2.eventually_gt_atTop 0] with k hk
    exact div_pos hC'0 hk
  set K : ℝ≥0∞ := ENNReal.ofReal ((27 / 4 * C') ^ 2) * NNReal.pi with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hlim := ENNReal.Tendsto.const_mul (hz.comp hρ) (Or.inr hKtop)
  rw [mul_zero] at hlim
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [h1, h2.eventually_gt_atTop 0] with k hk hdk
  set F := (expMap lam)^[m k] with hF
  have hFd : Differentiable ℂ F := differentiable_iterate lam (m k)
  set ρ := C' / d k with hρdef
  have hρ0 : 0 < ρ := div_pos hC'0 hdk
  set T := Xᶜ ∩ closedBall z ρ ∩ {y | ‖deriv F y‖ ≤ 27 / 4 * d k} with hT
  have hcont : Continuous fun y => ‖deriv F y‖ := (hFd.contDiff.continuous_deriv le_top).norm
  have hTm : MeasurableSet T := (hX.compl.inter measurableSet_closedBall).inter
    (isClosed_le hcont continuous_const).measurableSet
  have hsub : Xᶜ ∩ closedBall w (R / 2) ⊆ F '' T := by
    rintro u ⟨huX, hu⟩
    obtain ⟨y, hy, h3, h4, h5⟩ := branch_step hR hdisj hu hk.1
    refine ⟨y, ⟨⟨fun hyX => huX (hy ▸ hit (m k) y hyX), ?_⟩, ?_⟩, hy⟩
    · rw [mem_closedBall_iff_norm, hρdef, le_div_iff₀ hdk]
      have h6 := norm_sub_le_norm_sub_add_norm_sub y (v k) z
      calc ‖y - z‖ * d k ≤ (‖y - v k‖ + ‖v k - z‖) * d k := by gcongr
        _ = ‖y - v k‖ * d k + ‖v k - z‖ * d k := by ring
        _ ≤ 6 * R + C := add_le_add h3 hk.2
        _ ≤ C' := by rw [hC']; linarith only [le_abs_self C]
    · change ‖deriv F y‖ ≤ 27 / 4 * d k
      linarith only [h5]
  have hvol : volume (closedBall z ρ) = ENNReal.ofReal (ρ ^ 2) * NNReal.pi := by
    rw [Complex.volume_closedBall, ENNReal.ofReal_pow hρ0.le]
  have hv0 : volume (closedBall z ρ) ≠ 0 := (measure_closedBall_pos volume z hρ0).ne'
  have hvt : volume (closedBall z ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  calc volume (Xᶜ ∩ closedBall w (R / 2)) ≤ volume (F '' T) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((27 / 4 * d k) ^ 2) * volume T := volume_image_le hFd hTm fun y hy => hy.2
    _ ≤ ENNReal.ofReal ((27 / 4 * d k) ^ 2) * volume (Xᶜ ∩ closedBall z ρ) := by
        gcongr; exact inter_subset_left
    _ = ENNReal.ofReal ((27 / 4 * d k) ^ 2) * (volume (closedBall z ρ) *
          (volume (Xᶜ ∩ closedBall z ρ) / volume (closedBall z ρ))) := by
        rw [ENNReal.mul_div_cancel hv0 hvt]
    _ = K * (volume (Xᶜ ∩ closedBall z ρ) / volume (closedBall z ρ)) := by
        have h7 : (27 / 4 * d k) ^ 2 * ρ ^ 2 = (27 / 4 * C') ^ 2 := by
          rw [hρdef]; field_simp
        rw [← mul_assoc]
        congr 1
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h7]

end ExpEscape
