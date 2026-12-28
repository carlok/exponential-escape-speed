import Solutions.ExpEscape_Lemmas
import Solutions.ExpEscape_Pullback

/-! Lemma 5.4(ii): if almost every orbit visits a fixed compact set off the singular orbit
infinitely often, then the map is ergodic and almost every orbit visits every set of positive
measure infinitely often.

The proof differs from the one in the paper, which uses that repelling periodic points are dense and
that the map is topologically exact. Here both are replaced by one argument: if the derivatives of
`f^(m k)` at `z` stayed bounded along a sequence of returns to a point `ζ`, then iterates of `f`
would converge to the identity near `ζ`, hence near every point off the singular orbit, which
contradicts `f (w + 2πi) = f w`. -/

open MeasureTheory Filter Topology Set Metric

namespace ExpEscape

/-- Along a sequence of returns to a point off the singular orbit, the derivatives are unbounded. -/
theorem not_bounded_deriv {lam z ζ : ℂ} (hcl : IsClosed (range (orb lam)))
    (hζ : ζ ∉ range (orb lam)) {m : ℕ → ℕ} (hm : StrictMono m)
    (hlim : Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ)) {C : ℝ}
    (hC : ∀ k, ‖deriv ((expMap lam)^[m k]) z‖ ≤ C) : False := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ζ hζ
  have hdisj : ∀ n, orb lam n ∉ ball ζ R := fun n hn => hball hn ⟨n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (R / 8) (by positivity)
  set q : ℕ → ℕ := fun k => m (k + N) with hq
  have hqm : StrictMono q := fun a b hab => hm (by omega)
  set x : ℕ → ℂ := fun k => (expMap lam)^[q k] z with hx
  have hx8 : ∀ k, ‖x k - ζ‖ < R / 8 := fun k => by
    rw [← dist_eq_norm]; exact hN (k + N) (by omega)
  have hxR : ∀ k, x k ∈ ball ζ R := fun k => mem_ball_iff_norm.2 (by linarith [hx8 k])
  choose g hgd hgx hgu using fun k => exists_branch hdisj (q k) (hxR k) (rfl : (expMap lam)^[q k] z = x k)
  have hprops := fun k => branch_props (differentiable_iterate lam (q k)) (hgd k) (hgu k)
  set d : ℕ → ℝ := fun k => ‖deriv (g k) (x k)‖ with hd
  have hd1 : ∀ k, ‖deriv ((expMap lam)^[q k]) z‖ * d k = 1 := by
    intro k
    have h1 := (hprops k).2 (x k) (hxR k)
    rw [hgx k] at h1
    rw [hd, ← norm_mul, h1, norm_one]
  have hd0 : ∀ k, 0 ≤ d k := fun k => norm_nonneg _
  have hCd : ∀ k, 1 ≤ C * d k := fun k => by
    rw [← hd1 k]; exact mul_le_mul_of_nonneg_right (hC _) (hd0 k)
  have hC0 : 0 < C := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon (hd0 0)
    linarith [hCd 0]
  have hdl : ∀ k, 1 / C ≤ d k := fun k => by rw [div_le_iff₀ hC0, mul_comm]; exact hCd k
  have hsub : ∀ k, ball (x k) (R / 2) ⊆ ball ζ R := by
    intro k u hu
    rw [mem_ball_iff_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u (x k) ζ
    linarith [hx8 k]
  have hne : ∀ k, deriv (g k) (x k) ≠ 0 := fun k => by
    rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) (hdl k)
  have hK := fun k => koebe_disc (by positivity : 0 < R / 2) ((hgd k).mono (hsub k))
    ((hprops k).1.mono (hsub k)) (hne k)
  -- the images avoid `0`, which bounds the derivatives of the branches from above
  have hdu : ∀ k, d k ≤ 8 * ‖z‖ / R := by
    intro k
    by_contra hcon
    push Not at hcon
    rw [div_lt_iff₀ hR] at hcon
    obtain ⟨u, hu, hu0⟩ := (hK k).2 (show (0 : ℂ) ∈ ball (g k (x k)) (R / 2 * d k / 4) from by
      rw [hgx k, mem_ball_iff_norm, zero_sub, norm_neg]; linarith)
    have h1 := hgu k u (hsub k hu)
    rw [hu0] at h1
    exact hdisj (q k) (by rw [orb, h1]; exact hsub k hu)
  set A := 12 * (8 * ‖z‖ / R) with hA
  set c₁ := 4 / 27 * (1 / C) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hK8 : closedBall ζ (R / 8) ⊆ ball ζ R := closedBall_subset_ball (by linarith)
  have hder : ∀ k, ∀ u ∈ closedBall ζ (R / 8), c₁ ≤ ‖deriv (g k) u‖ ∧ ‖deriv (g k) u‖ ≤ A := by
    intro k u hu
    obtain ⟨h1, h2⟩ := (hK k).1 u (by
      rw [mem_closedBall_iff_norm] at hu ⊢
      have := norm_sub_le_norm_sub_add_norm_sub u ζ (x k)
      rw [norm_sub_rev ζ (x k)] at this
      linarith [hx8 k])
    exact ⟨le_trans (by rw [hc₁]; gcongr; exact hdl k) h1, h2.trans (by rw [hA]; gcongr; exact hdu k)⟩
  have hlip : ∀ k, ∀ u ∈ closedBall ζ (R / 8), ∀ v ∈ closedBall ζ (R / 8),
      ‖g k u - g k v‖ ≤ A * ‖u - v‖ := fun k u hu v hv =>
    lipschitz_of_deriv isOpen_ball hK8 (hgd k) (convex_closedBall ζ _)
      (fun w hw => (hder k w hw).2) hu hv
  have hA0 : 0 ≤ A := by positivity
  have hbd : ∀ k, ∀ u ∈ closedBall ζ (R / 8), ‖g k u‖ ≤ ‖z‖ + A * (R / 4) := by
    intro k u hu
    have h1 := hlip k u hu (x k) (mem_closedBall_iff_norm.2 (hx8 k).le)
    rw [hgx k] at h1
    rw [mem_closedBall_iff_norm] at hu
    have h2 := norm_sub_le_norm_sub_add_norm_sub u ζ (x k)
    rw [norm_sub_rev ζ (x k)] at h2
    have h3 : A * ‖u - x k‖ ≤ A * (R / 4) := by gcongr; linarith [hx8 k]
    have h4 := norm_le_norm_add_norm_sub' (g k u) z
    linarith
  obtain ⟨φ, hφ, hclose⟩ := exists_subseq_close (isCompact_closedBall ζ (R / 8)) g hbd hlip
  -- consecutive branches are close, so the iterate between them is close to the identity
  have hlt : ∀ j, q (φ j) < q (φ (j + 1)) := fun j => hqm (hφ (Nat.lt_succ_self j))
  refine not_nearId hcl (p := fun j => q (φ (j + 1)) - q (φ j)) (fun j => ?_) hζ
    ⟨R / 32, by positivity, fun η hη => ?_⟩
  · have := hlt j
    omega
  set η₀ := min η (R / 16) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀R : η₀ ≤ R / 16 := min_le_right _ _
  filter_upwards [hclose (η₀ * c₁ / 8) (by positivity)] with j hj u hu
  rw [mem_ball_iff_norm] at hu
  have hu8 : u ∈ closedBall ζ (R / 8) := mem_closedBall_iff_norm.2 (by linarith)
  have hsubu : ball u η₀ ⊆ ball ζ R := by
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    have := norm_sub_le_norm_sub_add_norm_sub w u ζ
    linarith
  have hl := (hder (φ (j + 1)) u hu8).1
  obtain ⟨-, hquarter⟩ := koebe_disc hη₀0 ((hgd (φ (j + 1))).mono hsubu)
    ((hprops (φ (j + 1))).1.mono hsubu) (norm_pos_iff.1 (hc₁0.trans_le hl))
  obtain ⟨u', hu', hgu'⟩ := hquarter (show g (φ j) u ∈
      ball (g (φ (j + 1)) u) (η₀ * ‖deriv (g (φ (j + 1))) u‖ / 4) from by
    rw [mem_ball_iff_norm, norm_sub_rev]
    have h1 := hj u hu8
    have h2 : η₀ * c₁ ≤ η₀ * ‖deriv (g (φ (j + 1))) u‖ := by gcongr
    have h3 : 0 < η₀ * c₁ := by positivity
    linarith)
  have h1 : (expMap lam)^[q (φ (j + 1)) - q (φ j)] u = u' := by
    have h2 := hgu (φ j) u (hK8 hu8)
    have h3 := hgu (φ (j + 1)) u' (hsubu hu')
    rw [hgu'] at h3
    conv_lhs => rw [← h2]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hlt j).le]
    exact h3
  change ‖(expMap lam)^[q (φ (j + 1)) - q (φ j)] u - u‖ ≤ η
  rw [h1]
  exact (mem_ball_iff_norm.1 hu').le.trans (min_le_left _ _)

/-- If a forward invariant set `X` has a density point whose orbit accumulates at a point off the
singular orbit, then `X` has full measure. -/
theorem full_of_density_point {lam : ℂ} (h : Escaping lam) {X : Set ℂ} (hX : MeasurableSet X)
    (hfX : ∀ x ∈ X, expMap lam x ∈ X) {z ζ : ℂ}
    (hzd : Tendsto (fun r => volume (Xᶜ ∩ closedBall z r) / volume (closedBall z r)) (𝓝[>] 0) (𝓝 0))
    (hζ : ζ ∉ range (orb lam)) {m : ℕ → ℕ} (hmm : StrictMono m)
    (hlim : Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ)) : volume Xᶜ = 0 := by
  have hcl := isClosed_range_orb h
  have hgrow : Tendsto (fun k => ‖deriv ((expMap lam)^[m k]) z‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    by_contra hcon
    obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    exact not_bounded_deriv hcl hζ (hmm.comp hψ) (hlim.comp hψ.tendsto_atTop)
      (fun k => (not_le.1 (hψC k)).le)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl ζ hζ
  have hpull : Pulls lam z m ζ := by
    refine pulls_of_seq (R := R / 2) (by positivity) (fun k => (expMap lam)^[m k] z) (fun _ => z) 0
      ?_ hgrow
    filter_upwards [hlim.eventually (ball_mem_nhds ζ (show 0 < R / 4 by positivity))] with k hk
    have hk' : ‖(expMap lam)^[m k] z - ζ‖ < R / 4 := mem_ball_iff_norm.1 hk
    refine ⟨rfl, by simp, fun n hn => hball ?_ ⟨n, rfl⟩, ?_⟩
    · rw [mem_ball_iff_norm] at hn ⊢
      have := norm_sub_le_norm_sub_add_norm_sub (orb lam n) ((expMap lam)^[m k] z) ζ
      linarith
    · rw [mem_closedBall_iff_norm, norm_sub_rev]; linarith
  have hall := pulls_all hcl (isPreconnected_compl_orb lam) hζ hpull
  have h1 : volume (Xᶜ ∩ (range (orb lam))ᶜ) = 0 := by
    refine measure_null_of_locally_null _ fun w hw => ?_
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl w hw.2
    refine ⟨Xᶜ ∩ closedBall w (r / 2), ?_, null_of_pulls hX hfX hzd hr
      (fun n hn => hrball hn ⟨n, rfl⟩) (hall w hw.2)⟩
    exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds w (by positivity)))
  refine measure_mono_null (t := (Xᶜ ∩ (range (orb lam))ᶜ) ∪ range (orb lam)) (fun w hw => ?_)
    (measure_union_null h1 ((countable_range _).measure_zero volume))
  by_cases hw' : w ∈ range (orb lam)
  · exact Or.inr hw'
  · exact Or.inl ⟨hw, hw'⟩

/-- A forward invariant set of positive measure has full measure, if almost every orbit visits a
compact set off the singular orbit infinitely often. -/
theorem full_of_forward_invariant {lam : ℂ} (h : Escaping lam) {B : Set ℂ} (hB : IsCompact B)
    (hdisj : Disjoint B (range (orb lam)))
    (hvis : ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B) {X : Set ℂ}
    (hX : MeasurableSet X) (hfX : ∀ x ∈ X, expMap lam x ∈ X) (hX0 : volume X ≠ 0) :
    volume Xᶜ = 0 := by
  have hae := (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hX.compl).and hvis
  obtain ⟨z, hzX, hzd, hzv⟩ : ∃ z ∈ X, Tendsto (fun r => volume (Xᶜ ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 (Xᶜ.indicator 1 z)) ∧
      ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B := by
    by_contra hcon
    refine hX0 (measure_mono_null ?_ (ae_iff.1 hae))
    exact fun z hz h' => hcon ⟨z, hz, h'⟩
  rw [indicator_of_notMem (notMem_compl_iff.2 hzX)] at hzd
  -- a subsequence of returns converges to a point `ζ` of `B`
  obtain ⟨m₀, hm₀, hm₀B⟩ := extraction_of_frequently_atTop hzv
  obtain ⟨ζ, hζB, φ, hφ, hlim⟩ := hB.tendsto_subseq hm₀B
  exact full_of_density_point h hX hfX hzd (Set.disjoint_left.1 hdisj hζB) (hm₀.comp hφ) hlim

/-- Lemma 5.4(ii). -/
theorem lemma_5_4_ii (lam : ℂ) (h : Escaping lam) (B : Set ℂ) (hB : IsCompact B)
    (hdisj : Disjoint B (postSing lam))
    (hvis : ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B) :
    IsErgodic (expMap lam) ∧ ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A := by
  have hdisj' : Disjoint B (range (orb lam)) := hdisj.mono_right subset_closure
  have hvisits : ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A := by
    intro A hA hA0
    have hmeas : Measurable (expMap lam) := (differentiable_expMap lam).continuous.measurable
    set X : Set ℂ := ⋂ n : ℕ, (expMap lam)^[n] ⁻¹' Aᶜ with hXdef
    have hX : MeasurableSet X := MeasurableSet.iInter fun n => (hmeas.iterate n) hA.compl
    have hfX : ∀ x ∈ X, expMap lam x ∈ X := by
      intro x hx
      rw [hXdef, mem_iInter] at hx ⊢
      intro n
      have := hx (n + 1)
      rwa [mem_preimage, Function.iterate_succ_apply] at this
    have hX0 : volume X = 0 := by
      by_contra hcon
      have hAX : A ⊆ Xᶜ := fun a ha haX => (mem_iInter.1 haX 0) ha
      exact hA0.ne' (measure_mono_null hAX
        (full_of_forward_invariant h hB hdisj' hvis hX hfX hcon))
    have hqmp := expMap_quasiMeasurePreserving h.1
    have h1 : ∀ᵐ z : ℂ, ∀ k : ℕ, (expMap lam)^[k] z ∉ X := by
      rw [ae_all_iff]
      intro k
      exact (MeasureTheory.QuasiMeasurePreserving.iterate hqmp k).ae (measure_eq_zero_iff_ae_notMem.1 hX0)
    filter_upwards [h1] with z hz
    rw [frequently_atTop]
    intro k
    have h2 := hz k
    rw [hXdef, mem_iInter] at h2
    push Not at h2
    obtain ⟨n, hn⟩ := h2
    rw [mem_preimage, ← Function.iterate_add_apply, notMem_compl_iff] at hn
    exact ⟨n + k, by omega, hn⟩
  exact ⟨(conclusions_of_visits hvisits).1, hvisits⟩

end ExpEscape
