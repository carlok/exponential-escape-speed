import Solutions.ExpEscape_Omega

/-! The dichotomy for escaping maps `f(z) = lam * e^z`. Either `f` is ergodic and almost every orbit
visits every set of positive measure infinitely often, or `f` is dynamically non-recurrent and the
orbit of almost every point accumulates exactly on the closed singular orbit and at infinity. It
combines Lemmas 5.3 and 5.4.

The literature credits a dichotomy of this kind to Bock (Results Math. 30, 1996), a paper that we have
not read. The link with non-recurrence is due to Cui, Huang and Wang (arXiv:2609.03610, Theorem 4). -/

open MeasureTheory Filter Topology Set Metric

namespace ExpEscape

theorem dichotomy (lam : ℂ) (h : Escaping lam) :
    (IsErgodic (expMap lam) ∧ ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∨
    (DynNonrecurrent (expMap lam) ∧ ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
      ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty}) := by
  by_cases hω : ∀ᵐ z : ℂ, omegaSet (expMap lam) z ⊆
      ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty}
  · right
    refine ⟨lemma_5_4_i lam h hω, ?_⟩
    filter_upwards [hω, lemma_5_3 lam h] with z h1 h2 using h1.antisymm h2
  left
  have hP : (postSing lam).Nonempty := ⟨orb lam 0, subset_closure ⟨0, rfl⟩⟩
  -- compact sets that exhaust the complement of the closed singular orbit
  set B : ℕ → Set ℂ := fun k => closedBall 0 k ∩ {w | 1 / ((k : ℝ) + 1) ≤ infDist w (postSing lam)}
    with hB
  have hBc : ∀ k, IsCompact (B k) := fun k => (isCompact_closedBall 0 _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  have hBd : ∀ k, Disjoint (B k) (postSing lam) := fun k => by
    rw [Set.disjoint_left]
    intro w hw hwP
    have h1 : 1 / ((k : ℝ) + 1) ≤ infDist w (postSing lam) := hw.2
    rw [infDist_zero_of_mem hwP] at h1
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  set V : ℕ → Set ℂ := fun k => {z | ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B k} with hV
  have hmeas : Measurable (expMap lam) := (differentiable_expMap lam).continuous.measurable
  have hVm : ∀ k, MeasurableSet (V k) := by
    intro k
    have h1 : V k = ⋂ m : ℕ, ⋃ n : ℕ, ⋃ _ : m ≤ n, (expMap lam)^[n] ⁻¹' B k := by
      ext z
      simp only [hV, mem_iInter, mem_iUnion, mem_preimage, exists_prop]
      exact frequently_atTop
    rw [h1]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (hmeas.iterate n) (hBc k).isClosed.measurableSet
  -- one of them is visited infinitely often by the orbits of a set of positive measure
  obtain ⟨k, hk⟩ : ∃ k, volume (V k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hω ?_
    filter_upwards [ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hcon k)] with z hz
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe ζ =>
      refine Or.inl ⟨ζ, ?_, rfl⟩
      by_contra hζ
      have h1 : 0 < infDist ζ (postSing lam) := (isClosed_closure.notMem_iff_infDist_pos hP).1 hζ
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt h1
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖ζ‖
      set k := max k₁ k₂ with hk
      have h2 : B k ∈ 𝓝 ζ := by
        refine inter_mem ?_ ?_
        · refine mem_of_superset (isOpen_ball.mem_nhds ?_) (ball_subset_closedBall)
          rw [mem_ball_zero_iff]
          exact hk₂.trans_le (by exact_mod_cast le_max_right k₁ k₂)
        · have h4 : 1 / ((k : ℝ) + 1) < infDist ζ (postSing lam) := by
            refine lt_of_le_of_lt ?_ hk₁
            have : (k₁ : ℝ) ≤ k := by exact_mod_cast le_max_left k₁ k₂
            gcongr
          filter_upwards [(continuous_infDist_pt (postSing lam)).continuousAt.eventually_const_lt h4]
            with w hw using le_of_lt hw
      have h3 := (mapClusterPt_iff_frequently.1 hw) _
        (OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds h2)
      refine hz k (h3.mono fun n hn => ?_)
      obtain ⟨u, hu, hun⟩ := hn
      rwa [← OnePoint.coe_injective hun]
  -- then almost every orbit visits it infinitely often
  have hfV : ∀ x ∈ V k, expMap lam x ∈ V k := by
    intro x hx
    simp only [hV, mem_ofPred_eq, frequently_atTop] at hx ⊢
    intro m
    obtain ⟨n, hn, hnB⟩ := hx (m + 1)
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨n, by omega, by rwa [Function.iterate_succ_apply] at hnB⟩
  obtain ⟨z, hzV, hzd⟩ : ∃ z ∈ V k, Tendsto (fun r => volume ((V k)ᶜ ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 ((V k)ᶜ.indicator 1 z)) := by
    by_contra hcon
    refine hk (measure_mono_null ?_ (ae_iff.1
      (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume (hVm k).compl)))
    exact fun z hz h' => hcon ⟨z, hz, h'⟩
  rw [indicator_of_notMem (notMem_compl_iff.2 hzV)] at hzd
  obtain ⟨m₀, hm₀, hm₀B⟩ := extraction_of_frequently_atTop hzV
  obtain ⟨ζ, hζB, φ, hφ, hlim⟩ := (hBc k).tendsto_subseq hm₀B
  have hfull := full_of_density_point h (hVm k) hfV hzd
    (fun hζ => Set.disjoint_left.1 (hBd k) hζB (subset_closure hζ)) (hm₀.comp hφ) hlim
  refine lemma_5_4_ii lam h (B k) (hBc k) (hBd k) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfull] with w hw using notMem_compl_iff.1 hw

end ExpEscape
