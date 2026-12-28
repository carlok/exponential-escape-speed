import Definitions.Def_ExpEscape

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-- If almost every orbit visits `D` only finitely often, `f` is dynamically non-recurrent. -/
theorem dynNonrecurrent_of_finitely_often {f : ℂ → ℂ} (hf : Measure.QuasiMeasurePreserving f)
    {D : Set ℂ} (hD : MeasurableSet D) (hD0 : 0 < volume D)
    (hvis : ∀ᵐ z : ℂ, ¬ ∃ᶠ n : ℕ in atTop, f^[n] z ∈ D) : DynNonrecurrent f := by
  have hfn : ∀ n : ℕ, MeasureTheory.QuasiMeasurePreserving (f^[n]) := fun n =>
    MeasureTheory.QuasiMeasurePreserving.iterate hf n
  set A : Set ℂ := D ∩ ⋂ n : ℕ, (f^[n + 1]) ⁻¹' Dᶜ with hA
  have hAm : NullMeasurableSet A := hD.nullMeasurableSet.inter
    (NullMeasurableSet.iInter fun n => (hfn (n + 1)).aemeasurable.nullMeasurableSet_preimage hD.compl)
  -- `f` is only a.e. measurable, so take a measurable subset of `A` of the same measure
  obtain ⟨A', hA', hA'm, hA'e⟩ := hAm.exists_measurable_subset_ae_eq
  refine ⟨A', hA'm, ?_, ?_⟩
  · rw [measure_congr hA'e]
    by_contra h0
    have h0' : volume A = 0 := by simpa using h0
    have h1 : volume (⋃ n : ℕ, (f^[n]) ⁻¹' A) = 0 := by
      rw [measure_iUnion_null_iff]
      intro n
      exact (hfn n).preimage_null h0'
    have h2 : D ⊆ (⋃ n : ℕ, (f^[n]) ⁻¹' A) ∪ {z | ¬ ¬ ∃ᶠ n : ℕ in atTop, f^[n] z ∈ D} := by
      intro z hz
      by_cases hfreq : ∃ᶠ n : ℕ in atTop, f^[n] z ∈ D
      · right; exact not_not.2 hfreq
      · left
        rw [not_frequently, eventually_atTop] at hfreq
        obtain ⟨N, hN⟩ := hfreq
        classical
        have hne : ∃ m, m ≤ N ∧ f^[m] z ∈ D := ⟨0, Nat.zero_le _, by simpa using hz⟩
        set m := Nat.findGreatest (fun m => f^[m] z ∈ D) N with hm
        have hmD : f^[m] z ∈ D := by
          obtain ⟨k, hk, hkD⟩ := hne
          exact Nat.findGreatest_spec (P := fun m => f^[m] z ∈ D) hk hkD
        refine mem_iUnion.2 ⟨m, hmD, mem_iInter.2 fun n => ?_⟩
        intro hbad
        have hbad' : f^[m + (n + 1)] z ∈ D := by
          rw [add_comm, Function.iterate_add_apply]; exact hbad
        by_cases hle : m + (n + 1) ≤ N
        · have := Nat.le_findGreatest (P := fun m => f^[m] z ∈ D) hle hbad'
          omega
        · exact hN _ (by omega) hbad'
    have h3 : volume D ≤ 0 := by
      calc volume D ≤ _ := measure_mono h2
        _ ≤ volume (⋃ n : ℕ, (f^[n]) ⁻¹' A)
            + volume {z | ¬ ¬ ∃ᶠ n : ℕ in atTop, f^[n] z ∈ D} := measure_union_le _ _
        _ = 0 := by rw [h1, ae_iff.1 hvis, add_zero]
    exact absurd h3 (not_le.2 hD0)
  · intro n hn
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have h1 := mem_iInter.1 (hA' hy).2 (n - 1)
    rw [Nat.sub_add_cancel hn] at h1
    exact h1 (hA' hx).1

/-- If almost every orbit visits every set of positive measure infinitely often, then `f` is
ergodic and recurrent, and almost every orbit accumulates at every point of the sphere. -/
theorem conclusions_of_visits {f : ℂ → ℂ}
    (hvis : ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, f^[n] z ∈ A) :
    IsErgodic f ∧ ¬ DynNonrecurrent f ∧ ∀ᵐ z : ℂ, omegaSet f z = univ := by
  refine ⟨?_, ?_, ?_⟩
  · intro E hE hinv
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hit : ∀ n : ℕ, (f^[n]) ⁻¹' E = E := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ, preimage_comp, ih, hinv]
    have h3 : ∀ᵐ z : ℂ, z ∈ E := by
      filter_upwards [hvis E hE (pos_iff_ne_zero.2 h1)] with z hz
      obtain ⟨n, hn⟩ := hz.exists
      have : z ∈ (f^[n]) ⁻¹' E := hn
      rwa [hit n] at this
    exact h2 (ae_iff.1 h3)
  · rintro ⟨A, hA, hA0, hdisj⟩
    have h1 := hvis A hA hA0
    have h2 : A ⊆ {z | ¬ ∃ᶠ n : ℕ in atTop, f^[n] z ∈ A} := by
      intro z hz hfreq
      obtain ⟨n, hn, hnA⟩ := (frequently_atTop.1 hfreq) 1
      exact Set.disjoint_left.1 (hdisj n hn) hnA ⟨z, hz, rfl⟩
    exact absurd (measure_mono_null h2 (ae_iff.1 h1)) hA0.ne'
  · have hB := TopologicalSpace.isBasis_countableBasis ℂ
    have h1 : ∀ᵐ z : ℂ, ∀ U ∈ TopologicalSpace.countableBasis ℂ,
        ∃ᶠ n : ℕ in atTop, f^[n] z ∈ U := by
      rw [ae_ball_iff (TopologicalSpace.countable_countableBasis ℂ)]
      intro U hU
      have hUo := hB.isOpen hU
      exact hvis U hUo.measurableSet
        (hUo.measure_pos volume (TopologicalSpace.nonempty_of_mem_countableBasis hU))
    filter_upwards [h1] with z hz
    have hcl : IsClosed (omegaSet f z) := isClosed_setOfPred_clusterPt
    have hsub : range ((↑) : ℂ → OnePoint ℂ) ⊆ omegaSet f z := by
      rintro _ ⟨w, rfl⟩
      have hw : MapClusterPt w atTop (fun n : ℕ => f^[n] z) := by
        rw [mapClusterPt_iff_frequently]
        intro s hs
        obtain ⟨U, hU, hwU, hUs⟩ := hB.mem_nhds_iff.1 hs
        exact (hz U hU).mono fun n hn => hUs hn
      exact hw.continuousAt_comp OnePoint.continuous_coe.continuousAt
    have hd : Dense (range ((↑) : ℂ → OnePoint ℂ)) := OnePoint.denseRange_coe
    have h2 := closure_minimal hsub hcl
    rw [hd.closure_eq] at h2
    exact eq_univ_of_univ_subset h2

end ExpEscape
