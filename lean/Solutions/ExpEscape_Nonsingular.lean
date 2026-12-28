import Definitions.Def_ExpEscape

open MeasureTheory Filter Topology Set

namespace ExpEscape

theorem volume_im_eq (a : ℝ) : volume {z : ℂ | z.im = a} = 0 := by
  have h1 : ((LinearMap.ker Complex.imLm : Submodule ℝ ℂ) : Set ℂ) = {z : ℂ | z.im = 0} := by
    ext z; simp
  have h2 : volume {z : ℂ | z.im = 0} = 0 := by
    rw [← h1]
    apply Measure.addHaar_submodule
    intro h
    have : Complex.I ∈ (LinearMap.ker Complex.imLm : Submodule ℝ ℂ) := h ▸ Submodule.mem_top
    simp at this
  have h3 : {z : ℂ | z.im = a} = (fun z : ℂ => z + (-(a * Complex.I))) ⁻¹' {z : ℂ | z.im = 0} := by
    ext z; simp [← sub_eq_add_neg, sub_eq_zero]
  rw [h3, measure_preimage_add_right, h2]

/-- Preimages of null sets under `z ↦ lam * e^z` are null. -/
theorem expMap_quasiMeasurePreserving {lam : ℂ} (hlam : lam ≠ 0) :
    Measure.QuasiMeasurePreserving (expMap lam) := by
  have hcont : Continuous (expMap lam) := by unfold expMap; fun_prop
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hcont.measurable hN]
  set s : Set ℂ := N ∩ {w | w / lam ∈ Complex.slitPlane} with hs
  set g : ℤ → ℂ → ℂ := fun k w => Complex.log (w / lam) + k * (2 * Real.pi * Complex.I) with hg
  have hcover : expMap lam ⁻¹' N ⊆ (⋃ k : ℤ, g k '' s) ∪ ⋃ k : ℤ, {z : ℂ | z.im = k * Real.pi} := by
    intro z hz
    have hdiv : expMap lam z / lam = Complex.exp z := by unfold expMap; field_simp
    by_cases hslit : Complex.exp z ∈ Complex.slitPlane
    · left
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (Complex.exp_log (Complex.exp_ne_zero z)).symm
      refine mem_iUnion.2 ⟨k, expMap lam z, ⟨hz, ?_⟩, ?_⟩
      · change expMap lam z / lam ∈ Complex.slitPlane
        rwa [hdiv]
      · simp only [hg]; rw [hdiv]; exact hk.symm
    · right
      rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      have h1 := hslit.2
      rw [Complex.exp_im] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (Real.exp_ne_zero _)
      · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
        exact mem_iUnion.2 ⟨k, hk.symm⟩
  refine measure_mono_null hcover (measure_union_null ?_ ?_)
  · rw [measure_iUnion_null_iff]
    intro k
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · intro w hw
      have h1 : DifferentiableAt ℂ (g k) w := by
        simp only [hg]
        exact ((differentiableAt_id.div_const lam).clog hw.2).add_const _
      exact (h1.restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null inter_subset_left hN0
  · rw [measure_iUnion_null_iff]
    intro k
    exact volume_im_eq _

end ExpEscape
