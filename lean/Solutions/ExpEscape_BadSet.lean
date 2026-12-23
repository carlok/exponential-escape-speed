import Mathlib

/-! The set of bad starting points of the long passage.

A sequence `β` with steps `y j = β (j+1) - β j ≥ 1` cuts `[0, X]` into pieces. A point is good when it
is in an admissible piece and not too close to the ends of the piece. The other points have small
total length. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

theorem add_le_of_steps {β : ℕ → ℝ} (hstep : ∀ j, 1 ≤ β (j + 1) - β j) (j : ℕ) : β 0 + j ≤ β j := by
  induction j with
  | zero => simp
  | succ j ih => push_cast; linarith only [hstep j, ih]

theorem strictMono_of_steps {β : ℕ → ℝ} (hstep : ∀ j, 1 ≤ β (j + 1) - β j) : StrictMono β :=
  strictMono_nat_of_lt_succ fun j => by linarith only [hstep j]

theorem exists_piece {β : ℕ → ℝ} (hstep : ∀ j, 1 ≤ β (j + 1) - β j) {x : ℝ} (hx : β 0 ≤ x) :
    ∃ j, β j ≤ x ∧ x < β (j + 1) := by
  classical
  have h : ∃ n : ℕ, x < β n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (x - β 0)
    exact ⟨n, by linarith only [add_le_of_steps hstep n, hn]⟩
  have h0 : Nat.find h ≠ 0 := fun h1 => by
    have := Nat.find_spec h
    rw [h1] at this
    linarith only [hx, this]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨j, not_lt.1 (Nat.find_min h (by omega)), ?_⟩
  have := Nat.find_spec h
  rwa [hj] at this

theorem volume_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, volume (f i) ≤ ENNReal.ofReal (g i)) :
    volume (⋃ i ∈ s, f i) ≤ ENNReal.ofReal (∑ i ∈ s, g i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hg]
  exact (measure_biUnion_finset_le s f).trans (Finset.sum_le_sum h)

theorem volume_union_le' {A B : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : volume A ≤ ENNReal.ofReal a) (hB : volume B ≤ ENNReal.ofReal b) :
    volume (A ∪ B) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add hA hB)

theorem exists_bad_set {β : ℕ → ℝ} {P : ℕ → Prop} {X Y C q : ℝ} {p : ℕ} (hX : C ≤ X)
    (hC : |β 0| ≤ C) (hY : 1 ≤ Y) (hq : 0 ≤ q) (hstep : ∀ j, 1 ≤ β (j + 1) - β j)
    (hP : ∀ j, P j → Y ≤ β (j + 1) - β j) (hnP : ∀ j, ¬ P j → j < p ∧ β (j + 1) - β j ≤ q) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal
        (C + p * q + 2 * (X + C) / Real.sqrt Y + Real.sqrt Y + Real.sqrt (2 * X + 2 * C + 1)) ∧
      ∀ x, 0 ≤ x → x ≤ X → x ∉ S →
        ∃ j, P j ∧ β j + Real.sqrt Y ≤ x ∧ x ≤ β (j + 1) - Real.sqrt (β (j + 1) - β j) := by
  classical
  obtain ⟨hC1, hC2⟩ := abs_le.1 hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hmono := strictMono_of_steps hstep
  obtain ⟨M, hM1, hM2⟩ := exists_piece hstep (hC2.trans hX)
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 (zero_lt_one.trans_le hY)
  set R := Real.sqrt (2 * X + 2 * C + 1) with hR
  set S1 : Set ℝ := Icc 0 C with hS1
  set S2 : Set ℝ := ⋃ j ∈ Finset.range p, Icc (β j) (β j + q) with hS2
  set S3 : Set ℝ := ⋃ j ∈ (Finset.range M).filter P, (Icc (β j) (β j + Real.sqrt Y) ∪
    Icc (β (j + 1) - Real.sqrt (β (j + 1) - β j)) (β (j + 1))) with hS3
  set S4 : Set ℝ := Icc (β M) (β M + Real.sqrt Y) with hS4
  set S5 : Set ℝ := Icc (X - R) X with hS5
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5, ?_, ?_, ?_⟩
  · refine (((measurableSet_Icc.union ?_).union ?_).union measurableSet_Icc).union measurableSet_Icc
    · exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
    · exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc.union measurableSet_Icc
  · have v1 : volume S1 ≤ ENNReal.ofReal C := by rw [hS1, Real.volume_Icc, sub_zero]
    have v2 : volume S2 ≤ ENNReal.ofReal (p * q) := by
      have := volume_biUnion_le (Finset.range p) (fun j => Icc (β j) (β j + q)) (fun _ => q)
        (fun _ _ => hq) (fun j _ => by rw [Real.volume_Icc, add_sub_cancel_left])
      refine this.trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have v3 : volume S3 ≤ ENNReal.ofReal (2 * (X + C) / Real.sqrt Y) := by
      have h1 := volume_biUnion_le ((Finset.range M).filter P) (fun j => Icc (β j) (β j + Real.sqrt Y) ∪
        Icc (β (j + 1) - Real.sqrt (β (j + 1) - β j)) (β (j + 1)))
        (fun j => 2 / Real.sqrt Y * (β (j + 1) - β j))
        (fun j _ => mul_nonneg (by positivity) (zero_le_one.trans (hstep j)))
        (fun j hj => by
          have hPj := hP j (Finset.mem_filter.1 hj).2
          have hy0 : 0 ≤ β (j + 1) - β j := by linarith only [hstep j, hY, hPj]
          have h2 : Real.sqrt Y ≤ Real.sqrt (β (j + 1) - β j) := Real.sqrt_le_sqrt hPj
          have h3 : Real.sqrt (β (j + 1) - β j) ≤ (β (j + 1) - β j) / Real.sqrt Y := by
            rw [le_div_iff₀ hsY]
            calc _ ≤ Real.sqrt (β (j + 1) - β j) * Real.sqrt (β (j + 1) - β j) := by gcongr
              _ = _ := Real.mul_self_sqrt hy0
          refine (volume_union_le' (a := Real.sqrt Y) (b := Real.sqrt (β (j + 1) - β j)) (by positivity)
            (Real.sqrt_nonneg _) (by rw [Real.volume_Icc, add_sub_cancel_left])
            (by rw [Real.volume_Icc, sub_sub_cancel])).trans (ENNReal.ofReal_le_ofReal ?_)
          have e : 2 / Real.sqrt Y * (β (j + 1) - β j) = 2 * ((β (j + 1) - β j) / Real.sqrt Y) := by ring
          rw [e]; linarith only [h2, h3])
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Finset.mul_sum]
      have h2 : ∑ j ∈ (Finset.range M).filter P, (β (j + 1) - β j) ≤ β M - β 0 := by
        rw [← Finset.sum_range_sub]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => by exact zero_le_one.trans (hstep j)
      calc 2 / Real.sqrt Y * ∑ j ∈ (Finset.range M).filter P, (β (j + 1) - β j)
          ≤ 2 / Real.sqrt Y * (X + C) := by gcongr; linarith only [hC1, hM1, h2]
        _ = _ := by ring
    have v4 : volume S4 ≤ ENNReal.ofReal (Real.sqrt Y) := by
      rw [hS4, Real.volume_Icc, add_sub_cancel_left]
    have v5 : volume S5 ≤ ENNReal.ofReal R := by rw [hS5, Real.volume_Icc, sub_sub_cancel]
    have hp : 0 ≤ (p : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have hX0 : 0 ≤ 2 * (X + C) / Real.sqrt Y := div_nonneg (by linarith only [hX, hC1, hC2]) hsY.le
    exact volume_union_le' ((add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hC0 hp) hX0) hsY).le) (Real.sqrt_nonneg _) (volume_union_le' (add_nonneg (add_nonneg hC0 hp) hX0) (by positivity)
      (volume_union_le' (add_nonneg hC0 hp) hX0 (volume_union_le' hC0 hp v1 v2) v3) v4) v5
  · intro x hx0 hxX hxS
    simp only [mem_union, not_or] at hxS
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hxS
    have hxC : C < x := by
      by_contra hcon
      exact h1 ⟨hx0, not_lt.1 hcon⟩
    obtain ⟨j, hj1, hj2⟩ := exists_piece hstep (hC2.trans hxC.le)
    have hjM : j ≤ M := by
      have : β j < β (M + 1) := by linarith only [hM2, hxX, hj1]
      exact Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 this)
    have hPj : P j := by
      by_contra hcon
      obtain ⟨h6, h7⟩ := hnP j hcon
      exact h2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 h6)) ⟨hj1, by linarith only [hj2, h7]⟩)
    refine ⟨j, hPj, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      rcases hjM.lt_or_eq with h6 | rfl
      · exact h3 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, hPj⟩))
          (Or.inl ⟨hj1, hcon.le⟩))
      · exact h4 ⟨hj1, hcon.le⟩
    · by_contra hcon
      push Not at hcon
      rcases hjM.lt_or_eq with h6 | rfl
      · exact h3 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, hPj⟩))
          (Or.inr ⟨hcon.le, hj2.le⟩))
      · refine h5 ⟨?_, hxX⟩
        set y := β (j + 1) - β j with hy
        have hy1 : 1 ≤ y := hstep j
        have h7 := Real.sq_sqrt (by linarith only [hj1, hj2] : 0 ≤ y)
        have h8 : Real.sqrt y ≤ R := by
          refine Real.sqrt_le_sqrt ?_
          have h9 : β 0 ≤ β j := hmono.monotone (Nat.zero_le _)
          nlinarith only [sq_nonneg (Real.sqrt y - 1), hC1, hxX, hcon, h7, h9]
        linarith only [hM2, hcon, h8]

end ExpEscape
