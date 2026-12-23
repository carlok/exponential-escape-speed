import Solutions.ExpEscape_Passage
import Solutions.ExpEscape_Windows
import Solutions.ExpEscape_BadSet

/-! Boxes in the left half-plane, below the critical speed.

The numbers `b_m` cut the left half-plane into strips. A point of the strip `-b_(m+1) ≤ re z ≤ -b_m`
lands near `s_(m+1)`. Summing over unit boxes, the strip loses only a logarithmic amount of length. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The length of the `m`-th strip. -/
noncomputable def ylen (lam : ℂ) (m : ℕ) : ℝ := Real.log ‖orb lam (m + 1)‖

/-- The strip `α ≤ re z ≤ β`, `t < im z ≤ t + 2π`. -/
def strip (α β t : ℝ) : Set ℂ := {z | z.re ∈ Icc α β ∧ z.im ∈ Ioc t (t + 2 * Real.pi)}

/-- A strip is covered by unit boxes. -/
theorem strip_le (A : Set ℂ) (α β t : ℝ) {N : ℕ} (hN : 1 ≤ N) (hw : β ≤ α + N) :
    volume (strip α β t ∩ A) ≤ ∑ j ∈ Finset.range N, volume (pbox (⟨α + j, t⟩ : ℂ) ∩ A) := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
  rintro z ⟨⟨⟨h1, h2⟩, h3, h4⟩, hzA⟩
  have h0 : 0 ≤ z.re - α := sub_nonneg.2 h1
  have h5 := Nat.floor_le h0
  have h6 := Nat.lt_floor_add_one (z.re - α)
  simp only [mem_iUnion, Finset.mem_range, exists_prop]
  by_cases h7 : ⌊z.re - α⌋₊ < N
  · exact ⟨_, h7, ⟨by change α + _ ≤ _; linarith only [h5], by change _ ≤ α + _ + 1; linarith only [h6], h3, h4⟩, hzA⟩
  · refine ⟨N - 1, by omega, ⟨?_, ?_, h3, h4⟩, hzA⟩
    · have h8 : ((N - 1 : ℕ) : ℝ) ≤ (⌊z.re - α⌋₊ : ℝ) := by exact_mod_cast (by omega)
      change α + _ ≤ _; linarith only [h5, h8]
    · have h8 : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub hN]; simp
      change _ ≤ α + _ + 1; linarith only [hw, h2, h8]

/-- The conclusion of `landing_box`, as a property of the constant `C`. -/
def Lands (lam : ℂ) (C : ℝ) : Prop :=
  ∀ (m : ℕ) (a : ℂ) (B : Set ℂ) (p : ℝ), MeasurableSet B → 0 ≤ p → p ≤ 1 →
      C * Real.exp (a.re + bsum lam m) ≤ 1 / 2 →
      (∀ a' : ℂ, a'.re = a.re + (Real.log ‖lam‖ + bsum lam (m + 1)) →
        volume (pbox a' ∩ {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B}) ≤ ENNReal.ofReal (2 * Real.pi * p)) →
      volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B})
          ≤ ENNReal.ofReal (2 * Real.pi * (p + 6 * (C * Real.exp (a.re + bsum lam m)))) ∧
      ∀ z ∈ pbox a, ∀ i ≤ m, ‖(expMap lam)^[i + 1] z - orb lam i‖
        ≤ C * Real.exp (a.re + bsum lam m)

theorem iterate_mem {lam : ℂ} {Z : Set ℂ} (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z) (n : ℕ) :
    ∀ z ∈ Z, (expMap lam)^[n] z ∈ Z := by
  induction n with
  | zero => simp
  | succ n ih => intro z hz; rw [Function.iterate_succ_apply]; exact ih _ (hfZ z hz)

/-- One unit box in a strip. -/
theorem unit_left {lam : ℂ} (h : Escaping lam) {C : ℝ} (hC : 1 ≤ C) (hland : Lands lam C) {Z : Set ℂ}
    (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z)) {m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ a : ℂ, 0 ≤ a.re → Real.exp a.re ≤ ‖orb lam (m + 1)‖ →
      volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * p)) (j : ℕ) (t : ℝ) :
    volume (pbox (⟨-bsum lam (m + 1) + j, t⟩ : ℂ) ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi * (p
      + min 1 ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖ * Real.exp (-(j : ℝ)))
      + min 1 ((6 * C + ‖lam‖) * Real.exp (j - ylen lam m)))) := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  set a : ℂ := ⟨-bsum lam (m + 1) + j, t⟩ with ha
  set s := orb lam (m + 1) with hs
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (orb_succ_ne_zero h.1 m)
  set q₁ := (1 + 8 * (|s.re| + 7)) / ‖lam‖ * Real.exp (-(j : ℝ)) with hq₁
  set q₂ := (6 * C + ‖lam‖) * Real.exp (j - ylen lam m) with hq₂
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hmin1 : 0 ≤ min 1 q₁ := le_min zero_le_one hq₁0
  have hmin2 : 0 ≤ min 1 q₂ := le_min zero_le_one hq₂0
  have trivial_bound : 1 ≤ p + min 1 q₁ + min 1 q₂ → volume (pbox a ∩ Z)
      ≤ ENNReal.ofReal (2 * Real.pi * (p + min 1 q₁ + min 1 q₂)) := fun h1 =>
    (volume_pbox_inter_le a Z).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right (by positivity) h1))
  by_cases hc1 : 1 ≤ q₁
  · exact trivial_bound (by rw [min_eq_left hc1]; linarith only [hp, hmin2])
  by_cases hc2 : 1 ≤ q₂
  · exact trivial_bound (by rw [min_eq_left hc2]; linarith only [hp, hmin1])
  push Not at hc1 hc2
  rw [min_eq_right hc1.le, min_eq_right hc2.le] at trivial_bound ⊢
  by_cases hc3 : 1 ≤ p + q₁
  · exact trivial_bound (by linarith only [hq₂0, hc3])
  push Not at hc3
  -- the consequences of `q₁ < 1` and `q₂ < 1`
  have hej : 0 < Real.exp (j : ℝ) := Real.exp_pos _
  have h1 : 1 + 8 * (|s.re| + 7) ≤ ‖lam‖ * Real.exp (j : ℝ) := by
    rw [hq₁, Real.exp_neg, ← div_eq_mul_inv, div_div, div_lt_one (mul_pos hlam0 hej)] at hc1
    exact hc1.le
  have hare : a.re = -bsum lam (m + 1) + j := rfl
  have hy : bsum lam (m + 1) = bsum lam m + ylen lam m := bsum_succ lam m
  have hey : a.re + bsum lam m = j - ylen lam m := by rw [hare, hy]; ring
  have h2 : 6 * (C * Real.exp (a.re + bsum lam m)) ≤ q₂ := by
    rw [hey, hq₂, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right hlam0.le
  have h3 : ‖lam‖ * Real.exp (j : ℝ) ≤ ‖s‖ := by
    have h4 : ‖lam‖ * Real.exp (j - ylen lam m) ≤ 1 := by
      refine le_trans ?_ hc2.le
      rw [hq₂]; gcongr; linarith only [hC]
    rw [Real.exp_sub, ylen, Real.exp_log hs0, ← mul_div_assoc, div_le_one hs0] at h4
    exact h4
  -- move `s` into the strip `0 < im ≤ 2π`
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos s.im 0
  set s' : ℂ := s + k * (2 * Real.pi * Complex.I) with hs'
  have hs're : s'.re = s.re := by simp [hs']
  have hs'im : s'.im = s.im + k • (2 * Real.pi) := by simp [hs']
  have hs'n : ‖s'‖ ≤ |s.re| + 7 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hs're, hs'im, abs_of_pos hk.1]
    linarith only [hk.2, hpi2]
  have hsets : {ζ : ℂ | s + Complex.exp ζ ∈ Z} = {ζ : ℂ | s' + Complex.exp ζ ∈ Z} := by
    ext ζ
    refine hper _ _ ?_
    have h5 : s' + Complex.exp ζ = s + Complex.exp ζ + k * (2 * Real.pi * Complex.I) := by
      rw [hs']; ring
    rw [h5, expMap, expMap, Complex.exp_periodic.int_mul k]
  have hsub : volume (pbox a ∩ Z) ≤ volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ Z}) :=
    measure_mono (inter_subset_inter_right _ fun z hz => iterate_mem hfZ (m + 2) z hz)
  refine hsub.trans (((hland m a Z (p + q₁) hZ (add_nonneg hp hq₁0) hc3.le (by linarith only [hc2, h2]) fun a' ha' => ?_).1).trans
    (ENNReal.ofReal_le_ofReal (by gcongr)))
  have ha're : a'.re = j + Real.log ‖lam‖ := by rw [ha', hare]; ring
  have hea' : Real.exp a'.re = ‖lam‖ * Real.exp (j : ℝ) := by
    rw [ha're, Real.exp_add, Real.exp_log hlam0, mul_comm]
  have habs := abs_nonneg s.re
  have h6 : 0 ≤ a'.re := by
    rw [← Real.one_le_exp_iff, hea']; linarith only [h1, habs]
  rw [hsets]
  refine (shift_box hZ (by rw [hea']; linarith only [h1, hs'n])).trans ?_
  refine (add_le_add_left (hE a' h6 (by rw [hea']; exact h3)) _).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hp) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (mul_nonneg Nat.ofNat_pos.le (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  gcongr
  rw [hea', hq₁, Real.exp_neg, ← div_eq_mul_inv, div_div, ← mul_div_assoc]
  gcongr
  linarith only [hs'n]

/-- A whole strip. -/
theorem cell_le {lam : ℂ} (h : Escaping lam) {C : ℝ} (hC : 1 ≤ C) (hland : Lands lam C) {Z : Set ℂ}
    (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z)) {m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ a : ℂ, 0 ≤ a.re → Real.exp a.re ≤ ‖orb lam (m + 1)‖ →
      volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * p))
    (hy : 1 ≤ ylen lam m) (t : ℝ) :
    volume (strip (-bsum lam (m + 1)) (-bsum lam m) t ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi *
      (ylen lam m * p + (p + 3 * Real.log (1 + Real.exp 1 *
        ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖))))) := by
  have hpi := Real.pi_pos
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  set y := ylen lam m with hydef
  set N := ⌈y⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (zero_lt_one.trans_le hy)).ne'
  have hNy : y ≤ N := Nat.le_ceil y
  have hNy' : (N : ℝ) < y + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hy)
  have hb : bsum lam (m + 1) = bsum lam m + y := bsum_succ lam m
  set K₁ := (1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖ with hK₁
  set K₂ := 6 * C + ‖lam‖ with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine (strip_le Z (-bsum lam (m + 1)) (-bsum lam m) t hN1 (by linarith only [hNy, hb])).trans ?_
  refine (Finset.sum_le_sum fun j _ => unit_left h hC hland hZ hfZ hper hp hE j t).trans ?_
  have hterm : ∀ j : ℕ, 0 ≤ 2 * Real.pi * (p + min 1 (K₁ * Real.exp (-(j : ℝ)))
      + min 1 (K₂ * Real.exp (j - y))) := fun j => by
    have h1 : 0 ≤ min 1 (K₁ * Real.exp (-(j : ℝ))) := le_min zero_le_one (mul_nonneg hK₁0 (Real.exp_pos _).le)
    have h2 : 0 ≤ min 1 (K₂ * Real.exp (j - y)) := le_min zero_le_one (mul_nonneg hK₂0 (Real.exp_pos _).le)
    exact mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (add_nonneg (add_nonneg hp h1) h2)
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hterm j]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have h1 := sum_min_le N K₁ hK₁0
  have h2 : ∑ j ∈ Finset.range N, min 1 (K₂ * Real.exp (j - y))
      ≤ 3 * Real.log (1 + Real.exp 1 * K₂) := by
    refine le_trans ?_ (sum_min_le N K₂ hK₂0)
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun j hj => min_le_min le_rfl ?_
    have h3 := Finset.mem_range.1 hj
    have h4 : ((N - 1 - j : ℕ) : ℝ) = N - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN1]; simp
    rw [h4]
    gcongr
    linarith only [hNy']
  have h3 : N * p ≤ (y + 1) * p := by gcongr
  exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (by positivity)

/-- The loss in a strip is at most a multiple of the square root of the length of the next strip. -/
theorem exists_cell_const {lam : ℂ} (h : Escaping lam) {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
      p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1)) := by
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set c := (65 + 8 * |Real.log ‖lam‖|) / ‖lam‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hl1 : 0 ≤ Real.log (1 + Real.exp 1 * c) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg he.le hc0))
  have hl2 : 0 ≤ Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨9 + 3 * Real.log (1 + Real.exp 1 * c) + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)),
    by linarith only [hl1, hl2], fun m p hp hy => ?_⟩
  set y := ylen lam (m + 1) with hydef
  have hre : (orb lam (m + 1)).re = y - Real.log ‖lam‖ := by
    rw [hydef, ylen, orb_succ lam (m + 1), norm_mul, Complex.norm_exp, Real.log_mul hlam0.ne' (Real.exp_ne_zero _),
      Real.log_exp]; ring
  have hsy : 1 ≤ Real.sqrt y := Real.one_le_sqrt.2 hy
  have h1 : (1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖ ≤ c * y := by
    rw [hc, div_mul_eq_mul_div]
    gcongr
    have h2 : |(orb lam (m + 1)).re| ≤ y + |Real.log ‖lam‖| := by
      rw [hre]; refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by exact zero_le_one.trans hy : 0 ≤ y)]
    linarith only [h2, hy, mul_le_mul_of_nonneg_left hy (abs_nonneg (Real.log ‖lam‖))]
  have h3 : Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
      ≤ Real.log (1 + Real.exp 1 * c) + 2 * Real.sqrt y := by
    calc _ ≤ Real.log ((1 + Real.exp 1 * c) * y) := by
          refine Real.log_le_log (by positivity) ?_
          have : Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖) ≤ Real.exp 1 * (c * y) := by
            gcongr
          linarith only [this, hy]
      _ = Real.log (1 + Real.exp 1 * c) + Real.log y := Real.log_mul ((add_pos_of_pos_of_nonneg one_pos (mul_nonneg he.le hc0)).ne') (by linarith only [hy])
      _ ≤ _ := by
          gcongr
          have h4 : Real.log y = 2 * Real.log (Real.sqrt y) := by
            rw [Real.log_sqrt (zero_le_one.trans hy)]; ring
          have h5 := Real.log_le_sub_one_of_pos (by exact zero_lt_one.trans_le hsy : 0 < Real.sqrt y)
          linarith only [h4, h5]
  linarith only [h3, hp, hsy, mul_nonneg hl1 (sub_nonneg.2 hsy), mul_nonneg hl2 (sub_nonneg.2 hsy)]

/-- Several consecutive strips. The loss in one strip is paid for by the next one. -/
theorem strips_le {lam : ℂ} (h : Escaping lam) {C A : ℝ} (hC : 1 ≤ C) (hland : Lands lam C)
    (hA : ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
      p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1)))
    (hA0 : 0 ≤ A) {Z : Set ℂ}
    (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z)) {P : ℕ → ℝ} {pL : ℝ} (hpL : 0 ≤ pL)
    (t : ℝ) {n : ℕ} (hy : ∀ m ≥ n, 1 ≤ ylen lam m) (k : ℕ) :
    (∀ m, n ≤ m → m < n + k → 0 ≤ P m ∧ P m ≤ 3 ∧
      ylen lam m * P m + A * Real.sqrt (ylen lam m) ≤ ylen lam m * pL ∧
      ∀ a : ℂ, 0 ≤ a.re → Real.exp a.re ≤ ‖orb lam (m + 1)‖ →
        volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * P m)) →
    volume (strip (-bsum lam (n + k)) (-bsum lam n) t ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi *
      ((bsum lam (n + k) - bsum lam n) * pL + A * Real.sqrt (ylen lam (n + k)))) := by
  have hpi := Real.pi_pos
  have hmono : ∀ k, bsum lam n ≤ bsum lam (n + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := bsum_succ lam (n + k)
      have h1 : 1 ≤ Real.log ‖orb lam (n + k + 1)‖ := hy (n + k) (by omega)
      rw [← add_assoc]; linarith only [ih, this, h1]
  induction k with
  | zero =>
    intro _
    refine (measure_mono inter_subset_left).trans ?_
    rw [strip, volume_rect, Real.volume_Icc]
    simp
  | succ k ih =>
    intro hP
    have ih' := ih fun m h1 h2 => hP m h1 (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hP (n + k) (by omega) (by omega)
    have h5 := cell_le h hC hland hZ hfZ hper h1 h4 (hy _ (by omega)) t
    have h6 := hA (n + k) (P (n + k)) h2 (hy _ (by omega))
    have h7 : bsum lam (n + k + 1) = bsum lam (n + k) + ylen lam (n + k) := bsum_succ lam _
    have h8 := hmono k
    rw [← add_assoc]
    have hcov : strip (-bsum lam (n + k + 1)) (-bsum lam n) t ∩ Z ⊆
        (strip (-bsum lam (n + k + 1)) (-bsum lam (n + k)) t ∩ Z) ∪
        (strip (-bsum lam (n + k)) (-bsum lam n) t ∩ Z) := by
      rintro z ⟨⟨⟨h9, h10⟩, h11⟩, hzZ⟩
      rcases le_total z.re (-bsum lam (n + k)) with h12 | h12
      · exact Or.inl ⟨⟨⟨h9, h12⟩, h11⟩, hzZ⟩
      · exact Or.inr ⟨⟨⟨h12, h10⟩, h11⟩, hzZ⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add h5 ih').trans ?_))
    have hl1 : 0 ≤ Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (n + k + 1)).re| + 7)) / ‖lam‖)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl2 : 0 ≤ Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hy1 := hy (n + k) (by omega)
    have h9 : 0 ≤ (bsum lam (n + k) - bsum lam n) * pL := mul_nonneg (by linarith only [h8]) hpL
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (add_nonneg (mul_nonneg (one_pos.trans_le hy1).le h1) (add_nonneg (add_nonneg h1 (mul_nonneg Nat.ofNat_pos.le hl1)) (mul_nonneg Nat.ofNat_pos.le hl2)))) (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le (add_nonneg h9 (mul_nonneg hA0 (Real.sqrt_pos.2 (one_pos.trans_le hy1)).le))), ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [h7]
    linarith only [h3, h6]

/-- **A wide box in the left half-plane.** -/
theorem wide_left {lam : ℂ} (h : Escaping lam) {C A : ℝ} (hC : 1 ≤ C) (hland : Lands lam C)
    (hA : ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
      p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1)))
    (hA0 : 0 ≤ A) {Z : Set ℂ}
    (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z)) {P : ℕ → ℝ} {pL Y L : ℝ}
    (hpL : 0 ≤ pL) (hL : 0 ≤ L) {N : ℕ} (hy : ∀ m ≥ N, 1 ≤ ylen lam m) {a : ℂ}
    (ha : bsum lam N ≤ -a.re - L)
    (hP : ∀ m ≥ N, bsum lam m ≤ -a.re → 0 ≤ P m ∧ P m ≤ 3 ∧
      ylen lam m * P m + A * Real.sqrt (ylen lam m) ≤ ylen lam m * pL ∧
      (∀ a : ℂ, 0 ≤ a.re → Real.exp a.re ≤ ‖orb lam (m + 1)‖ →
        volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * P m)) ∧
      ylen lam m ≤ Y ∧ ylen lam (m + 1) ≤ Y) :
    volume (wbox L a ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi * (L * pL + (2 * Y * pL + A * Real.sqrt Y))) := by
  have hpi := Real.pi_pos
  set β : ℕ → ℝ := fun j => bsum lam (N + j) with hβ
  have hstep : ∀ j, 1 ≤ β (j + 1) - β j := by
    intro j
    have h1 : bsum lam (N + j + 1) = bsum lam (N + j) + ylen lam (N + j) := bsum_succ lam _
    have h2 := hy (N + j) (by omega)
    simp only [hβ, ← add_assoc]
    linarith only [h1, h2]
  have hmono := strictMono_of_steps hstep
  obtain ⟨i, hi1, hi2⟩ := exists_piece hstep (x := -a.re - L) (by simpa [hβ] using ha)
  obtain ⟨q, hq1, hq2⟩ := exists_piece hstep (x := -a.re) (by simp only [hβ, add_zero]; linarith only [hL, ha])
  have hiq : i < q + 1 := hmono.lt_iff_lt.1 (by linarith only [hL, hi1, hq2])
  have hle : ∀ m, m ≤ q → β m ≤ -a.re := fun m hm => (hmono.monotone hm).trans hq1
  have hsub : wbox L a ⊆ strip (-β (q + 1)) (-β i) a.im := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith only [hq2, h1], by linarith only [hi1, h2]⟩, h3⟩
  have h1 := strips_le h hC hland hA hA0 hZ hfZ hper (P := P) hpL a.im (n := N + i)
    (fun m hm => hy m (by omega)) (q + 1 - i) fun m hm1 hm2 => by
      have h2 := hP m (by omega) (by
        have := hle (m - N) (by omega)
        simp only [hβ] at this
        rwa [show N + (m - N) = m by omega] at this)
      exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩
  have hidx : N + i + (q + 1 - i) = N + (q + 1) := by omega
  rw [hidx] at h1
  refine (measure_mono (inter_subset_inter_left _ hsub)).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  have hq := (hP (N + q) (by omega) (hle q le_rfl)).2.2.2.2
  have hi := (hP (N + i) (by omega) (hle i (by omega))).2.2.2.2
  have hbq : β (q + 1) = β q + ylen lam (N + q) := bsum_succ lam _
  have hbi : β (i + 1) = β i + ylen lam (N + i) := bsum_succ lam _
  have h5 : bsum lam (N + (q + 1)) - bsum lam (N + i) ≤ L + 2 * Y := by
    change β (q + 1) - β i ≤ _
    linarith only [hq.1, hi.1, hi2, hq1, hbq, hbi]
  have h6 : (bsum lam (N + (q + 1)) - bsum lam (N + i)) * pL ≤ (L + 2 * Y) * pL := by gcongr
  have h7 : A * Real.sqrt (ylen lam (N + (q + 1))) ≤ A * Real.sqrt Y := by
    gcongr
    exact hq.2
  exact mul_le_mul_of_nonneg_left (by linarith only [h6, h7]) (by positivity)

end ExpEscape
