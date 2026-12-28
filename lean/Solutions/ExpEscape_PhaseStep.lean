import Solutions.ExpEscape_Phase
import Solutions.ExpEscape_RatHeights

/-! Orbits whose heights keep their phase.

Suppose that in one step the height changes by `+1` or by `-δ`, up to a summable error, where `δ` is
rational with denominator `N` and `-1 ≤ δ < 1`. Then the height modulo `1/N` hardly changes. A point is
*off phase* if it is far to the left and its height is not close to `c/N` modulo `1/N`. We show that
some points are never off phase, for `c = 0` and for `c = 1/2`. The set of points that are off phase
only finitely often is invariant. The two sets have positive measure, and their intersection is a null
set, because almost every orbit is far to the left infinitely often. So the map is not ergodic.

The assumption on the steps is `Good`. It holds under condition (G) (Theorem B(i)) and, with `δ = -1`,
under fast escape (Theorem C). -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- The points far to the left whose height has the wrong phase. -/
def offPhase (N : ℕ) (c X : ℝ) : Set ℂ := {z | z.re < -X ∧ 1 / 8 < phase N c (height (-z.re))}

theorem measurable_height : Measurable fun x : ℝ => height (max x 0) := by
  refine Monotone.measurable fun x y hxy => height_mono (le_max_right _ _) (max_le_max_right 0 hxy)

theorem measurableSet_offPhase (N : ℕ) (c : ℝ) {X : ℝ} (hX : 0 ≤ X) : MeasurableSet (offPhase N c X) := by
  have h1 : offPhase N c X = {z : ℂ | z.re < -X} ∩ {z : ℂ | 1 / 8 < phase N c (height (max (-z.re) 0))} := by
    ext z
    simp only [offPhase, mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun h => ?_
    rw [max_eq_left (by linarith only [h, hX])]
  have h2 : Continuous (phase N c) := by
    unfold phase
    exact continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop))
  rw [h1]
  refine (measurableSet_lt Complex.measurable_re measurable_const).inter (measurableSet_lt measurable_const ?_)
  exact h2.measurable.comp (measurable_height.comp (Complex.measurable_re.neg))

/-- The bound for the probability of being off phase at some time. -/
noncomputable def pbd (N : ℕ) (c : ℝ) (E : ℕ → ℝ) (g A h : ℝ) : ℝ :=
  min 1 (16 * phase N c h + A * green E g h)

theorem pbd_le_one (N : ℕ) (c : ℝ) (E : ℕ → ℝ) (g A h : ℝ) : pbd N c E g A h ≤ 1 := min_le_left _ _

theorem pbd_nonneg {N : ℕ} {c : ℝ} {E : ℕ → ℝ} (hE0 : ∀ k, 0 ≤ E k) {g A h : ℝ} (hA : 0 ≤ A) :
    0 ≤ pbd N c E g A h :=
  le_min zero_le_one (add_nonneg (mul_nonneg (by norm_num) (phase_nonneg _ _ _))
    (mul_nonneg hA (green_nonneg hE0 _ _)))

/-- The bound at a height close to `v`. -/
theorem pbd_le {N : ℕ} {c : ℝ} {E : ℕ → ℝ} (hE0 : ∀ k, 0 ≤ E k) (hE : Summable E) {g A h' v η t : ℝ}
    (hg : 0 ≤ g) (hA : 0 ≤ A) (h1 : |h' - v| ≤ η) (h2 : η ≤ t) :
    pbd N c E g A h' ≤ 16 * phase N c v + 16 * (N * η) + A * green E g (v - t) := by
  refine (min_le_right _ _).trans ?_
  have h3 := phase_le N c v h'
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)
  have h5 := mul_le_mul_of_nonneg_left
    (green_anti hE0 hE hg (by linarith only [(abs_le.1 h1).1, h2] : v - t ≤ h')) hA
  linarith only [h3, h4, h5]

theorem rat_arith {φ G₁ G₂ G A η δ Z q K₁ K₂ K₃ : ℝ} (hη : 0 ≤ η) (hδ : δ ≤ K₂ * η) (hZ : Z ≤ K₃ * η)
    (hK3 : 0 ≤ K₃) (hG : (G₁ + G₂) / 2 + q * η ≤ G) (hA : 0 ≤ A) (hAq : K₁ + 3 * K₂ + K₃ ≤ A * q) :
    Real.pi * (min 1 (φ + K₁ * η + A * G₁) + min 1 (φ + K₁ * η + A * G₂ + 6 * δ)) + Z
      ≤ 2 * Real.pi * (φ + A * G) := by
  have hpi := Real.pi_gt_three
  have h1 := min_le_right 1 (φ + K₁ * η + A * G₁)
  have h2 := min_le_right 1 (φ + K₁ * η + A * G₂ + 6 * δ)
  have h3 := mul_le_mul_of_nonneg_left hG hA
  have h4 := mul_le_mul_of_nonneg_right hAq hη
  have h5 : min 1 (φ + K₁ * η + A * G₁) + min 1 (φ + K₁ * η + A * G₂ + 6 * δ) + 2 * (K₃ * η)
      ≤ 2 * (φ + A * G) := by linarith only [h1, h2, h3, h4, hδ]
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith only [hpi] : 0 ≤ Real.pi)
  have h7 := mul_le_mul_of_nonneg_right hpi.le (mul_nonneg hK3 hη)
  linarith only [h6, h7, hZ, mul_nonneg hK3 hη]

/-- What one step needs at height `h`. Here `ρ = tower h`, `Y = tower (h - 2) / 2` and
`η = serr e (⌊h⌋₊ - 1)`. A step to the right leads to height `h + 1` (`right`), a passage near the
singular orbit to height `h - δ` (`left`), and the passages that matter are long (`long`). -/
structure Good (lam : ℂ) (del : ℝ) (e : ℕ → ℝ) (C C₀ t : ℝ) (N₀ : ℕ) (h : ℝ) : Prop where
  right : ∀ u : ℝ, Real.sqrt (tower h) - (|Real.log ‖lam‖| + 1) ≤ u → u ≤ 4 * tower h + |Real.log ‖lam‖| →
    0 ≤ u ∧ |height u - h| ≤ serr e (⌊h⌋₊ - 1)
  long : ∀ n ≥ N₀, (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam n‖) →
    tower (h - 2) / 2 ≤ Real.log ‖orb lam n‖
  left : ∀ m ≥ N₀, (tower h ^ (1 / 8 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ∨
      tower h ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam (m + 1)‖) → ((m + 1 : ℕ) : ℝ) ≤ 4 * tower h + C₀ →
    ∀ x : ℝ, Real.sqrt (tower h) ≤ x → x ≤ 4 * tower h → bsum lam m ≤ x → x ≤ bsum lam (m + 1) →
    ∀ u : ℝ, Real.sqrt (Real.log ‖orb lam (m + 1)‖) + Real.log ‖lam‖ ≤ u →
      u ≤ Real.log ‖orb lam (m + 1)‖ + Real.log ‖lam‖ →
        |height (Real.exp u) - (h - del)| ≤ 2 * serr e (⌊h⌋₊ - 1)
  small : 1 ≤ tower (h - 2) / 2 ∧ C * Real.exp (-Real.sqrt (tower (h - 2) / 2)) ≤ 1 / 2 ∧
    1 / Real.sqrt (tower (h - 2) / 2) ≤ serr e (⌊h⌋₊ - 1)
  big : 50 ≤ tower h ∧ C₀ ≤ tower h ∧ tower (h - 2) / 2 ≤ tower h
  fine : serr e (⌊h⌋₊ - 1) ≤ t
  three : 3 ≤ h

set_option maxHeartbeats 1600000 in
/-- One step of the induction. -/
theorem phase_step {lam : ℂ} (h : Escaping lam) {del : ℚ} (hd1 : (-1 : ℝ) ≤ del) {c : ℝ} {e : ℕ → ℝ}
    (he : Summable e) {C C₀ X g t q A h₀ : ℝ} {N₀ : ℕ} (hg : 0 < g) (hA : 0 ≤ A) (hC1 : 1 ≤ C)
    (hland : ∀ (m : ℕ) (a : ℂ) (B : Set ℂ) (p : ℝ), MeasurableSet B → 0 ≤ p → p ≤ 1 →
      C * Real.exp (a.re + bsum lam m) ≤ 1 / 2 →
      (∀ a' : ℂ, a'.re = a.re + (Real.log ‖lam‖ + bsum lam (m + 1)) →
        volume (pbox a' ∩ {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B}) ≤ ENNReal.ofReal (2 * Real.pi * p)) →
      volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B})
          ≤ ENNReal.ofReal (2 * Real.pi * (p + 6 * (C * Real.exp (a.re + bsum lam m)))) ∧
      ∀ z ∈ pbox a, ∀ i ≤ m, ‖(expMap lam)^[i + 1] z - orb lam i‖ ≤ C * Real.exp (a.re + bsum lam m))
    (hX : 0 ≤ X) (hw : ∀ i, 1 - X ≤ (orb lam i).re) (hC₀ : |bsum lam N₀| + N₀ + 1 ≤ C₀)
    (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧ 3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖))
    (hgood : ∀ h' ≥ h₀, Good lam del e C C₀ (min (t / 2) (1 / (16 * del.den))) N₀ h')
    (hbig : ∀ h' ≤ h₀, 1 ≤ A * green (serr e) g h')
    (hsuper : ∀ (h' : ℝ) (n : ℕ), (n : ℝ) ≤ h' → h' ≤ n + 2 →
      (green (serr e) g (h' + (1 - t)) + green (serr e) g (h' - (del + t))) / 2 + q * serr e n
        ≤ green (serr e) g h')
    (hAq : 32 * del.den + 3 * C + 1000 * (C₀ + 20) ≤ A * q) {k : ℕ}
    (ih : ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) → ∀ a : ℂ, s.re ≤ Real.exp a.re →
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offPhase del.den c X) k})
        ≤ ENNReal.ofReal (2 * Real.pi * pbd del.den c (serr e) g A (height (Real.exp a.re))))
    {s : ℂ} (hs : s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) (a₀ : ℂ) (hsa : s.re ≤ Real.exp a₀.re) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offPhase del.den c X) (k + 1)})
      ≤ ENNReal.ofReal (2 * Real.pi * pbd del.den c (serr e) g A (height (Real.exp a₀.re))) := by
  have hpi := Real.pi_pos
  set D := offPhase del.den c X with hD
  have hDm : MeasurableSet D := measurableSet_offPhase _ _ hX
  have hE0 : ∀ k, 0 ≤ serr e k := fun k => (serr_pos e k).le
  have hEs := serr_summable he
  set G := green (serr e) g with hG
  set ρ := Real.exp a₀.re with hρ
  set h' := height ρ with hh'
  have hG0 : ∀ v, 0 ≤ G v := fun v => green_nonneg hE0 g v
  by_cases hcase : 1 ≤ 16 * phase del.den c h' + A * G h'
  · refine (measure_mono inter_subset_left).trans ?_
    rw [volume_pbox, pbd, min_eq_left hcase, mul_one]
  push Not at hcase
  have hph := phase_nonneg del.den c h'
  have hh0 : h₀ ≤ h' := by
    by_contra hcon
    linarith only [hbig h' (not_le.1 hcon).le, hcase, hph]
  -- the data of the step
  have hTρ : tower h' = ρ := tower_height (Real.exp_nonneg _)
  set T := tower (h' - 2) with hT
  set Y := T / 2 with hY
  obtain ⟨hright, hlong, hleft, ⟨hY1, hδ1, hδ2⟩, ⟨hb1, hb2, hb4⟩, hη, hh3⟩ := hgood h' hh0
  rw [hTρ] at hright hlong hleft hb1 hb2 hb4
  set η := serr e (⌊h'⌋₊ - 1) with hηdef
  have hη0 : 0 < η := serr_pos _ _
  have hden : (0 : ℝ) < del.den := by exact_mod_cast del.den_pos
  have hηt : 2 * η ≤ t := by linarith only [hη.trans (min_le_left _ _)]
  have hηN : del.den * η ≤ 1 / 16 := by
    have h1 := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hC₀0 : 0 ≤ C₀ := by linarith only [hC₀, abs_nonneg (bsum lam N₀), (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  have hCb : |bsum lam N₀| ≤ C₀ := by linarith only [hC₀, (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  set δ := C * Real.exp (-Real.sqrt Y) with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith only [hC1]) (Real.exp_pos _)
  -- the bad set
  set β : ℕ → ℝ := fun j => bsum lam (N₀ + j) with hβ
  have hstep : ∀ j, β (j + 1) - β j = Real.log ‖orb lam (N₀ + j + 1)‖ := by
    intro j
    simp only [hβ]
    rw [← add_assoc, bsum_succ]; ring
  have hstep1 : ∀ j, 1 ≤ β (j + 1) - β j := fun j => by
    rw [hstep]; exact one_le_log (hN _ (by omega)).2.1
  set P : ℕ → Prop := fun j => ρ ^ (1 / 8 : ℝ) ≤ ((N₀ + j + 1 : ℕ) : ℝ) ∨
    ρ ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam (N₀ + j + 1)‖ with hP
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hsρ : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  obtain ⟨S, hSm, hSv, hSgood⟩ := exists_bad_set (β := β) (P := P) (X := 4 * ρ) (Y := Y) (C := C₀)
    (q := ρ ^ (1 / 4 : ℝ)) (p := ⌈ρ ^ (1 / 8 : ℝ)⌉₊) (by linarith only [hb2, hρ0]) (by simpa [hβ] using hCb) hY1
    (by positivity) hstep1
    (fun j hj => by
      rw [hstep]
      exact hlong _ (by omega) hj)
    (fun j hj => by
      rw [hstep]
      simp only [hP, not_or, not_le] at hj
      refine ⟨Nat.lt_ceil.2 (lt_of_le_of_lt ?_ hj.1), hj.2.le⟩
      push_cast
      linarith only [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  set S' : Set ℝ := (fun x => -x) ⁻¹' S ∪ Icc (-Real.sqrt ρ) (Real.sqrt ρ) with hS'
  have hS'm : MeasurableSet S' := (measurable_neg hSm).union measurableSet_Icc
  set m := C₀ + ⌈ρ ^ (1 / 8 : ℝ)⌉₊ * ρ ^ (1 / 4 : ℝ) + 2 * (4 * ρ + C₀) / Real.sqrt Y + Real.sqrt Y
      + Real.sqrt (2 * (4 * ρ) + 2 * C₀ + 1) + 2 * Real.sqrt ρ with hm
  have hS'v : volume S' ≤ ENNReal.ofReal m := by
    refine volume_union_le' (by positivity) (by positivity) ?_ ?_
    · rw [show (fun x : ℝ => -x) ⁻¹' S = Neg.neg ⁻¹' S from rfl, Measure.measure_preimage_neg]
      exact hSv
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith only)
  have hs0 : 0 ≤ s.re := by
    rcases hs with rfl | ⟨n, hn, rfl⟩
    · simp
    · exact (hN n hn).1
  set φ := 16 * phase del.den c h' with hφ
  have hφ0 : 0 ≤ φ := mul_nonneg (by norm_num) hph
  have hGanti : Antitone G := green_anti hE0 hEs hg.le
  set K₁ : ℝ := 32 * del.den with hK₁
  have hK10 : 0 ≤ K₁ * η := by positivity
  have hAG1 := mul_nonneg hA (hG0 (h' + (1 - t)))
  have hAG12 := mul_le_mul_of_nonneg_left
    (hGanti (by linarith only [hd1] : h' - (del + t) ≤ h' + (1 - t))) hA
  -- the averaging step
  have key := box_average_bdd (B := visits lam D (k + 1)) (measurableSet_visits lam hDm _) hs0 (a₀ := a₀)
    hb1 hS'm (m := m) (pR := min 1 (φ + K₁ * η + A * G (h' + (1 - t))))
    (pL := min 1 (φ + K₁ * η + A * G (h' - (del + t)) + 6 * δ)) (by positivity) hS'v
    (le_min zero_le_one (by linarith only [hφ0, hK10, hAG1]))
    (min_le_min_left _ (by linarith only [hAG12, hδ0])) (min_le_left _ _) ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := error_arith hY1 hb4 hC₀0 hb2 (ceil_mul_le (by linarith only [hb1] : 1 ≤ ρ))
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 (one_pos.trans_le hY1)
    have e3 : δ ≤ C * η := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hδ2) (by linarith only [hC1])
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hsY (by linarith only [Real.add_one_le_exp (Real.sqrt Y)])
    have e4 : 1000 * (C₀ + 20) / Real.sqrt Y ≤ 1000 * (C₀ + 20) * η := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
    rw [pbd, min_eq_right hcase.le]
    have hfl : 1 ≤ ⌊h'⌋₊ := Nat.le_floor (by push_cast; linarith only [hh3])
    have hn1 : ((⌊h'⌋₊ - 1 : ℕ) : ℝ) = (⌊h'⌋₊ : ℝ) - 1 := by push_cast [Nat.cast_sub hfl]; ring
    refine rat_arith hη0.le e3 (e1.trans e4) (by positivity)
      (hsuper h' (⌊h'⌋₊ - 1) ?_ ?_) hA hAq
    · rw [hn1]; linarith only [Nat.floor_le (by linarith only [hh3] : 0 ≤ h')]
    · rw [hn1]; linarith only [Nat.lt_floor_add_one h']
  · -- boxes on the right
    intro a haS ha0 ha4
    have ha1 : Real.sqrt ρ < a.re := by
      by_contra hcon
      exact haS (Or.inr ⟨by linarith only [hsρ, ha0], not_lt.1 hcon⟩)
    have hsub : pbox a ∩ visits lam D (k + 1) ⊆ (fun z => z + Complex.log lam) ⁻¹'
        (pbox (a + Complex.log lam) ∩ {ζ | (0 : ℂ) + Complex.exp ζ ∈ visits lam D k}) := by
      rintro z ⟨hz, hzv⟩
      have h1 : (expMap lam)^[0 + 1] z ∈ visits lam D k := by
        refine visits_shift hzv fun j hj => ?_
        obtain rfl : j = 0 := by omega
        intro hzD
        have h2 : z.re < -X := hzD.1
        linarith only [hz.1, h2, hX, ha0]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Complex.add_re]; linarith only [hz.1]
      · simp only [Complex.add_re]; linarith only [hz.2.1]
      · simp only [Complex.add_im]; linarith only [hz.2.2.1]
      · simp only [Complex.add_im]; linarith only [hz.2.2.2]
      · change (0 : ℂ) + Complex.exp (z + Complex.log lam) ∈ visits lam D k
        rw [zero_add, Complex.exp_add, Complex.exp_log h.1, mul_comm]
        exact h1
    have h2 := (measure_mono hsub).trans_eq (measure_preimage_add_right volume (Complex.log lam) _)
    have h3 := h2.trans (ih 0 (Or.inl rfl) (a + Complex.log lam) (Real.exp_pos _).le)
    refine h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_min (pbd_le_one _ _ _ _ _ _) ?_)
      (by positivity)))
    have hre : (a + Complex.log lam).re = a.re + Real.log ‖lam‖ := by rw [Complex.add_re, Complex.log_re]
    obtain ⟨u1, u2⟩ := hright (a.re + Real.log ‖lam‖)
      (by linarith only [ha1, neg_abs_le (Real.log ‖lam‖)])
      (by linarith only [ha4, hsa, le_abs_self (Real.log ‖lam‖)])
    rw [hre, height_exp u1]
    have h4 := pbd_le (N := del.den) (c := c) (A := A) (v := h' + 1) (h' := height (a.re + Real.log ‖lam‖) + 1)
      hE0 hEs hg.le hA (by rw [add_sub_add_right_eq_sub]; exact u2) (by linarith only [hηt, hη0] : η ≤ t)
    rw [phase_add_one, show h' + 1 - t = h' + (1 - t) by ring] at h4
    refine h4.trans ?_
    linarith only [hK10]
  · -- boxes on the left
    intro a haS ha0 ha4
    have ha1 : a.re < -Real.sqrt ρ := by
      by_contra hcon
      exact haS (Or.inr ⟨not_lt.1 hcon, by linarith only [hsρ, ha0]⟩)
    obtain ⟨j, hPj, hj1, hj2⟩ := hSgood (-a.re) (by linarith only [ha0]) (by linarith only [ha4])
      (fun hcon => haS (Or.inl hcon))
    rw [hstep] at hj2
    have hj1' : a.re + bsum lam (N₀ + j) ≤ -Real.sqrt Y := by
      have : β j = bsum lam (N₀ + j) := rfl
      linarith only [this, hj1]
    set n := N₀ + j + 1 with hn
    have hβ1 : β (j + 1) = bsum lam n := rfl
    have hj2' : Real.sqrt (Real.log ‖orb lam n‖) ≤ a.re + bsum lam n := by linarith only [hβ1, hj2]
    have hj3' : a.re + bsum lam n ≤ Real.log ‖orb lam n‖ := by
      have h1 := hstep j
      linarith only [h1, hβ1, hj1, Real.sqrt_nonneg Y]
    have hnρ : (n : ℝ) ≤ 4 * ρ + C₀ := by
      have h1 := add_le_of_steps hstep1 j
      have h2 : β 0 = bsum lam N₀ := rfl
      have h3 := neg_abs_le (bsum lam N₀)
      rw [hn]; push_cast
      linarith only [h1, h2, h3, hj1, ha4, hC₀, Real.sqrt_nonneg Y]
    obtain ⟨-, -, m5⟩ := hN n (by omega)
    have hδa : C * Real.exp (a.re + bsum lam (N₀ + j)) ≤ δ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hj1') (by linarith only [hC1])
    set u := a.re + (Real.log ‖lam‖ + bsum lam n) with hu
    have hsn : (orb lam n).re ≤ Real.exp u :=
      m5.trans (Real.exp_le_exp.2 (by linarith only [hu, hj2']))
    obtain ⟨h1, h2⟩ := hland (N₀ + j) a (visits lam D k)
      (pbd del.den c (serr e) g A (height (Real.exp u))) (measurableSet_visits lam hDm k)
      (pbd_nonneg hE0 hA) (pbd_le_one _ _ _ _ _ _) (hδa.trans hδ1)
      (fun a' ha' => by
        have ha'' : a'.re = u := ha'
        rw [← ha'']
        exact ih _ (Or.inr ⟨n, by omega, rfl⟩) a' (by rw [ha'']; exact hsn))
    have hsub : pbox a ∩ visits lam D (k + 1) ⊆
        pbox a ∩ {z | (expMap lam)^[N₀ + j + 2] z ∈ visits lam D k} := by
      rintro z ⟨hz, hzv⟩
      refine ⟨hz, visits_shift (n := N₀ + j + 1) hzv fun i hi => ?_⟩
      intro hzD
      rcases i with _ | i
      · have h4 : 1 / 8 < phase del.den c (height (-z.re)) := hzD.2
        have hz1 : z.re ≤ a.re + 1 := hz.2.1
        have h5 := (hright (-z.re) (by linarith only [hz1, ha1, abs_nonneg (Real.log ‖lam‖)])
          (by linarith only [hz.1, ha4, abs_nonneg (Real.log ‖lam‖)])).2
        have h6 := phase_le del.den c h' (height (-z.re))
        have h7 := mul_le_mul_of_nonneg_left h5 hden.le
        have h8 := mul_nonneg hA (hG0 h')
        linarith only [h4, h6, h7, h8, hηN, hcase]
      · have h3 := (h2 z hz i (by omega)).trans (hδa.trans hδ1)
        have h4 : ((expMap lam)^[i + 1] z).re < -X := hzD.1
        have h5 := hw i
        have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
        rw [Complex.sub_re] at h6
        linarith only [h4, h5, h6]
    rcases le_total 1 (φ + K₁ * η + A * G (h' - (del + t)) + 6 * δ) with h7 | h7
    · rw [min_eq_left h7, mul_one]
      exact (measure_mono inter_subset_left).trans_eq (volume_pbox a)
    · rw [min_eq_right h7]
      refine ((measure_mono hsub).trans h1).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · have h3 := hleft (N₀ + j) (by omega) hPj hnρ (-a.re) (by linarith only [ha1]) (by linarith only [ha4])
          (by linarith only [hj1', Real.sqrt_nonneg Y])
          (by linarith only [hj2', Real.sqrt_nonneg (Real.log ‖orb lam n‖)]) u (by linarith only [hu, hj2'])
          (by linarith only [hu, hj3'])
        have h4 := pbd_le (N := del.den) (c := c) (A := A) (v := h' - del) (h' := height (Real.exp u))
          hE0 hEs hg.le hA h3 hηt
        rw [phase_sub_rat, show h' - del - t = h' - (del + t) by ring] at h4
        refine h4.trans (le_of_eq ?_)
        rw [hK₁]; ring
      · exact mul_le_mul_of_nonneg_left hδa (by norm_num)

/-- The points that are off phase only finitely often have positive measure. -/
theorem volume_onPhase {lam : ℂ} (h : Escaping lam) {del : ℚ} (h1 : (-1 : ℝ) ≤ del) {g κ t : ℝ} (hg : 0 < g)
    (hκ : 0 < κ) (ht : 0 < t) (hrate : (Real.exp (-(g * (1 - t))) + Real.exp (g * (del + t))) / 2 ≤ 1 - κ)
    {e : ℕ → ℝ} (he : Summable e) {N₀ : ℕ} (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧ 3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖))
    (hgood : ∀ C C₀ τ : ℝ, 0 < τ → ∀ᶠ v : ℝ in atTop, Good lam del e C C₀ τ N₀ v)
    (c : ℝ) {X : ℝ} (hX : 0 ≤ X) (hw : ∀ i, 1 - X ≤ (orb lam i).re) :
    volume {z : ℂ | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offPhase del.den c X} ≠ 0 := by
  have hden : (0 : ℝ) < del.den := by exact_mod_cast del.den_pos
  -- the constants
  set q := κ * Real.exp (-(g * 2)) with hq
  have hq0 : 0 < q := mul_pos hκ (Real.exp_pos _)
  obtain ⟨C, hC1, hland⟩ := landing_box h
  set C₀ := |bsum lam N₀| + N₀ + 1 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hE0 := serr_pos e
  have hE0' : ∀ k, 0 ≤ serr e k := fun k => (hE0 k).le
  have hEs := serr_summable he
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 (hgood C C₀ (min (t / 2) (1 / (16 * (del.den : ℝ))))
    (lt_min (half_pos ht) (by positivity)))
  have hg0 := green_pos hE0 hEs g h₀
  set W := 32 * del.den + 3 * C + 1000 * (C₀ + 20) with hW
  have hW0 : 0 ≤ W := by positivity
  set A := W / q + 1 / green (serr e) g h₀ with hA
  have hA0 : 0 ≤ A := by positivity
  have hAq : W ≤ A * q := by
    have h3 : W / q * q = W := div_mul_cancel₀ _ hq0.ne'
    have h4 : 0 ≤ 1 / green (serr e) g h₀ * q := by positivity
    rw [hA, add_mul, h3]; linarith only [h4]
  have hbig : ∀ h' ≤ h₀, 1 ≤ A * green (serr e) g h' := by
    intro h' hh'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (green_anti hE0' hEs hg.le hh') hA0)
    have h3 : 1 / green (serr e) g h₀ * green (serr e) g h₀ = 1 := div_mul_cancel₀ _ hg0.ne'
    have h4 : 0 ≤ W / q * green (serr e) g h₀ := by positivity
    rw [hA, add_mul, h3]; linarith only [h4]
  -- the induction
  have hall : ∀ k : ℕ, ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) → ∀ a : ℂ, s.re ≤ Real.exp a.re →
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offPhase del.den c X) k})
        ≤ ENNReal.ofReal (2 * Real.pi * pbd del.den c (serr e) g A (height (Real.exp a.re))) := by
    intro k
    induction k with
    | zero =>
      intro s _ a _
      have : pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offPhase del.den c X) 0} = ∅ := by
        ext z; simp [visits]
      rw [this, measure_empty]
      exact bot_le
    | succ k ih =>
      intro s hs a hsa
      exact phase_step h h1 he hg hA0 hC1 hland hX hw le_rfl hN hh₀ hbig
        (fun h' n h3 h4 => green_super hE0' hEs hg hrate hκ.le h3 h4) hAq ih hs a hsa
  -- a box where the bound is less than one
  have hlim : Tendsto (fun j : ℕ => (c + j) / del.den) atTop atTop :=
    (tendsto_atTop_add_const_left _ c tendsto_natCast_atTop_atTop).atTop_div_const hden
  have hAg : Tendsto (fun v => A * green (serr e) g v) atTop (𝓝 0) := by
    simpa using (green_tendsto hE0' hEs hg).const_mul A
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (hAg.eventually_lt_const one_pos)).and
    (hlim.eventually_ge_atTop 1)).exists
  set H := (c + j) / del.den with hH
  set a : ℂ := ((tower (H - 1) : ℝ) : ℂ) with ha
  have hH1 : 0 ≤ H - 1 := by linarith only [hj2]
  have hheight : height (Real.exp a.re) = H := by
    rw [ha, Complex.ofReal_re, height_exp (tower_nonneg hH1), height_tower _ hH1]; ring
  have hlt : pbd del.den c (serr e) g A (height (Real.exp a.re)) < 1 := by
    rw [hheight]
    refine (min_le_right _ _).trans_lt ?_
    rw [hH, phase_eq_zero del.den_nz c j, mul_zero, zero_add]
    exact hj1
  set B : ℕ → Set ℂ := fun k => pbox a ∩ {ζ | (0 : ℂ) + Complex.exp ζ ∈ visits lam (offPhase del.den c X) k}
    with hB
  have hBmono : Monotone B := fun k l hkl z hz => ⟨hz.1, visits_mono lam _ hkl hz.2⟩
  have hBvol : volume (⋃ k, B k)
      ≤ ENNReal.ofReal (2 * Real.pi * pbd del.den c (serr e) g A (height (Real.exp a.re))) := by
    rw [hBmono.measure_iUnion]
    exact iSup_le fun k => hall k 0 (Or.inl rfl) a (Real.exp_pos _).le
  -- if almost every point were off phase infinitely often, the bound would fail
  intro hnull
  have hvis : ∀ᵐ z : ℂ, ∃ k, z ∈ visits lam (offPhase del.den c X) k := by
    have h3 : ∀ᵐ z : ℂ, z ∉ {z : ℂ | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offPhase del.den c X} :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [h3] with z hz
    by_contra hcon
    push Not at hcon
    exact hz (Eventually.of_forall fun n hn => hcon (n + 1) ⟨n, Nat.lt_succ_self n, hn⟩)
  have hexp := MeasureTheory.QuasiMeasurePreserving.ae
    (expMap_quasiMeasurePreserving (one_ne_zero : (1 : ℂ) ≠ 0)) hvis
  have hle : volume (pbox a) ≤ volume (⋃ k, B k) := by
    refine measure_mono_ae ?_
    filter_upwards [hexp] with ζ hζ hζa
    obtain ⟨k, hk⟩ := hζ
    refine mem_iUnion.2 ⟨k, hζa, ?_⟩
    change (0 : ℂ) + Complex.exp ζ ∈ visits lam (offPhase del.den c X) k
    rw [zero_add]
    simpa [expMap] using hk
  have hfin := hle.trans hBvol
  rw [volume_pbox, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (pbd_nonneg hE0' hA0))] at hfin
  have h5 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
  linarith only [hfin, h5]

/-- If all large heights are good, the map is not ergodic. -/
theorem not_ergodic_of_good {lam : ℂ} (h : Escaping lam) {del : ℚ} (h1 : (-1 : ℝ) ≤ del) {g κ t : ℝ} (hg : 0 < g)
    (hκ : 0 < κ) (ht : 0 < t) (hrate : (Real.exp (-(g * (1 - t))) + Real.exp (g * (del + t))) / 2 ≤ 1 - κ)
    {e : ℕ → ℝ} (he : Summable e) {N₀ : ℕ} (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧ 3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖))
    (hgood : ∀ C C₀ τ : ℝ, 0 < τ → ∀ᶠ v : ℝ in atTop, Good lam del e C C₀ τ N₀ v) :
    ¬ IsErgodic (expMap lam) := by
  -- the singular orbit is bounded to the left
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, ∀ n, c₁ ≤ (orb lam n).re := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_orb_re h).eventually_ge_atTop 0)
    refine ⟨-∑ i ∈ Finset.range N, |(orb lam i).re|, fun n => ?_⟩
    have h3 : 0 ≤ ∑ i ∈ Finset.range N, |(orb lam i).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases lt_or_ge n N with hn | hn
    · have h4 := Finset.single_le_sum (f := fun i => |(orb lam i).re|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      have h5 := neg_abs_le (orb lam n).re
      linarith only [h4, h5]
    · linarith only [hN n hn, h3]
  set X := max 0 (1 - c₁) with hX
  have hX0 : 0 ≤ X := le_max_left _ _
  have hw : ∀ i, 1 - X ≤ (orb lam i).re := fun i => by
    linarith only [hc₁ i, le_max_right 0 (1 - c₁), hX]
  intro herg
  set E : ℝ → Set ℂ := fun c => {z | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offPhase del.den c X} with hE
  have hfull : ∀ c, volume (E c)ᶜ = 0 := by
    intro c
    refine (herg (E c) ?_ ?_).resolve_left (volume_onPhase h h1 hg hκ ht hrate he hN hgood c hX0 hw)
    · have h3 : E c = ⋃ N : ℕ, ⋂ n ≥ N, (expMap lam)^[n] ⁻¹' (offPhase del.den c X)ᶜ := by
        ext z; simp [hE, eventually_atTop]
      rw [h3]
      exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurable_iterate lam n (measurableSet_offPhase _ _ hX0).compl
    · ext z
      change (∀ᶠ n : ℕ in atTop, (expMap lam)^[n] (expMap lam z) ∉ offPhase del.den c X) ↔
        ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offPhase del.den c X
      have h4 := eventually_map (m := fun n : ℕ => n + 1) (f := atTop)
        (P := fun n => (expMap lam)^[n] z ∉ offPhase del.den c X)
      rw [map_add_atTop_eq_nat 1] at h4
      exact h4.symm
  have hfalse : ∀ᵐ _ : ℂ, False := by
    filter_upwards [ae_far_left h, measure_eq_zero_iff_ae_notMem.1 (hfull 0),
      measure_eq_zero_iff_ae_notMem.1 (hfull (1 / 2))] with z hz h3 h4
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hz X).and_eventually ((not_not.1 h3).and (not_not.1 h4))).exists
    exact phase_half (not_lt.1 fun h5 => hn2 ⟨hn1, h5⟩) (not_lt.1 fun h5 => hn3 ⟨hn1, h5⟩)
  exact hfalse.exists.elim fun _ => id

end ExpEscape
