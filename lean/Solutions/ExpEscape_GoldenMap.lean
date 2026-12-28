import Solutions.ExpEscape_SnapSpeed
import Solutions.ExpEscape_Labels
import Solutions.ExpEscape_PhaseStep

/-! Theorem D: a map that escapes at the regular speed with the golden shift `δ = (√5 - 1) / 2`, with an
error `O(e^{-H(n)})`, and is not ergodic. So Theorem B(ii) fails under condition (G) alone.

The singular orbit follows the labels of `ExpEscape_Golden`. A point is *off label* if it is far to the
left and its height is not close to a label of type `i`. For `i = 0` and for `i = 1` some points are never
off label. A height is not close to labels of both types, so the two invariant sets are disjoint up to a
null set. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- If the height of the singular orbit grows by at most `1/2` in one step, the centre of the annulus
after a passage is at most the root of the radius. -/
theorem growth_sqrt_of_step {lam : ℂ} (h : Escaping lam)
    (hG : ∀ᶠ n : ℕ in atTop, height ‖orb lam (n + 1)‖ ≤ height ‖orb lam n‖ + 1 / 2) :
    ∀ᶠ n : ℕ in atTop, (orb lam n).re
      ≤ Real.sqrt (Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖)) := by
  set l := Real.log ‖lam‖ with hl
  have hy : Tendsto (fun n : ℕ => Real.log ‖orb lam n‖) atTop atTop := Real.tendsto_log_atTop.comp h.2
  have hy' := hy.comp (tendsto_add_atTop_nat 1)
  have near := near_eventually (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [hG, hy.eventually near, hy'.eventually near, hy.eventually (rpow_third_le l),
    hy.eventually (range_eventually l), hy'.eventually (range_eventually l), hy.eventually_ge_atTop 32,
    hy'.eventually_gt_atTop 1, h.2.eventually_gt_atTop 1,
    (h.2.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 1]
    with n g1 n1 n2 r0 r1 r2 y1 y2 o1 o2
  simp only [Function.comp] at n2 r2 y2 o2
  set y := Real.log ‖orb lam n‖ with hydef
  set y' := Real.log ‖orb lam (n + 1)‖ with hydef'
  have hre : (orb lam n).re = y' - l := orb_re_eq h n
  rw [← Real.exp_half]
  by_contra hcon
  push Not at hcon
  have hy0 : 0 < y := by linarith only [y1]
  have hhalf : y ^ (1 / 8 : ℝ) ≤ (Real.sqrt y + l) / 2 := by
    have h1 : (2 : ℝ) ≤ y ^ (1 / 5 : ℝ) := by
      have h2 : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h2]
      exact Real.rpow_le_rpow (by norm_num) y1 (by norm_num)
    have h3 : y ^ (1 / 8 : ℝ) * y ^ (1 / 5 : ℝ) ≤ y ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hy0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [y1]) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy0.le (1 / 8 : ℝ))
    linarith only [r0, h3, h4]
  have e1 : height ‖orb lam n‖ = height y + 1 := height_log o1
  have e2 : height ‖orb lam (n + 1)‖ = height y' + 1 := height_log o2
  have e3 : height (Real.exp ((Real.sqrt y + l) / 2)) = height ((Real.sqrt y + l) / 2) + 1 :=
    height_exp ((Real.rpow_nonneg hy0.le _).trans hhalf)
  have hyy : Real.sqrt y ≤ y := by
    rw [Real.sqrt_le_left hy0.le]
    nlinarith only [y1]
  have a1 := (abs_le.1 (n1 ((Real.sqrt y + l) / 2) hhalf
    (by linarith only [r1.2.1, r1.2.2, le_abs_self l, hyy]))).1
  have hy2 : y' ^ (1 / 8 : ℝ) ≤ y' ^ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le y2.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
    rw [Real.rpow_one]; nlinarith only [y2]
  have a2 := (abs_le.1 (n2 (y' ^ 2) hy2 le_rfl)).2
  have a4 : height (Real.exp ((Real.sqrt y + l) / 2)) ≤ height (y' ^ 2) :=
    height_mono (Real.exp_nonneg _) (by linarith only [hcon, hre, r2.2.1, neg_abs_le l])
  linarith only [a1, a2, a4, g1, e1, e2, e3]

/-- Everything that is needed of a large height `h`. Here `ρ = tower h` and `Y = tower (h - 2) / 2`. -/
structure Fit (lam : ℂ) (C C₀ : ℝ) (N₀ : ℕ) (h : ℝ) : Prop where
  right : ∀ u : ℝ, Real.sqrt (tower h) - (|Real.log ‖lam‖| + 1) ≤ u → u ≤ 4 * tower h + |Real.log ‖lam‖| →
    0 ≤ u ∧ |height u - h| ≤ Real.exp (-(3 * h))
  long : ∀ n ≥ N₀, (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam n‖) →
    tower (h - 2) / 2 ≤ Real.log ‖orb lam n‖
  left : ∀ n ≥ N₀, (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam n‖) →
    (n : ℝ) ≤ 4 * tower h + C₀ → |height n - h| ≤ Real.exp (-(3 * h)) ∧
      ∀ u : ℝ, Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖ ≤ u →
        u ≤ Real.log ‖orb lam n‖ + Real.log ‖lam‖ →
          |height (Real.exp u) - snap (height n)| ≤ Real.exp (-(3 * h))
  small : 1 ≤ tower (h - 2) / 2 ∧ C * Real.exp (-Real.sqrt (tower (h - 2) / 2)) ≤ 1 / 2 ∧
    1 / Real.sqrt (tower (h - 2) / 2) ≤ Real.exp (-(3 * h))
  big : 50 ≤ tower h ∧ C₀ ≤ tower h ∧ tower (h - 2) / 2 ≤ tower h
  ten : 10 ≤ h

theorem abs_gdel : |gdel| = gdel := abs_of_pos (by linarith only [gdel_bounds.1])

theorem eventually_fit {lam : ℂ} {N₀ : ℕ} (hS : ∀ n ≥ N₀, 3 ≤ ‖orb lam n‖ ∧
      |height ‖orb lam n‖ - snap (height n)| ≤ Real.exp (-(4 * height n)) ∧
      |height ‖orb lam n‖ - height n + gdel| ≤ (1 - |gdel|) / 8) (C C₀ : ℝ) :
    ∀ᶠ h : ℝ in atTop, Fit lam C C₀ N₀ h := by
  set l := Real.log ‖lam‖ with hl
  have hd : |gdel| < 1 := by rw [abs_gdel]; linarith only [gdel_bounds.2]
  have hd0 : 0 < 1 - |gdel| := by linarith only [hd]
  have hsh : ∀ c : ℝ, Tendsto (fun h : ℝ => tower (h - c)) atTop atTop := fun c =>
    tower_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hY : Tendsto (fun h : ℝ => tower (h - 2) / 2) atTop atTop := (hsh 2).atTop_div_const two_pos
  have hexp : Tendsto (fun h : ℝ => C * Real.exp (-Real.sqrt (tower (h - 2) / 2))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp hY)).const_mul C)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (range_eventually l)
  filter_upwards [exp_le_tower 2 3 12, exp_le_tower 4 3 12, exp_le_tower 2 6 2,
    tower_tendsto.eventually (range_eventually (-(|l| + 1))), (hsh 2).eventually_ge_atTop Y₀,
    tower_tendsto.eventually_ge_atTop 50, tower_tendsto.eventually_ge_atTop C₀,
    tower_tendsto.eventually_ge_atTop |l|, hexp.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (hsh 2).eventually_ge_atTop (6 / ((1 - |gdel|) / 8)), eventually_ge_atTop 10]
    with h p1 p2 p3 r1 r2 b1 b2 b3 s1 s3 hh
  push_cast at p1 p2 p3
  set η := Real.exp (-(3 * h)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hηe : η * Real.exp (3 * h) = 1 := by rw [hη, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith only [hh])
  have hη1 : η ≤ 1 / 1000 := exp_neg_three_mul_le hh
  have hh0 : 0 ≤ h := by linarith only [hh]
  have hT8 : 8 ≤ tower (h - 2) := by linarith only [p1, he1]
  have hT8' : 8 ≤ tower (h - 4) := by linarith only [p2, he1]
  have hTT : 0 < tower (h - 2) := by linarith only [hT8]
  have hκ : 6 / tower (h - 2) ≤ (1 - |gdel|) / 8 := by
    rw [div_le_iff₀ hTT]
    rwa [div_le_iff₀ (by linarith only [hd0]), mul_comm] at s3
  have q1 : 6 / tower (h - 2) ≤ η / 2 := by
    rw [div_le_iff₀ hTT]
    linarith only [mul_le_mul_of_nonneg_left p1 hη0.le, hηe]
  have q2 : 6 / tower (h - 4) ≤ η / 2 := by
    rw [div_le_iff₀ (by linarith only [hT8'])]
    linarith only [mul_le_mul_of_nonneg_left p2 hη0.le, hηe]
  -- heights near `h`
  have hρ1 : 1 < tower h := by linarith only [b1]
  have hLL : Real.log (Real.log (tower h)) = tower (h - 2) := by
    rw [log_tower (by linarith only [hh]), log_tower (by linarith only [hh])]; congr 1; ring
  have near : ∀ v : ℝ, tower h ^ (1 / 8 : ℝ) ≤ v → v ≤ tower h ^ 2 → |height v - h| ≤ 6 / tower (h - 2) := by
    intro v h1 h2
    have h3 := near_height hρ1 (by rw [hLL]; exact hT8) h1 h2
    rwa [hLL, height_tower h hh0] at h3
  have hρ2 : 50 * tower h ≤ tower h ^ 2 := by nlinarith only [b1]
  refine ⟨?_, ?_, ?_, ⟨by linarith only [hT8], s1, ?_⟩, ⟨b1, b2, ?_⟩, hh⟩
  · intro u hu1 hu2
    have h1 : tower h ^ (1 / 8 : ℝ) ≤ u := by linarith only [r1.1, hu1]
    refine ⟨(Real.rpow_nonneg (by linarith only [hρ1]) _).trans h1, ?_⟩
    linarith only [near u h1 (by linarith only [hu2, b3, hρ2, b1]), q1, hη0]
  · intro n hn hP
    obtain ⟨h3, -, h5⟩ := hS n hn
    linarith only [(long_aux hd (by linarith only [hh]) hT8 hκ h3 h5 hP).2.1, hTT]
  · intro n hn hP hnρ
    obtain ⟨h3, h4, h5⟩ := hS n hn
    obtain ⟨c1, c2, c3⟩ := long_aux hd (by linarith only [hh]) hT8 hκ h3 h5 hP
    set y := Real.log ‖orb lam n‖ with hy
    have a1 : |height n - h| ≤ 6 / tower (h - 2) := by
      rcases le_or_gt (tower h ^ (1 / 8 : ℝ)) (n : ℝ) with h1 | h1
      · exact near n h1 (by linarith only [hnρ, b1, b2, hρ2])
      · have h6 : height n ≤ height (tower h ^ (1 / 8 : ℝ)) := height_mono (Nat.cast_nonneg n) h1.le
        have h7 := near (tower h ^ (1 / 8 : ℝ)) le_rfl (by
          refine (Real.rpow_le_rpow_of_exponent_le hρ1.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
          rw [Real.rpow_one]; linarith only [hρ2, hρ1])
        exact abs_le.2 ⟨by linarith only [c1], by linarith only [h6, (abs_le.1 h7).2]⟩
    refine ⟨by linarith only [a1, q1, hη0], fun u hu1 hu2 => ?_⟩
    obtain ⟨w1, w2, w3⟩ := hY₀ y (r2.trans c2)
    have hy1 : 1 < y := by linarith only [c2, hT8]
    have hLy : tower (h - 4) ≤ Real.log (Real.log y) := by
      have e1 : Real.log (Real.log (tower (h - 2))) = tower (h - 4) := by
        rw [log_tower (by linarith only [hh]), log_tower (by linarith only [hh])]; congr 1; ring
      rw [← e1]
      have h1 : 0 < Real.log (tower (h - 2)) := Real.log_pos (by linarith only [hT8])
      exact Real.log_le_log h1 (Real.log_le_log hTT c2)
    have a3 : |height u - height y| ≤ 6 / tower (h - 4) :=
      (near_height hy1 (hT8'.trans hLy) (w1.trans hu1) (by linarith only [hu2, w2, le_abs_self l])).trans
        (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hT8']) hLy)
    have a4 : Real.exp (-(4 * height n)) ≤ η / 2 := by
      have h6 : Real.exp (-(4 * height n)) ≤ Real.exp (-(3 * h) + -1) :=
        Real.exp_le_exp.2 (by linarith only [(abs_le.1 a1).1, q1, hη1, hh])
      have h7 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
      rw [Real.exp_add] at h6
      linarith only [h6, mul_le_mul_of_nonneg_left h7 hη0.le]
    have e2 : height (Real.exp u) = height u + 1 := height_exp (w3.trans hu1)
    have e3 : height (Real.exp u) - snap (height n) =
        (height u - height y) + (height ‖orb lam n‖ - snap (height n)) := by rw [e2, c3]; ring
    rw [e3]
    linarith only [abs_add_le (height u - height y) (height ‖orb lam n‖ - snap (height n)), a3, a4, h4, q2]
  · have hs : Real.exp (3 * h) ≤ Real.sqrt (tower (h - 2) / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : Real.exp (3 * h) ^ 2 = Real.exp (6 * h) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1]; linarith only [p3]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hs
  · linarith only [tower_mono (by linarith only [hh] : 0 ≤ h - 2) (by linarith only : h - 2 ≤ h), hTT]

/-- The points far to the left whose height is not close to a label of type `i`. -/
def offLab (i : ℤ) (X : ℝ) : Set ℂ := {z | z.re < -X ∧ ¬ OnLab i (height (-z.re))}

theorem measurableSet_offLab (i : ℤ) {X : ℝ} (hX : 0 ≤ X) : MeasurableSet (offLab i X) := by
  have h1 : offLab i X = {z : ℂ | z.re < -X} ∩ {z : ℂ | OnLab i (height (max (-z.re) 0))}ᶜ := by
    ext z
    simp only [offLab, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    refine and_congr_right fun h => ?_
    rw [max_eq_left (by linarith only [h, hX])]
  have h2 : MeasurableSet {v : ℝ | OnLab i v} := by
    have h3 : {v : ℝ | OnLab i v} = ⋃ (r : ℤ) (l : ℕ), {v : ℝ | (l : ℝ) ≤ Real.exp v} ∩
        {v : ℝ | |v - lab i r l| ≤ 1 / (40 * Real.exp v)} := by
      ext v; simp [OnLab]
    rw [h3]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun l => ?_
    exact (measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  rw [h1]
  exact (measurableSet_lt Complex.measurable_re measurable_const).inter
    ((measurable_height.comp Complex.measurable_re.neg) h2).compl

set_option maxHeartbeats 1600000 in
/-- One step of the induction. -/
theorem golden_step {lam : ℂ} (h : Escaping lam) {i : ℤ} (hi : i = 0 ∨ i = 1) {C C₀ X A h₀ : ℝ} {N₀ : ℕ}
    (hC1 : 1 ≤ C)
    (hland : ∀ (m : ℕ) (a : ℂ) (B : Set ℂ) (p : ℝ), MeasurableSet B → 0 ≤ p → p ≤ 1 →
      C * Real.exp (a.re + bsum lam m) ≤ 1 / 2 →
      (∀ a' : ℂ, a'.re = a.re + (Real.log ‖lam‖ + bsum lam (m + 1)) →
        volume (pbox a' ∩ {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B}) ≤ ENNReal.ofReal (2 * Real.pi * p)) →
      volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B})
          ≤ ENNReal.ofReal (2 * Real.pi * (p + 6 * (C * Real.exp (a.re + bsum lam m)))) ∧
      ∀ z ∈ pbox a, ∀ i ≤ m, ‖(expMap lam)^[i + 1] z - orb lam i‖ ≤ C * Real.exp (a.re + bsum lam m))
    (hX : 0 ≤ X) (hw : ∀ i, 1 - X ≤ (orb lam i).re) (hC₀ : |bsum lam N₀| + N₀ + 1 ≤ C₀)
    (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧ 3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.sqrt (Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖)))
    (hfit : ∀ h' ≥ h₀, Fit lam C C₀ N₀ h') (hA : 2 ≤ A)
    (hbig : ∀ h' ≤ h₀, 1 ≤ A * Real.exp (-(h' / 4)))
    (hAq : 100 * (16 + 3 * C + 1000 * (C₀ + 22)) ≤ A) {k : ℕ}
    (ih : ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) → ∀ a : ℂ, s.re ≤ Real.sqrt (Real.exp a.re) →
      ∀ (r : ℤ) (l : ℕ), volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offLab i X) k})
        ≤ ENNReal.ofReal (2 * Real.pi * min 1 (lpot A i r l (height (Real.exp a.re)))))
    {s : ℂ} (hs : s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) (a₀ : ℂ) (hsa : s.re ≤ Real.sqrt (Real.exp a₀.re))
    (r : ℤ) (l : ℕ) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offLab i X) (k + 1)})
      ≤ ENNReal.ofReal (2 * Real.pi * min 1 (lpot A i r l (height (Real.exp a₀.re)))) := by
  have hpi := Real.pi_pos
  set D := offLab i X with hD
  have hDm : MeasurableSet D := measurableSet_offLab _ hX
  have hA0 : 0 ≤ A := by linarith only [hA]
  set ρ := Real.exp a₀.re with hρ
  set h' := height ρ with hh'
  by_cases hcase : 1 ≤ lpot A i r l h'
  · refine (measure_mono inter_subset_left).trans ?_
    rw [volume_pbox, min_eq_left hcase, mul_one]
  push Not at hcase
  have hh0 : h₀ ≤ h' := by
    by_contra hcon
    have h1 := hbig h' (not_le.1 hcon).le
    have h2 : A * Real.exp (-(h' / 4)) ≤ lpot A i r l h' := by
      unfold lpot
      have h3 : 0 ≤ (l : ℝ) * Real.exp (-(h' / 4)) := by positivity
      have h4 := Real.sqrt_nonneg (|h' - lab i r l| * Real.exp h')
      linarith only [h3, h4]
    linarith only [h1, h2, hcase]
  -- the data of the step
  obtain ⟨hl2, hlab⟩ := lpot_lt_one hA hcase
  have hTρ : tower h' = ρ := tower_height (Real.exp_nonneg _)
  set Y := tower (h' - 2) / 2 with hY
  obtain ⟨hright, hlong, hleft, ⟨hY1, hδ1, hδ2⟩, ⟨hb1, hb2, hb4⟩, h10⟩ := hfit h' hh0
  rw [hTρ] at hright hlong hleft hb1 hb2 hb4
  set η := Real.exp (-(3 * h')) with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 1000 := exp_neg_three_mul_le h10
  -- a height close to `h'` is close to the same label
  have hcoef : ∀ v : ℝ, |v - h'| ≤ η → (l : ℝ) + 2 ≤ Real.exp v := fun v hv =>
    hl2.trans (Real.exp_le_exp.2 (by linarith only [(abs_le.1 hv).1, hη1, h10]))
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
  have hsρ1 : Real.sqrt ρ ≤ ρ := Real.sqrt_le_iff.2 ⟨hρ0.le, by nlinarith only [hb1]⟩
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
  have hm0 : 0 ≤ m := by positivity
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
  set w := Real.exp (-(h' / 4)) with hwdef
  set u₁ := Real.exp (-(1 / 4 * (49 / 50))) with hu₁
  set u₂ := Real.exp (1 / 4 * (gdel + 1 / 50)) with hu₂
  set σ := Real.sqrt (|h' - lab i r l| * Real.exp h') with hσ
  set E := Real.exp (-h') with hE
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  -- the averaging step
  have key := box_average_sym (B := visits lam D (k + 1)) (measurableSet_visits lam hDm _) hs0 (a₀ := a₀)
    hb1 hS'm (m := m) (pR := min 1 ((A + l) * w * u₁ + 20 * (σ + E)))
    (pL := min 1 ((A + l + 1) * w * u₂ + 10 * E + 6 * δ)) hm0 hS'v
    (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity)) (min_le_left _ _)
    (min_le_left _ _) ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 (one_pos.trans_le hY1)
    have e1 := error_arith hY1 hb4 hC₀0 hb2 (ceil_mul_le (by linarith only [hb1] : 1 ≤ ρ))
    have e2 : 1000 * (1 + (m + 2 * s.re)) / ρ ≤ 1000 * (C₀ + 22) * η := by
      have f1 : 1000 * (1 + (m + 2 * s.re)) / ρ = 1000 * (1 + m) / ρ + 2000 * (s.re / ρ) := by ring
      have f2 : s.re / ρ ≤ 1 / Real.sqrt Y := by
        rw [div_le_div_iff₀ hρ0 hsY, one_mul]
        calc s.re * Real.sqrt Y ≤ Real.sqrt ρ * Real.sqrt ρ :=
              mul_le_mul hsa (Real.sqrt_le_sqrt hb4) hsY.le hsρ
          _ = ρ := Real.mul_self_sqrt hρ0.le
      have f3 : 1000 * (C₀ + 20) / Real.sqrt Y = 1000 * (C₀ + 20) * (1 / Real.sqrt Y) := by ring
      rw [f3] at e1
      have f4 := mul_le_mul_of_nonneg_left hδ2 (by linarith only [hC₀0] : 0 ≤ 1000 * (C₀ + 22))
      rw [f1]
      linarith only [e1, f2, f4]
    have e3 : δ ≤ C * η := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hδ2) (by linarith only [hC1])
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hsY (by linarith only [Real.add_one_le_exp (Real.sqrt Y)])
    rw [min_eq_right hcase.le]
    exact golden_arith (Nat.cast_nonneg l) (Real.exp_pos _).le hA0 golden_rate (Real.exp_pos _).le
      (Real.exp_le_exp.2 (by linarith only [h10])) (Real.exp_le_exp.2 (by linarith only [h10]))
      (by linarith only [hC1]) (by linarith only [hC₀0]) e2 e3 hAq (by positivity)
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
    have h3 := h2.trans (ih 0 (Or.inl rfl) (a + Complex.log lam) (Real.sqrt_nonneg _) (r + 1) l)
    refine h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_)
      (by positivity)))
    have hre : (a + Complex.log lam).re = a.re + Real.log ‖lam‖ := by rw [Complex.add_re, Complex.log_re]
    obtain ⟨u1, u2⟩ := hright (a.re + Real.log ‖lam‖)
      (by linarith only [ha1, neg_abs_le (Real.log ‖lam‖)])
      (by linarith only [ha4, hsa, hsρ1, le_abs_self (Real.log ‖lam‖)])
    rw [hre, height_exp u1]
    exact lpot_right hA0 h10 (by rw [add_sub_add_right_eq_sub]; exact u2)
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
    have hsn : (orb lam n).re ≤ Real.sqrt (Real.exp u) :=
      m5.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.2 (by linarith only [hu, hj2'])))
    obtain ⟨h1, h2⟩ := hland (N₀ + j) a (visits lam D k)
      (min 1 (lpot A i r (l + 1) (height (Real.exp u)))) (measurableSet_visits lam hDm k)
      (le_min zero_le_one (lpot_nonneg hA0 _ _ _ _)) (min_le_left _ _) (hδa.trans hδ1)
      (fun a' ha' => by
        have ha'' : a'.re = u := ha'
        rw [← ha'']
        exact ih _ (Or.inr ⟨n, by omega, rfl⟩) a' (by rw [ha'']; exact hsn) r (l + 1))
    have hsub : pbox a ∩ visits lam D (k + 1) ⊆
        pbox a ∩ {z | (expMap lam)^[N₀ + j + 2] z ∈ visits lam D k} := by
      rintro z ⟨hz, hzv⟩
      refine ⟨hz, visits_shift (n := N₀ + j + 1) hzv fun i' hi' => ?_⟩
      intro hzD
      rcases i' with _ | i'
      · have hz1 : z.re ≤ a.re + 1 := hz.2.1
        have h5 := (hright (-z.re) (by linarith only [hz1, ha1, abs_nonneg (Real.log ‖lam‖)])
          (by linarith only [hz.1, ha4, abs_nonneg (Real.log ‖lam‖)])).2
        have h6 : (l : ℝ) ≤ Real.exp (height (-z.re)) := by linarith only [hcoef _ h5]
        exact hzD.2 ⟨r, l, h6, label_near h10 hlab h5⟩
      · have h3 := (h2 z hz i' (by omega)).trans (hδa.trans hδ1)
        have h4 : ((expMap lam)^[i' + 1] z).re < -X := hzD.1
        have h5 := hw i'
        have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
        rw [Complex.sub_re] at h6
        linarith only [h4, h5, h6]
    rcases le_total 1 ((A + l + 1) * w * u₂ + 10 * E + 6 * δ) with h7 | h7
    · rw [min_eq_left h7, mul_one]
      exact (measure_mono inter_subset_left).trans_eq (volume_pbox a)
    · rw [min_eq_right h7]
      refine ((measure_mono hsub).trans h1).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add ((min_le_right _ _).trans ?_) ?_) (by positivity)
      · obtain ⟨h3, h4⟩ := hleft n (by omega) hPj hnρ
        have h5 := h4 u (by linarith only [hu, hj2']) (by linarith only [hu, hj3'])
        have h6 : snap (height n) = lab i r (l + 1) := by
          refine snap_eq (height_nonneg (Nat.cast_nonneg n)) hi
            (by push_cast; linarith only [hcoef _ h3]) ?_
          rw [lab_succ, sub_sub_sub_cancel_right]
          exact label_near h10 hlab h3
        rw [h6] at h5
        have h8 : |h' - lab i r l| ≤ 1 / 100 := by
          have h9 := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith only [h10] : 0 ≤ h'))
            (abs_nonneg (h' - lab i r l))
          linarith only [h9, hlab]
        obtain ⟨g1, g2⟩ := abs_le.1 h5
        obtain ⟨g3, g4⟩ := abs_le.1 h8
        rw [lab_succ] at g1 g2
        exact lpot_left hA0 h5 (by linarith only [g1, g4, hη1])
          (by linarith only [g2, g3, hη1, gdel_bounds.1])
      · exact mul_le_mul_of_nonneg_left hδa (by norm_num)

/-- The points that are off label only finitely often have positive measure. -/
theorem volume_onLab {lam : ℂ} (h : Escaping lam) {N₀ : ℕ} (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧
      3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.sqrt (Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖)))
    (hfit : ∀ C C₀ : ℝ, ∀ᶠ v : ℝ in atTop, Fit lam C C₀ N₀ v) {i : ℤ} (hi : i = 0 ∨ i = 1)
    {X : ℝ} (hX : 0 ≤ X) (hw : ∀ i, 1 - X ≤ (orb lam i).re) :
    volume {z : ℂ | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offLab i X} ≠ 0 := by
  -- the constants
  obtain ⟨C, hC1, hland⟩ := landing_box h
  set C₀ := |bsum lam N₀| + N₀ + 1 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 (hfit C C₀)
  set A := 100 * (16 + 3 * C + 1000 * (C₀ + 22)) + Real.exp (h₀ / 4) with hA
  have hAq : 100 * (16 + 3 * C + 1000 * (C₀ + 22)) ≤ A := by linarith only [hA, Real.exp_pos (h₀ / 4)]
  have hA2 : 2 ≤ A := by linarith only [hAq, hC1, hC₀0]
  have hbig : ∀ h' ≤ h₀, 1 ≤ A * Real.exp (-(h' / 4)) := by
    intro h' hh'
    have h1 : Real.exp (h₀ / 4) ≤ A := by linarith only [hA, hC1, hC₀0]
    have h2 : 1 ≤ Real.exp (h₀ / 4) * Real.exp (-(h' / 4)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hh'])
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  -- the induction
  have hall : ∀ k : ℕ, ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N₀, s = orb lam n) → ∀ a : ℂ,
      s.re ≤ Real.sqrt (Real.exp a.re) → ∀ (r : ℤ) (l : ℕ),
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offLab i X) k})
        ≤ ENNReal.ofReal (2 * Real.pi * min 1 (lpot A i r l (height (Real.exp a.re)))) := by
    intro k
    induction k with
    | zero =>
      intro s _ a _ r l
      have : pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (offLab i X) 0} = ∅ := by
        ext z; simp [visits]
      rw [this, measure_empty]
      exact bot_le
    | succ k ih =>
      intro s hs a hsa r l
      exact golden_step h hi hC1 hland hX hw le_rfl hN hh₀ hA2 hbig hAq ih hs a hsa r l
  -- a box where the bound is less than one
  have hlim : Tendsto (fun j : ℕ => (i : ℝ) / 2 + j) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hAg : Tendsto (fun v : ℝ => A * Real.exp (-(v / 4))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul A
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (hAg.eventually_lt_const one_pos)).and
    (hlim.eventually_ge_atTop 1)).exists
  set H := (i : ℝ) / 2 + j with hH
  set a : ℂ := ((tower (H - 1) : ℝ) : ℂ) with ha
  have hH1 : 0 ≤ H - 1 := by linarith only [hj2]
  have hheight : height (Real.exp a.re) = H := by
    rw [ha, Complex.ofReal_re, height_exp (tower_nonneg hH1), height_tower _ hH1]; ring
  set p := min 1 (lpot A i j 0 (height (Real.exp a.re))) with hp
  have hp0 : 0 ≤ p := le_min zero_le_one (lpot_nonneg (by linarith only [hA2]) _ _ _ _)
  have hlt : p < 1 := by
    rw [hp, hheight]
    refine (min_le_right _ _).trans_lt ?_
    have h1 : H - lab i j 0 = 0 := by rw [hH, lab]; push_cast; ring
    rw [lpot, h1]
    simpa using hj1
  set B : ℕ → Set ℂ := fun k => pbox a ∩ {ζ | (0 : ℂ) + Complex.exp ζ ∈ visits lam (offLab i X) k} with hB
  have hBmono : Monotone B := fun k l hkl z hz => ⟨hz.1, visits_mono lam _ hkl hz.2⟩
  have hBvol : volume (⋃ k, B k) ≤ ENNReal.ofReal (2 * Real.pi * p) := by
    rw [hBmono.measure_iUnion]
    exact iSup_le fun k => hall k 0 (Or.inl rfl) a (Real.sqrt_nonneg _) j 0
  -- if almost every point were off label infinitely often, the bound would fail
  intro hnull
  have hvis : ∀ᵐ z : ℂ, ∃ k, z ∈ visits lam (offLab i X) k := by
    have h3 : ∀ᵐ z : ℂ, z ∉ {z : ℂ | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offLab i X} :=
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
    change (0 : ℂ) + Complex.exp ζ ∈ visits lam (offLab i X) k
    rw [zero_add]
    simpa [expMap] using hk
  have hfin := hle.trans hBvol
  rw [volume_pbox, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hp0)] at hfin
  have h5 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
  linarith only [hfin, h5]

/-- If the singular orbit follows the labels, the map is not ergodic. -/
theorem not_ergodic_of_snapped {lam : ℂ} (h : Escaping lam) {N₀ : ℕ} (hN : ∀ n ≥ N₀, 0 ≤ (orb lam n).re ∧
      3 ≤ ‖orb lam n‖ ∧
      (orb lam n).re ≤ Real.sqrt (Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖)))
    (hfit : ∀ C C₀ : ℝ, ∀ᶠ v : ℝ in atTop, Fit lam C C₀ N₀ v) : ¬ IsErgodic (expMap lam) := by
  -- the singular orbit is bounded to the left
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, ∀ n, c₁ ≤ (orb lam n).re := by
    refine ⟨-∑ i ∈ Finset.range N₀, |(orb lam i).re|, fun n => ?_⟩
    have h3 : 0 ≤ ∑ i ∈ Finset.range N₀, |(orb lam i).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases lt_or_ge n N₀ with hn | hn
    · have h4 := Finset.single_le_sum (f := fun i => |(orb lam i).re|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      linarith only [h4, neg_abs_le (orb lam n).re]
    · linarith only [(hN n hn).1, h3]
  set X := max 0 (1 - c₁) with hX
  have hX0 : 0 ≤ X := le_max_left _ _
  have hw : ∀ i, 1 - X ≤ (orb lam i).re := fun i => by
    linarith only [hc₁ i, le_max_right 0 (1 - c₁), hX]
  intro herg
  set E : ℤ → Set ℂ := fun i => {z | ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offLab i X} with hE
  have hfull : ∀ i, i = 0 ∨ i = 1 → volume (E i)ᶜ = 0 := by
    intro i hi
    refine (herg (E i) ?_ ?_).resolve_left (volume_onLab h hN hfit hi hX0 hw)
    · have h3 : E i = ⋃ N : ℕ, ⋂ n ≥ N, (expMap lam)^[n] ⁻¹' (offLab i X)ᶜ := by
        ext z; simp [hE, eventually_atTop]
      rw [h3]
      exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurable_iterate lam n (measurableSet_offLab _ hX0).compl
    · ext z
      change (∀ᶠ n : ℕ in atTop, (expMap lam)^[n] (expMap lam z) ∉ offLab i X) ↔
        ∀ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∉ offLab i X
      have h4 := eventually_map (m := fun n : ℕ => n + 1) (f := atTop)
        (P := fun n => (expMap lam)^[n] z ∉ offLab i X)
      rw [map_add_atTop_eq_nat 1] at h4
      exact h4.symm
  have hfalse : ∀ᵐ _ : ℂ, False := by
    filter_upwards [ae_far_left h, measure_eq_zero_iff_ae_notMem.1 (hfull 0 (Or.inl rfl)),
      measure_eq_zero_iff_ae_notMem.1 (hfull 1 (Or.inr rfl))] with z hz h3 h4
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hz X).and_eventually ((not_not.1 h3).and (not_not.1 h4))).exists
    exact not_onLab_both (height_nonneg (by linarith only [hn1, hX0]))
      (not_not.1 fun h5 => hn2 ⟨hn1, h5⟩) (not_not.1 fun h5 => hn3 ⟨hn1, h5⟩)
  exact hfalse.exists.elim fun _ => id

/-- **Theorem D.** There is an escaping map with `H(|s_n|) = H(n) - δ + O(e^{-H(n)})`, where
`δ = (√5 - 1) / 2` is irrational, that is not ergodic. -/
theorem theorem_D : ∃ lam : ℂ, Escaping lam ∧ ¬ IsErgodic (expMap lam) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |height ‖orb lam n‖ - height n + (Real.sqrt 5 - 1) / 2| ≤ C * Real.exp (-height n) := by
  obtain ⟨lam, h, hS⟩ := exists_snapped
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hclose : ∀ᶠ n : ℕ in atTop, |height ‖orb lam n‖ - height n + gdel| ≤ 2 * Real.exp (-height n) := by
    filter_upwards [hS, hht.eventually_ge_atTop 0] with n h1 h2
    have h3 := snap_near (height n)
    have h4 : 1 / (40 * Real.exp (height n)) ≤ Real.exp (-height n) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_pos (height n)])
    have h5 : Real.exp (-(4 * height n)) ≤ Real.exp (-height n) :=
      Real.exp_le_exp.2 (by linarith only [h2])
    have h6 := abs_add_le (height ‖orb lam n‖ - snap (height n)) (snap (height n) - (height n - gdel))
    rw [show height ‖orb lam n‖ - snap (height n) + (snap (height n) - (height n - gdel))
      = height ‖orb lam n‖ - height n + gdel by ring] at h6
    linarith only [h1, h3, h4, h5, h6]
  have hd0 : 0 < (1 - |gdel|) / 8 := by rw [abs_gdel]; linarith only [gdel_bounds.2]
  have hd8 : (1 - |gdel|) / 8 ≤ 1 / 8 := by linarith only [abs_nonneg gdel]
  have hτ : ∀ᶠ n : ℕ in atTop, |height ‖orb lam n‖ - height n + gdel| ≤ (1 - |gdel|) / 8 := by
    have h1 : Tendsto (fun n : ℕ => 2 * Real.exp (-height n)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hht).const_mul 2
    filter_upwards [hclose, h1.eventually_le_const hd0] with n h2 h3
    exact h2.trans h3
  have hstep : ∀ᶠ n : ℕ in atTop, height ‖orb lam (n + 1)‖ ≤ height ‖orb lam n‖ + 1 / 2 := by
    filter_upwards [hτ, (tendsto_add_atTop_nat 1).eventually hτ, tendsto_natCast_atTop_atTop.eventually
      (near_eventually (show (0 : ℝ) < 1 / 8 by norm_num)), eventually_ge_atTop 2] with n g1 g2 n3 hn2
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have a3 := (abs_le.1 (n3 ((n : ℝ) + 1) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hn2'])
      (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; linarith only))
      (by nlinarith only [hn2']))).2
    have b1 := (abs_le.1 g1).1
    have b2 := (abs_le.1 g2).2
    push_cast at b2
    linarith only [a3, b1, b2, hd8]
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (((tendsto_orb_re h).eventually_ge_atTop 0).and
    ((h.2.eventually_ge_atTop 3).and (hS.and (hτ.and (growth_sqrt_of_step h hstep)))))
  refine ⟨lam, h, ?_, ?_⟩
  · exact not_ergodic_of_snapped h (N₀ := N₀)
      (fun n hn => ⟨(hN n hn).1, (hN n hn).2.1, (hN n hn).2.2.2.2⟩)
      (eventually_fit fun n hn => ⟨(hN n hn).2.1, (hN n hn).2.2.1, (hN n hn).2.2.2.1⟩)
  · obtain ⟨N, hN'⟩ := eventually_atTop.1 hclose
    change ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |height ‖orb lam n‖ - height n + gdel| ≤ C * Real.exp (-height n)
    set F : ℕ → ℝ := fun n => |height ‖orb lam n‖ - height n + gdel| * Real.exp (height n) with hF
    have hF0 : ∀ n, 0 ≤ F n := fun n => by positivity
    refine ⟨2 + ∑ n ∈ Finset.range N, F n, fun n _ => ?_⟩
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, F n := Finset.sum_nonneg fun n _ => hF0 n
    have hen := Real.exp_pos (-height n)
    rcases lt_or_ge n N with hn | hn
    · have h1 := Finset.single_le_sum (f := F) (fun n _ => hF0 n) (Finset.mem_range.2 hn)
      have h2 : |height ‖orb lam n‖ - height n + gdel| = F n * Real.exp (-height n) := by
        rw [hF]; simp only
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) hen.le
    · refine (hN' n hn).trans (mul_le_mul_of_nonneg_right (by linarith only [hsum]) hen.le)

end ExpEscape
