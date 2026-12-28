import Solutions.ExpEscape_Passage
import Solutions.ExpEscape_BadSet
import Solutions.ExpEscape_Closing
import Solutions.ExpEscape_Dichotomy

/-! Theorem A(ii): above the critical speed the map is not recurrent.

We fix a small closed disc `D` away from the singular orbit. A point `s + e^ζ`, with `ζ` in a box of
size about one, visits `D` before time `k` with probability at most `c (log H(e^u))^(-κ)`, where `u` is
the real part of the box and `H` the height. The bound does not depend on `k`. The proof is by
induction on `k`: a step to the right raises the height by one, a passage near the singular orbit
lowers it by a little less than one, and each happens about half of the time. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- The points that visit `D` before time `k`. -/
def visits (lam : ℂ) (D : Set ℂ) (k : ℕ) : Set ℂ := {z | ∃ j < k, (expMap lam)^[j] z ∈ D}

theorem measurable_iterate (lam : ℂ) (n : ℕ) : Measurable ((expMap lam)^[n]) := by
  have : Measurable (expMap lam) := by unfold expMap; fun_prop
  exact this.iterate _

theorem measurableSet_visits (lam : ℂ) {D : Set ℂ} (hD : MeasurableSet D) (k : ℕ) :
    MeasurableSet (visits lam D k) := by
  have h : visits lam D k = ⋃ j ∈ Finset.range k, (expMap lam)^[j] ⁻¹' D := by
    ext z; simp [visits]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun j _ => measurable_iterate lam j hD

theorem visits_mono (lam : ℂ) (D : Set ℂ) : Monotone (visits lam D) :=
  fun _ _ hkl _ ⟨j, hj, h⟩ => ⟨j, hj.trans_le hkl, h⟩

theorem visits_shift {lam : ℂ} {D : Set ℂ} {k n : ℕ} {z : ℂ} (hz : z ∈ visits lam D (k + 1))
    (hn : ∀ j ≤ n, (expMap lam)^[j] z ∉ D) : (expMap lam)^[n + 1] z ∈ visits lam D k := by
  obtain ⟨j, hj, h⟩ := hz
  have hnj : n < j := by
    by_contra hcon
    exact hn j (not_lt.1 hcon) h
  refine ⟨j - (n + 1), by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rwa [Nat.sub_add_cancel (by omega)]

/-- The bound for the probability of a visit. -/
noncomputable def prob (Θ : ℝ → ℝ) (k h₀ u : ℝ) : ℝ :=
  open Classical in
  if h₀ ≤ ht Θ (Real.exp u) then Real.log h₀ ^ k * Real.log (ht Θ (Real.exp u)) ^ (-k) else 1

theorem one_le_log {v : ℝ} (hv : 3 ≤ v) : 1 ≤ Real.log v := by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_three]

theorem prob_const {k h₀ : ℝ} (hh : 3 ≤ h₀) : Real.log h₀ ^ k * Real.log h₀ ^ (-k) = 1 := by
  have := one_le_log hh
  rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]

theorem prob_le {Θ : ℝ → ℝ} {k h₀ u v : ℝ} (hk : 0 < k) (hh : 3 ≤ h₀) (hv : 3 ≤ v)
    (h : v ≤ ht Θ (Real.exp u)) : prob Θ k h₀ u ≤ Real.log h₀ ^ k * Real.log v ^ (-k) := by
  have h1 := one_le_log hh
  have h2 := one_le_log hv
  have h3 : 0 ≤ Real.log h₀ ^ k := by positivity
  unfold prob
  split_ifs with h4
  · refine mul_le_mul_of_nonneg_left ?_ h3
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (Real.log_le_log (by linarith) h) (by linarith)
  · rw [← prob_const (k := k) hh]
    refine mul_le_mul_of_nonneg_left ?_ h3
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (Real.log_le_log (by linarith) (by linarith)) (by linarith)

theorem prob_nonneg {Θ : ℝ → ℝ} {k h₀ u : ℝ} (hh : 3 ≤ h₀) : 0 ≤ prob Θ k h₀ u := by
  have h1 := one_le_log hh
  unfold prob
  split_ifs with h4
  · have := one_le_log (hh.trans h4)
    positivity
  · exact zero_le_one

theorem prob_le_one {Θ : ℝ → ℝ} {k h₀ u : ℝ} (hk : 0 < k) (hh : 3 ≤ h₀) : prob Θ k h₀ u ≤ 1 := by
  by_cases h4 : h₀ ≤ ht Θ (Real.exp u)
  · exact (prob_le hk hh hh h4).trans_eq (prob_const hh)
  · unfold prob; rw [if_neg h4]

/-- All errors of the averaging step have the same order. -/
theorem error_arith {ρ Y C₀ t : ℝ} (hY : 1 ≤ Y) (hYρ : Y ≤ ρ) (hC0 : 0 ≤ C₀) (hCρ : C₀ ≤ ρ)
    (ht : t ≤ 2 * Real.sqrt ρ) :
    1000 * (1 + (C₀ + t + 2 * (4 * ρ + C₀) / Real.sqrt Y + Real.sqrt Y
      + Real.sqrt (2 * (4 * ρ) + 2 * C₀ + 1) + 2 * Real.sqrt ρ)) / ρ
      ≤ 1000 * (C₀ + 20) / Real.sqrt Y := by
  have hρ1 : 1 ≤ ρ := hY.trans hYρ
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.2 hY
  have hsρ : Real.sqrt Y ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hYρ
  have hρs : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt (by linarith)
  have hρ1' : 1 ≤ Real.sqrt ρ := Real.one_le_sqrt.2 hρ1
  set g := ρ / Real.sqrt Y with hg
  have g1 : Real.sqrt ρ ≤ g := by
    rw [hg, le_div_iff₀ hs]
    calc Real.sqrt ρ * Real.sqrt Y ≤ Real.sqrt ρ * Real.sqrt ρ := by gcongr
      _ = ρ := hρs
  have g2 : 1 ≤ g := hρ1'.trans g1
  have g3 : 2 * (4 * ρ + C₀) / Real.sqrt Y ≤ 10 * g := by
    rw [hg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have g4 : Real.sqrt (2 * (4 * ρ) + 2 * C₀ + 1) ≤ 4 * Real.sqrt ρ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have g5 : C₀ ≤ C₀ * g := le_mul_of_one_le_right hC0 g2
  rw [div_le_iff₀ (by linarith)]
  have e : 1000 * (C₀ + 20) / Real.sqrt Y * ρ = 1000 * (C₀ + 20) * g := by rw [hg]; ring
  rw [e]
  nlinarith

theorem ceil_mul_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (⌈ρ ^ (1 / 8 : ℝ)⌉₊ : ℝ) * ρ ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt ρ := by
  have h0 : 0 < ρ := by linarith
  have h1 : 1 ≤ ρ ^ (1 / 8 : ℝ) := Real.one_le_rpow hρ (by norm_num)
  have h2 : (⌈ρ ^ (1 / 8 : ℝ)⌉₊ : ℝ) ≤ 2 * ρ ^ (1 / 8 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ ^ (1 / 8 : ℝ))]
  calc (⌈ρ ^ (1 / 8 : ℝ)⌉₊ : ℝ) * ρ ^ (1 / 4 : ℝ) ≤ 2 * ρ ^ (1 / 8 : ℝ) * ρ ^ (1 / 4 : ℝ) := by gcongr
    _ = 2 * ρ ^ (3 / 8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add h0]; norm_num
    _ ≤ 2 * ρ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)) (by norm_num)
    _ = _ := by rw [Real.sqrt_eq_rpow]

/-- Everything that is needed of a large height `Θ h`. Here `ρ = tower h` and
`Y = tower (h - 2) / 2`. -/
structure Large (Θ : ℝ → ℝ) (K : ℝ) (lam : ℂ) (b b' κ C C₀ M r : ℝ) (h : ℝ) : Prop where
  close : 3 ≤ leftStep b' (Θ h) ∧ leftStep b' (Θ h) ≤ Θ h + 1 - K * (6 / tower (h - 2)) ∧
    (Real.log (Θ h + 1 - K * (6 / tower (h - 2))) ^ (-κ) + Real.log (leftStep b' (Θ h)) ^ (-κ)) / 2
      + (4 * C + 1000 * (C₀ + 20)) / Real.sqrt (tower (h - 2) / 2) ≤ Real.log (Θ h) ^ (-κ)
  right : Θ h + 1 - K * (6 / tower (h - 2)) ≤
    ht Θ (Real.exp (Real.sqrt (tower h) + Real.log ‖lam‖))
  left : ∀ (n : ℕ) (A : ℝ), 0 < A → leftStep b (ht Θ n) ≤ ht Θ A →
    (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) →
      tower (h - 2) / 2 ≤ Real.log A ∧
      leftStep b' (Θ h) ≤ ht Θ (Real.exp (Real.sqrt (Real.log A) + Real.log ‖lam‖))
  small : 1 ≤ tower (h - 2) / 2 ∧ C * Real.exp (-Real.sqrt (tower (h - 2) / 2)) ≤ 1 / 2 ∧
    C * Real.exp (-Real.sqrt (tower (h - 2) / 2)) ≤ r / 2
  big : 50 ≤ tower h ∧ C₀ ≤ tower h ∧ M + 1 < Real.sqrt (tower h) ∧ tower (h - 2) / 2 ≤ tower h
  three : 3 ≤ Θ h

theorem eventually_large {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) (lam : ℂ) {b b' κ C C₀ r : ℝ} (M : ℝ) (hb' : 1 < b') (hbb : b' < b)
    (hκ : 0 < κ) (hκb : κ < b' - 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∀ᶠ h : ℝ in atTop, Large Θ K lam b b' κ C C₀ M r h := by
  have hY : Tendsto (fun h : ℝ => tower (h - 2) / 2) atTop atTop :=
    (tower_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).atTop_div_const two_pos
  have hsq : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have he : Tendsto (fun h : ℝ => C * Real.exp (-Real.sqrt (tower (h - 2) / 2))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hsq.comp hY)).const_mul C)
  filter_upwards [closing hΘ hκ hκb (by positivity : 0 ≤ 4 * C + 1000 * (C₀ + 20)),
    hΘ.right_height (Real.log ‖lam‖), hΘ.left_height hb' hbb (Real.log ‖lam‖), hY.eventually_ge_atTop 1,
    he.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), he.eventually_le_const (half_pos hr),
    tower_tendsto.eventually_ge_atTop 50, tower_tendsto.eventually_ge_atTop C₀,
    (hsq.comp tower_tendsto).eventually_gt_atTop (M + 1), eventually_ge_atTop 3,
    hΘ.tendsto.eventually_ge_atTop 3]
    with h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h12
  refine ⟨h1, h2, h3, ⟨h4, h5, h6⟩, ⟨h7, h8, h9, ?_⟩, h12⟩
  have h11 := tower_strictMonoOn.monotoneOn (a := h - 2) (b := h) (by simp; linarith)
    (by simp; linarith) (by linarith)
  linarith

theorem step_arith {c g₁ g₂ δ F E Z L : ℝ} (hc : 1 ≤ c) (hF : 0 ≤ F) (hE : 0 ≤ E) (hδ : δ ≤ F)
    (hZ : Z ≤ E) (hL : (g₁ + g₂) / 2 + (4 * F + E) ≤ L) :
    Real.pi * (min 1 (c * g₁) + min 1 (c * g₂ + 6 * δ)) + Z ≤ 2 * Real.pi * (c * L) := by
  have hpi := Real.pi_gt_three
  have h1 : min 1 (c * g₁) + min 1 (c * g₂ + 6 * δ) ≤ c * g₁ + c * g₂ + 6 * F := by
    linarith [min_le_right 1 (c * g₁), min_le_right 1 (c * g₂ + 6 * δ)]
  have h2 : 4 * F + E ≤ c * (4 * F + E) := le_mul_of_one_le_left (by positivity) hc
  have h3 : c * ((g₁ + g₂) / 2 + (4 * F + E)) ≤ c * L := by gcongr
  have h4 : (c * g₁ + c * g₂) / 2 + (4 * F + E) ≤ c * L := by linarith
  calc Real.pi * (min 1 (c * g₁) + min 1 (c * g₂ + 6 * δ)) + Z
      ≤ Real.pi * (c * g₁ + c * g₂ + 6 * F) + E := by gcongr
    _ ≤ 2 * Real.pi * ((c * g₁ + c * g₂) / 2 + (4 * F + E)) := by
        have h5 : 0 ≤ Real.pi * F := by positivity
        have h6 : 3 * E ≤ Real.pi * E := by gcongr
        linarith
    _ ≤ 2 * Real.pi * (c * L) := by gcongr

set_option maxHeartbeats 1600000 in
/-- One step of the induction. -/
theorem visits_step {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {lam : ℂ} (h : Escaping lam) {b b' κ C h₀ r : ℝ} {w : ℂ} {N : ℕ}
    (hκ : 0 < κ) (hh₀ : 3 ≤ h₀) (hC1 : 1 ≤ C)
    (hland : ∀ (m : ℕ) (a : ℂ) (B : Set ℂ) (p : ℝ), MeasurableSet B → 0 ≤ p → p ≤ 1 →
      C * Real.exp (a.re + bsum lam m) ≤ 1 / 2 →
      (∀ a' : ℂ, a'.re = a.re + (Real.log ‖lam‖ + bsum lam (m + 1)) →
        volume (pbox a' ∩ {ζ | orb lam (m + 1) + Complex.exp ζ ∈ B}) ≤ ENNReal.ofReal (2 * Real.pi * p)) →
      volume (pbox a ∩ {z | (expMap lam)^[m + 2] z ∈ B})
          ≤ ENNReal.ofReal (2 * Real.pi * (p + 6 * (C * Real.exp (a.re + bsum lam m)))) ∧
      ∀ z ∈ pbox a, ∀ i ≤ m, ‖(expMap lam)^[i + 1] z - orb lam i‖ ≤ C * Real.exp (a.re + bsum lam m))
    (hw : ∀ i, 2 * r ≤ ‖orb lam i - w‖)
    (hN : ∀ n ≥ N, 0 ≤ (orb lam n).re ∧ 3 ≤ ‖orb lam n‖ ∧ leftStep b (ht Θ n) ≤ ht Θ ‖orb lam n‖)
    (hlarge : ∀ h', h₀ ≤ Θ h' → Large Θ K lam b b' κ C |bsum lam N| (‖w‖ + r) r h') {k : ℕ}
    (ih : ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N, s = orb lam n) → ∀ a : ℂ,
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (closedBall w r) k})
        ≤ ENNReal.ofReal (2 * Real.pi * prob Θ κ h₀ a.re))
    {s : ℂ} (hs : s = 0 ∨ ∃ n ≥ N, s = orb lam n) (a₀ : ℂ) :
    volume (pbox a₀ ∩ {ζ | s + Complex.exp ζ ∈ visits lam (closedBall w r) (k + 1)})
      ≤ ENNReal.ofReal (2 * Real.pi * prob Θ κ h₀ a₀.re) := by
  have hpi := Real.pi_pos
  set D := closedBall w r with hD
  have hDm : MeasurableSet D := isClosed_closedBall.measurableSet
  have hDnorm : ∀ z ∈ D, ‖z‖ ≤ ‖w‖ + r := by
    intro z hz
    have h1 := norm_le_norm_add_norm_sub' z w
    have h2 := mem_closedBall_iff_norm.1 hz
    linarith
  by_cases hcase : h₀ ≤ ht Θ (Real.exp a₀.re)
  swap
  · refine (measure_mono inter_subset_left).trans ?_
    rw [volume_pbox]
    unfold prob
    rw [if_neg hcase, mul_one]
  -- the data of the step
  set ρ := Real.exp a₀.re with hρ
  set h' := height ρ with hh'
  have hL := hlarge h' hcase
  have hTρ : tower h' = ρ := tower_height (Real.exp_nonneg _)
  set v' := Θ h' with hv'
  set T := tower (h' - 2) with hT
  set Y := T / 2 with hY
  obtain ⟨⟨hc1, hc2, hc3⟩, hright, hleft, ⟨hY1, hδ1, hδ2⟩, ⟨hb1, hb2, hb3, hb4⟩, hh3⟩ := hL
  rw [hTρ] at hright hleft hb1 hb2 hb3 hb4
  set C₀ := |bsum lam N| with hC₀
  have hC₀0 : 0 ≤ C₀ := abs_nonneg _
  set c := Real.log h₀ ^ κ with hc
  have hc1' : 1 ≤ c := Real.one_le_rpow (one_le_log hh₀) hκ.le
  set δ := C * Real.exp (-Real.sqrt Y) with hδ
  have hδ0 : 0 < δ := by positivity
  set g₁ := Real.log (v' + 1 - K * (6 / T)) ^ (-κ) with hg₁
  set g₂ := Real.log (leftStep b' v') ^ (-κ) with hg₂
  have hl2 := one_le_log hc1
  have hl1 := one_le_log (hc1.trans hc2)
  have hg₁0 : 0 ≤ g₁ := by positivity
  have hg₂0 : 0 ≤ g₂ := by positivity
  have hg12 : g₁ ≤ g₂ := Real.rpow_le_rpow_of_nonpos (by linarith)
    (Real.log_le_log (by linarith) hc2) (by linarith)
  -- the bad set
  set β : ℕ → ℝ := fun j => bsum lam (N + j) with hβ
  have hstep : ∀ j, β (j + 1) - β j = Real.log ‖orb lam (N + j + 1)‖ := by
    intro j
    simp only [hβ]
    rw [← add_assoc, bsum_succ]; ring
  set P : ℕ → Prop := fun j => ρ ^ (1 / 8 : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ) ∨
    ρ ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam (N + j + 1)‖ with hP
  have hPleft : ∀ j, P j → Y ≤ Real.log ‖orb lam (N + j + 1)‖ ∧
      leftStep b' v' ≤ ht Θ (Real.exp (Real.sqrt (Real.log ‖orb lam (N + j + 1)‖) + Real.log ‖lam‖)) := by
    intro j hj
    obtain ⟨_, h2, h3⟩ := hN (N + j + 1) (by omega)
    exact hleft (N + j + 1) _ (by linarith) h3 hj
  obtain ⟨S, hSm, hSv, hSgood⟩ := exists_bad_set (β := β) (P := P) (X := 4 * ρ) (Y := Y) (C := C₀)
    (q := ρ ^ (1 / 4 : ℝ)) (p := ⌈ρ ^ (1 / 8 : ℝ)⌉₊) (by linarith) (by simp [hβ, hC₀]) hY1 (by positivity)
    (fun j => by rw [hstep]; exact one_le_log (hN _ (by omega)).2.1)
    (fun j hj => by rw [hstep]; exact (hPleft j hj).1)
    (fun j hj => by
      rw [hstep]
      simp only [hP, not_or, not_le] at hj
      refine ⟨Nat.lt_ceil.2 (lt_of_le_of_lt ?_ hj.1), hj.2.le⟩
      push_cast
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  set S' : Set ℝ := (fun x => -x) ⁻¹' S ∪ Icc (-Real.sqrt ρ) (Real.sqrt ρ) with hS'
  have hS'm : MeasurableSet S' := (measurable_neg hSm).union measurableSet_Icc
  set m := C₀ + ⌈ρ ^ (1 / 8 : ℝ)⌉₊ * ρ ^ (1 / 4 : ℝ) + 2 * (4 * ρ + C₀) / Real.sqrt Y + Real.sqrt Y
      + Real.sqrt (2 * (4 * ρ) + 2 * C₀ + 1) + 2 * Real.sqrt ρ with hm
  have hρ0 : 0 < ρ := by linarith
  have hS'v : volume S' ≤ ENNReal.ofReal m := by
    refine volume_union_le' (by positivity) (by positivity) ?_ ?_
    · rw [show (fun x : ℝ => -x) ⁻¹' S = Neg.neg ⁻¹' S from rfl, Measure.measure_preimage_neg]
      exact hSv
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hs0 : 0 ≤ s.re := by
    rcases hs with rfl | ⟨n, hn, rfl⟩
    · simp
    · exact (hN n hn).1
  -- the averaging step
  have key := box_average (B := visits lam D (k + 1)) (measurableSet_visits lam hDm _) hs0 (a₀ := a₀)
    hb1 hS'm (m := m) (pR := min 1 (c * g₁)) (pL := min 1 (c * g₂ + 6 * δ)) (by positivity) hS'v
    (le_min zero_le_one (by positivity))
    (min_le_min_left _ (by nlinarith [mul_le_mul_of_nonneg_left hg12 (by linarith : 0 ≤ c)]))
    (min_le_left _ _) ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := error_arith hY1 hb4 hC₀0 hb2 (ceil_mul_le (by linarith : 1 ≤ ρ))
    have e2 : prob Θ κ h₀ a₀.re = c * Real.log v' ^ (-κ) := by
      unfold prob; rw [if_pos hcase]; rfl
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 (by linarith)
    have e3 : δ ≤ C / Real.sqrt Y := by
      rw [hδ, le_div_iff₀ hsY, mul_assoc]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith [Real.add_one_le_exp (Real.sqrt Y)]
    rw [e2]
    have e6 : (4 * C + 1000 * (C₀ + 20)) / Real.sqrt Y
        = 4 * (C / Real.sqrt Y) + 1000 * (C₀ + 20) / Real.sqrt Y := by ring
    rw [e6] at hc3
    exact step_arith hc1' (by positivity) (by positivity) e3 e1 hc3
  · -- boxes on the right
    intro a haS ha0
    have ha1 : Real.sqrt ρ < a.re := by
      by_contra hcon
      exact haS (Or.inr ⟨by linarith [Real.sqrt_nonneg ρ], not_lt.1 hcon⟩)
    have hsub : pbox a ∩ visits lam D (k + 1) ⊆ (fun z => z + Complex.log lam) ⁻¹'
        (pbox (a + Complex.log lam) ∩ {ζ | (0 : ℂ) + Complex.exp ζ ∈ visits lam D k}) := by
      rintro z ⟨hz, hzv⟩
      have h1 : (expMap lam)^[0 + 1] z ∈ visits lam D k := by
        refine visits_shift hzv fun j hj => ?_
        obtain rfl : j = 0 := by omega
        intro hzD
        have h2 := hDnorm z hzD
        have h3 := (abs_le.1 (Complex.abs_re_le_norm z)).2
        linarith [hz.1]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Complex.add_re]; linarith [hz.1]
      · simp only [Complex.add_re]; linarith [hz.2.1]
      · simp only [Complex.add_im]; linarith [hz.2.2.1]
      · simp only [Complex.add_im]; linarith [hz.2.2.2]
      · change (0 : ℂ) + Complex.exp (z + Complex.log lam) ∈ visits lam D k
        rw [zero_add, Complex.exp_add, Complex.exp_log h.1, mul_comm]
        exact h1
    have h2 := (measure_mono hsub).trans_eq (measure_preimage_add_right volume (Complex.log lam) _)
    have h3 := h2.trans (ih 0 (Or.inl rfl) (a + Complex.log lam))
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (le_min (prob_le_one hκ hh₀) ?_) (by positivity)
    refine prob_le hκ hh₀ (hc1.trans hc2) (hright.trans (hΘ.ht_mono (Real.exp_nonneg _) ?_))
    rw [Complex.add_re, Complex.log_re]
    exact Real.exp_le_exp.2 (by linarith)
  · -- boxes on the left
    intro a haS ha0 ha4
    have ha1 : a.re < -Real.sqrt ρ := by
      by_contra hcon
      exact haS (Or.inr ⟨not_lt.1 hcon, by linarith [Real.sqrt_nonneg ρ]⟩)
    obtain ⟨j, hPj, hj1, hj2⟩ := hSgood (-a.re) (by linarith) (by linarith)
      (fun hcon => haS (Or.inl hcon))
    rw [hstep] at hj2
    obtain ⟨hp1, hp2⟩ := hPleft j hPj
    have hj1' : a.re + bsum lam (N + j) ≤ -Real.sqrt Y := by
      have : β j = bsum lam (N + j) := rfl
      linarith
    have hj2' : Real.sqrt (Real.log ‖orb lam (N + j + 1)‖) ≤ a.re + bsum lam (N + j + 1) := by
      have : β (j + 1) = bsum lam (N + j + 1) := rfl
      linarith
    have hδa : C * Real.exp (a.re + bsum lam (N + j)) ≤ δ := by
      rw [hδ]; gcongr
    obtain ⟨h1, h2⟩ := hland (N + j) a (visits lam D k)
      (prob Θ κ h₀ (a.re + (Real.log ‖lam‖ + bsum lam (N + j + 1)))) (measurableSet_visits lam hDm k)
      (prob_nonneg hh₀) (prob_le_one hκ hh₀) (hδa.trans hδ1)
      (fun a' ha' => by rw [← ha']; exact ih _ (Or.inr ⟨N + j + 1, by omega, rfl⟩) a')
    have hsub : pbox a ∩ visits lam D (k + 1) ⊆
        pbox a ∩ {z | (expMap lam)^[N + j + 2] z ∈ visits lam D k} := by
      rintro z ⟨hz, hzv⟩
      refine ⟨hz, visits_shift (n := N + j + 1) hzv fun i hi => ?_⟩
      intro hzD
      rcases i with _ | i
      · have h4 := hDnorm z hzD
        have h3 := (abs_le.1 (Complex.abs_re_le_norm z)).1
        linarith [hz.2.1]
      · have h3 := (h2 z hz i (by omega)).trans (hδa.trans hδ2)
        have h4 := mem_closedBall_iff_norm.1 hzD
        have h5 := hw i
        have h6 := norm_sub_le_norm_sub_add_norm_sub (orb lam i) ((expMap lam)^[i + 1] z) w
        rw [norm_sub_rev (orb lam i) ((expMap lam)^[i + 1] z)] at h6
        linarith
    rcases le_total 1 (c * g₂ + 6 * δ) with h7 | h7
    · rw [min_eq_left h7, mul_one]
      exact (measure_mono inter_subset_left).trans_eq (volume_pbox a)
    · rw [min_eq_right h7]
      refine ((measure_mono hsub).trans h1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h8 : prob Θ κ h₀ (a.re + (Real.log ‖lam‖ + bsum lam (N + j + 1))) ≤ c * g₂ := by
        refine prob_le hκ hh₀ hc1 (hp2.trans (hΘ.ht_mono (Real.exp_nonneg _) ?_))
        exact Real.exp_le_exp.2 (by linarith)
      gcongr

/-- Theorem A(ii) for the height `Θ ∘ H`. -/
theorem theorem_A_ii_height {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : 1 < b)
    (hH : ∀ᶠ n : ℕ in atTop,
      ht Θ n - 1 + 1 / ht Θ n + b / (ht Θ n * Real.log (ht Θ n)) ≤ ht Θ ‖orb lam n‖) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  refine (dichotomy lam h).resolve_left fun hrec => ?_
  -- a disc away from the singular orbit
  obtain ⟨w, hwP⟩ : ∃ w, w ∉ range (orb lam) := by
    by_contra hcon
    push Not at hcon
    have h1 : volume (range (orb lam)) = 0 := (countable_range _).measure_zero _
    rw [eq_univ_of_forall hcon] at h1
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h1
  obtain ⟨R, hR, hRball⟩ := Metric.isOpen_iff.1 (isClosed_range_orb h).isOpen_compl w hwP
  set r := R / 2 with hr
  have hr0 : 0 < r := half_pos hR
  have hw : ∀ i, 2 * r ≤ ‖orb lam i - w‖ := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hRball (mem_ball_iff_norm.2 (by linarith)) ⟨i, rfl⟩
  -- the constants
  obtain ⟨C, hC1, hland⟩ := landing_box h
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  have hre : ∀ᶠ n : ℕ in atTop, 0 ≤ (orb lam n).re := by
    filter_upwards [(h.2.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop ‖lam‖] with n hn
    simp only [Function.comp] at hn
    rw [orb_succ, norm_mul, Complex.norm_exp] at hn
    have h1 : 1 ≤ Real.exp (orb lam n).re := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact Real.one_le_exp_iff.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hre.and ((h.2.eventually_ge_atTop 3).and hH))
  set b' := (1 + b) / 2 with hb'
  set κ := (b' - 1) / 2 with hκ
  have hb'1 : 1 < b' := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h₁, hh₁⟩ := eventually_atTop.1 (eventually_large hΘ lam (b := b) (C := C) (C₀ := |bsum lam N|)
    (‖w‖ + r) hb'1 (by linarith) hκ0 (by linarith : κ < b' - 1) (by linarith) (abs_nonneg _) hr0)
  set h₀ := max (h₁ + 1) 3 with hh₀
  have hh₀3 : 3 ≤ h₀ := le_max_right _ _
  -- the induction
  have hall : ∀ k : ℕ, ∀ s : ℂ, (s = 0 ∨ ∃ n ≥ N, s = orb lam n) → ∀ a : ℂ,
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (closedBall w r) k})
        ≤ ENNReal.ofReal (2 * Real.pi * prob Θ κ h₀ a.re) := by
    intro k
    induction k with
    | zero =>
      intro s _ a
      have : pbox a ∩ {ζ | s + Complex.exp ζ ∈ visits lam (closedBall w r) 0} = ∅ := by
        ext z; simp [visits]
      rw [this, measure_empty]
      exact bot_le
    | succ k ih =>
      intro s hs a
      exact visits_step hΘ h hκ0 hh₀3 hC1 hland hw (fun n hn => ⟨(hN n hn).1, (hN n hn).2.1, (hN n hn).2.2⟩)
        (fun h' hh' => hh₁ h' (hΘ.le_of_le (by linarith) ((le_max_left _ _).trans hh'))) ih hs a
  -- a box where the bound is less than one
  set a : ℂ := ((tower (h₀ + 1) : ℝ) : ℂ) with ha
  have hheight : h₀ + 1 ≤ ht Θ (Real.exp a.re) := by
    rw [ha, Complex.ofReal_re, hΘ.ht_exp (tower_nonneg (by linarith)), hΘ.ht_tower (by linarith),
      hΘ.add_one]
    linarith [(hΘ.near (by linarith : 0 ≤ h₀)).1]
  have hlt : prob Θ κ h₀ a.re < 1 := by
    unfold prob
    rw [if_pos (by linarith)]
    have h1 := one_le_log hh₀3
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left ?_ (by positivity)) (prob_const (k := κ) hh₀3)
    exact Real.rpow_lt_rpow_of_neg (by linarith) (Real.log_lt_log (by linarith) (by linarith)) (by linarith)
  set A : ℕ → Set ℂ := fun k => pbox a ∩ {ζ | (0 : ℂ) + Complex.exp ζ ∈ visits lam (closedBall w r) k} with hA
  have hAmono : Monotone A := fun k l hkl z hz => ⟨hz.1, visits_mono lam _ hkl hz.2⟩
  have hAvol : volume (⋃ k, A k) ≤ ENNReal.ofReal (2 * Real.pi * prob Θ κ h₀ a.re) := by
    rw [hAmono.measure_iUnion]
    exact iSup_le fun k => hall k 0 (Or.inl rfl) a
  -- but almost every point visits the disc
  have hvis : ∀ᵐ z : ℂ, ∃ k, z ∈ visits lam (closedBall w r) k := by
    filter_upwards [hrec.2 (closedBall w r) isClosed_closedBall.measurableSet
      ((measure_ball_pos volume w hr0).trans_le (measure_mono ball_subset_closedBall))] with z hz
    obtain ⟨n, hn⟩ := hz.exists
    exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
  have hexp := MeasureTheory.QuasiMeasurePreserving.ae
    (expMap_quasiMeasurePreserving (one_ne_zero : (1 : ℂ) ≠ 0)) hvis
  have hle : volume (pbox a) ≤ volume (⋃ k, A k) := by
    refine measure_mono_ae ?_
    filter_upwards [hexp] with ζ hζ hζa
    obtain ⟨k, hk⟩ := hζ
    refine mem_iUnion.2 ⟨k, hζa, ?_⟩
    change (0 : ℂ) + Complex.exp ζ ∈ visits lam (closedBall w r) k
    rw [zero_add]
    simpa [expMap] using hk
  have hfin := hle.trans hAvol
  rw [volume_pbox, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (prob_nonneg hh₀3))] at hfin
  nlinarith [Real.pi_pos]

/-- Theorem A(ii). -/
theorem theorem_A_ii (lam : ℂ) (b : ℝ) (h : Escaping lam) (hb : 1 < b)
    (hH : ∀ᶠ n : ℕ in atTop,
      height n - 1 + 1 / height n + b / (height n * Real.log (height n)) ≤ height ‖orb lam n‖) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} :=
  theorem_A_ii_height rescaling_id lam b h hb hH

end ExpEscape
