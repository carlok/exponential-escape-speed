import Solutions.ExpEscape_Below
import Solutions.ExpEscape_Omega

/-! Theorem A(i): below the critical speed, `f` is ergodic and recurrent. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- Almost every orbit is infinitely often as far to the left as we like, because it accumulates
at `0`. -/
theorem ae_far_left {lam : ℂ} (h : Escaping lam) :
    ∀ᵐ z : ℂ, ∀ X : ℝ, ∃ᶠ n in atTop, ((expMap lam)^[n] z).re < -X := by
  filter_upwards [lemma_5_3 lam h] with z hz X
  have hl : 0 < ‖lam‖ := norm_pos_iff.2 h.1
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ omegaSet (expMap lam) z :=
    hz (Or.inl ⟨0, subset_closure ⟨0, rfl⟩, rfl⟩)
  have h1 : MapClusterPt ((0 : ℂ) : OnePoint ℂ) atTop
      fun n : ℕ => (((expMap lam)^[n] z : ℂ) : OnePoint ℂ) := h0
  have h2 := (mapClusterPt_iff_frequently.1 h1) _ (OnePoint.isOpenEmbedding_coe.image_mem_nhds.2
    (ball_mem_nhds (0 : ℂ) (show 0 < ‖lam‖ * Real.exp (-X) by exact mul_pos hl (Real.exp_pos _))))
  rw [frequently_atTop] at h2 ⊢
  intro m
  obtain ⟨n, hn, u, hu, hun⟩ := h2 (m + 1)
  rw [OnePoint.coe_injective hun] at hu
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨k, by omega, ?_⟩
  rw [mem_ball_zero_iff, Function.iterate_succ_apply', expMap, norm_mul, Complex.norm_exp] at hu
  exact Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hu hl.le)

theorem orb_re_eq {lam : ℂ} (h : Escaping lam) (n : ℕ) :
    (orb lam n).re = ylen lam n - Real.log ‖lam‖ := by
  rw [ylen, orb_succ, norm_mul, Complex.norm_exp, Real.log_mul (norm_pos_iff.2 h.1).ne'
    (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem tendsto_ylen {lam : ℂ} (h : Escaping lam) : Tendsto (ylen lam) atTop atTop :=
  Real.tendsto_log_atTop.comp (h.2.comp (tendsto_add_atTop_nat 1))

theorem tendsto_orb_re {lam : ℂ} (h : Escaping lam) : Tendsto (fun n => (orb lam n).re) atTop atTop := by
  have h1 : (fun n => (orb lam n).re) = fun n => ylen lam n + -Real.log ‖lam‖ := by
    funext n; rw [orb_re_eq h]; ring
  rw [h1]
  exact tendsto_atTop_add_const_right _ _ (tendsto_ylen h)

set_option maxHeartbeats 1000000 in
/-- Near every point far to the left there is a unit box that is not filled by `Z`. -/
theorem exists_unfilled_box {lam : ℂ} (h : Escaping lam) {Z : Set ℂ} (hZ : MeasurableSet Z)
    (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z) {U θ : ℝ} (hU : 0 ≤ U) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hE : ∀ a : ℂ, U ≤ a.re →
      volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * θ)) :
    ∃ R X q : ℝ, 0 < R ∧ 0 ≤ q ∧ q < 1 ∧ ∀ w : ℂ, w.re < -X → ∃ a : ℂ, pbox a ⊆ closedBall w R ∧
      volume (pbox a ∩ Z) ≤ ENNReal.ofReal (2 * Real.pi * q) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  obtain ⟨C, hC1, hland⟩ := landing_box h
  set l := |Real.log ‖lam‖| with hl
  have hl0 : 0 ≤ l := abs_nonneg _
  have hl1 := neg_abs_le (Real.log ‖lam‖)
  set δ := (1 - θ) / 2 with hδ
  have hδ0 : 0 < δ := by linarith only [hθ1, hδ]
  have hδ1 : δ ≤ 1 / 2 := by linarith only [hθ0, hδ]
  set K := 4000 * (1 + (l + U)) / δ with hK
  have hK1 : 4000 ≤ K := by
    rw [hK, le_div_iff₀ hδ0]
    linarith only [hU, hθ0, hl0, hδ]
  -- boxes about a point of the singular orbit in the right half-plane
  have hs : ∀ s : ℂ, 0 ≤ s.re → ∀ a : ℂ, K ≤ Real.exp a.re →
      volume (pbox a ∩ {ζ | s + Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * (1 - δ / 2)) := by
    intro s hs a ha
    refine (box_average hZ hs (by linarith only [hK1, ha]) (S := Icc 0 (l + U)) measurableSet_Icc (m := l + U) (pR := θ)
      (pL := 1) (add_nonneg hl0 hU) (by rw [Real.volume_Icc, sub_zero]) hθ0 hθ1.le le_rfl ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro a' h1 h2
      have h3 : l + U < a'.re := by
        by_contra hcon
        exact h1 ⟨h2, not_lt.1 hcon⟩
      refine (right_unit h.1 hfZ a').trans (hE _ ?_)
      rw [Complex.add_re, Complex.log_re]
      linarith only [hl1, h3]
    · intro a' _ _ _
      rw [mul_one]
      exact volume_pbox_inter_le a' Z
    · have h1 : 1000 * (1 + (l + U)) / Real.exp a.re ≤ δ / 4 := by
        rw [hK, div_le_iff₀ hδ0] at ha
        rw [div_le_iff₀ (Real.exp_pos _)]
        linarith only [ha]
      have h2 : 3 * δ ≤ Real.pi * δ := mul_le_mul_of_nonneg_right hpi3.le hδ0.le
      have h3 : θ = 1 - 2 * δ := by rw [hδ]; ring
      rw [h3]
      linarith only [hδ0, h1, h2]
  set l₀ := Real.log K + Real.log (24 * C / δ) + l with hl₀
  have hlK : 0 ≤ Real.log K := Real.log_nonneg (by linarith only [hK1])
  have hCδ : 1 ≤ 24 * C / δ := by rw [le_div_iff₀ hδ0]; linarith only [hθ0, hC1, hδ]
  have hlC : 0 ≤ Real.log (24 * C / δ) := Real.log_nonneg hCδ
  have hl₀0 : 0 ≤ l₀ := add_nonneg (add_nonneg hlK hlC) hl0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_ylen h).eventually_ge_atTop (max 1 (2 * l₀))).and
    ((tendsto_orb_re h).eventually_ge_atTop 0))
  have hy : ∀ m ≥ N, 1 ≤ ylen lam m := fun m hm => (le_max_left _ _).trans (hN m hm).1
  refine ⟨l₀ + 8, |bsum lam N|, 1 - δ / 4, by linarith only [hl0, hlK, hlC], by linarith only [hθ0, hδ], by linarith only [hδ0], fun w hw => ?_⟩
  set β : ℕ → ℝ := fun j => bsum lam (N + j) with hβ
  have hbs : ∀ j, β (j + 1) = β j + ylen lam (N + j) := fun j => bsum_succ lam _
  obtain ⟨j, hj1, hj2⟩ := exists_piece (β := β) (fun j => by linarith only [hbs j, hy (N + j) (by omega)])
    (x := -w.re) (by simp only [hβ, add_zero]; linarith only [le_abs_self (bsum lam N), hw])
  set m := N + j with hm
  have hgap : 2 * l₀ ≤ ylen lam m := (le_max_right _ _).trans (hN m (by omega)).1
  have hb1 : β j = bsum lam m := rfl
  have hb2 : bsum lam (m + 1) = bsum lam m + ylen lam m := bsum_succ lam m
  rw [hbs, hb1] at hj2
  rw [hb1] at hj1
  -- the box
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ : ∃ x, bsum lam m + l₀ ≤ x ∧ x ≤ bsum lam m + ylen lam m - l₀ ∧
      x ≤ -w.re + l₀ ∧ -w.re - l₀ ≤ x := by
    rcases le_total (-w.re) (bsum lam m + l₀) with h1 | h1
    · exact ⟨bsum lam m + l₀, by linarith only, by linarith only [hgap], by linarith only [hj1], by linarith only [hl0, hlK, hlC, h1]⟩
    · rcases le_total (-w.re) (bsum lam m + ylen lam m - l₀) with h2 | h2
      · exact ⟨-w.re, by exact h1, by exact h2, by linarith only [hl0, hlK, hlC], by linarith only [hl0, hlK, hlC]⟩
      · exact ⟨bsum lam m + ylen lam m - l₀, by linarith only [hgap], by linarith only, by linarith only [hj2, h2], by linarith only [hj2]⟩
  refine ⟨⟨-x, w.im⟩, fun z hz => ?_, ?_⟩
  · rw [mem_closedBall_iff_norm]
    have h1 := norm_sub_le_of_mem_pbox hz
    have h2 : ‖(⟨-x, w.im⟩ : ℂ) - w‖ ≤ l₀ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, add_zero]
      exact abs_le.2 ⟨by linarith only [hx3], by linarith only [hx4]⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (⟨-x, w.im⟩ : ℂ) w
    linarith only [h1, h2, h3]
  · have h1 : C * Real.exp (-x + bsum lam m) ≤ δ / 24 := by
      have h2 : Real.exp (-x + bsum lam m) ≤ 1 / (24 * C / δ) := by
        rw [one_div, ← Real.exp_log (by exact one_pos.trans_le hCδ : 0 < 24 * C / δ), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith only [hl0, hlK, hx1])
      calc C * Real.exp (-x + bsum lam m) ≤ C * (1 / (24 * C / δ)) := by gcongr
        _ = δ / 24 := by field_simp
    have hsub : volume (pbox (⟨-x, w.im⟩ : ℂ) ∩ Z)
        ≤ volume (pbox (⟨-x, w.im⟩ : ℂ) ∩ {z | (expMap lam)^[m + 2] z ∈ Z}) :=
      measure_mono (inter_subset_inter_right _ fun z hz => iterate_mem hfZ (m + 2) z hz)
    refine hsub.trans (((hland m (⟨-x, w.im⟩ : ℂ) Z (1 - δ / 2) hZ (by linarith only [hθ0, hδ]) (by linarith only [hδ0])
      (h1.trans (by linarith only [hθ0, hδ])) fun a' ha' => hs _ (hN (m + 1) (by omega)).2 a' ?_).1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · rw [← Real.log_le_iff_le_exp (by linarith only [hK1]), ha', hb2]
      change _ ≤ -x + _
      linarith only [hl1, hlC, hx2]
    · have h3 : 1 - δ / 2 + 6 * (C * Real.exp (-x + bsum lam m)) ≤ 1 - δ / 4 := by linarith only [h1]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)

set_option maxHeartbeats 1000000 in
/-- A forward invariant set that satisfies the bound is a null set. -/
theorem null_of_bound {lam : ℂ} (h : Escaping lam) {Z : Set ℂ} (hZ : MeasurableSet Z)
    (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z) {U θ : ℝ} (hU : 0 ≤ U) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hE : ∀ a : ℂ, U ≤ a.re →
      volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * θ)) :
    volume Z = 0 := by
  have hpi := Real.pi_pos
  by_contra hZ0
  have hae := (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hZ.compl).and
    (ae_far_left h)
  obtain ⟨z, hzZ, hzd, hzfar⟩ : ∃ z ∈ Z, Tendsto (fun r => volume (Zᶜ ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 (Zᶜ.indicator 1 z)) ∧
      ∀ X : ℝ, ∃ᶠ n in atTop, ((expMap lam)^[n] z).re < -X := by
    by_contra hcon
    refine hZ0 (measure_mono_null ?_ (ae_iff.1 hae))
    exact fun z hz h' => hcon ⟨z, hz, h'⟩
  rw [indicator_of_notMem (notMem_compl_iff.2 hzZ)] at hzd
  obtain ⟨R, X, q, hR, hq0, hq1, hbox⟩ := exists_unfilled_box h hZ hfZ hU hθ0 hθ1 hE
  have hchoose : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ((expMap lam)^[n] z).re < -(k : ℝ) := by
    intro k
    obtain ⟨n, hn, hn2⟩ := (frequently_atTop.1 (hzfar k)) 1
    exact ⟨n, hn, hn2⟩
  choose m hm1 hm2 using hchoose
  -- the singular orbit is bounded to the left
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, ∀ n, c₁ ≤ (orb lam n).re := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_orb_re h).eventually_ge_atTop 0)
    refine ⟨-∑ i ∈ Finset.range N, |(orb lam i).re|, fun n => ?_⟩
    have h0 : 0 ≤ ∑ i ∈ Finset.range N, |(orb lam i).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases lt_or_ge n N with hn | hn
    · have h1 := Finset.single_le_sum (f := fun i => |(orb lam i).re|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      have h2 := neg_abs_le (orb lam n).re
      linarith only [h1, h2]
    · linarith only [hN n hn, h0, hn]
  have havoid : ∀ R' : ℝ, ∀ k : ℕ, R' - c₁ ≤ k → ∀ n, orb lam n ∉ ball ((expMap lam)^[m k] z) R' := by
    intro R' k hk n hn
    have h1 := (Complex.re_le_norm _).trans_lt (mem_ball_iff_norm.1 hn)
    rw [Complex.sub_re] at h1
    linarith only [hc₁ n, hm2 k, hk, h1]
  have hderiv : Tendsto (fun k => ‖deriv ((expMap lam)^[m k]) z‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro D
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (8 * Real.pi * max D 1 - c₁)] with k hk
    have h1 : 0 < 8 * Real.pi * max D 1 := mul_pos (mul_pos Nat.ofNat_pos hpi) (by positivity)
    have h2 := le_deriv_of_disc (hm1 k) h1 (havoid _ k hk)
    exact (le_max_left D 1).trans (le_of_mul_le_mul_left h2 (by positivity))
  have hlim := tendsto_volume_compl hZ hfZ hzd hR (m := m)
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * R - c₁)).mono fun k hk =>
      havoid (2 * R) k hk) hderiv
  have hsmall : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi * (1 - q)) :=
    ENNReal.ofReal_pos.2 (mul_pos (by positivity) (by linarith only [hq1]))
  obtain ⟨k, hk1, hk2⟩ := ((hlim.eventually (gt_mem_nhds hsmall)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop X)).exists
  obtain ⟨a, ha1, ha2⟩ := hbox ((expMap lam)^[m k] z) (by linarith only [hm2 k, hk2])
  have h1 : volume (pbox a) ≤ volume (pbox a ∩ Z) + volume (Zᶜ ∩ closedBall ((expMap lam)^[m k] z) R) := by
    refine (measure_mono fun u hu => ?_).trans (measure_union_le _ _)
    by_cases huZ : u ∈ Z
    · exact Or.inl ⟨hu, huZ⟩
    · exact Or.inr ⟨huZ, ha1 hu⟩
  have h2 : volume (pbox a) < ENNReal.ofReal (2 * Real.pi * q)
      + ENNReal.ofReal (2 * Real.pi * (1 - q)) :=
    h1.trans_lt (ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha2) ha2 hk1)
  rw [volume_pbox, ← ENNReal.ofReal_add (mul_nonneg (mul_pos Nat.ofNat_pos hpi).le hq0) (mul_nonneg (by positivity) (sub_nonneg.2 hq1.le))] at h2
  refine absurd h2 (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith only)))

/-- Below the critical speed the singular orbit is tame from some index on. -/
theorem exists_tame {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {lam : ℂ} (h : Escaping lam) {b A : ℝ}
    (hH : ∀ᶠ n : ℕ in atTop, ht Θ ‖orb lam n‖ ≤ leftStep b (ht Θ n)) : ∃ N, Tame Θ lam b A N := by
  have hcast : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hslow : ∀ᶠ x : ℝ in atTop, 3 * A * max 4 (ht Θ x) ≤ Real.sqrt (Real.log x) := by
    filter_upwards [height_tendsto.eventually (hΘ.pow_le 1 2 (9 * A ^ 2)),
      hΘ.ht_tendsto.eventually_ge_atTop 4, eventually_ge_atTop 0,
      height_tendsto.eventually_ge_atTop 1] with x h1 h2 h3 h5
    rw [max_eq_right h2]
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : Real.log x = tower (height x - 1) := by
      rw [← log_tower h5, tower_height h3]
    rw [h4]
    rw [Nat.cast_one] at h1
    calc (3 * A * ht Θ x) ^ 2 = 9 * A ^ 2 * ht Θ x ^ 2 := by ring
      _ ≤ _ := h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_ylen h).eventually_ge_atTop 1).and
    (((hΘ.ht_tendsto.comp hcast).eventually_ge_atTop 4).and
    (((tendsto_add_atTop_nat 1).eventually hH).and
      ((h.2.comp (tendsto_add_atTop_nat 1)).eventually hslow))))
  exact ⟨N, fun m hm => (hN m hm).1, fun m hm => (hN m hm).2.1, fun m hm => (hN m hm).2.2.1,
    fun m hm => (hN m hm).2.2.2⟩

/-- Theorem A(i), for the height `Θ ∘ H` and `0 ≤ b`: almost every orbit visits every set of positive measure infinitely
often. -/
theorem visits_of_below {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {lam : ℂ} (h : Escaping lam) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, ht Θ ‖orb lam n‖ ≤ leftStep b (ht Θ n)) :
    ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC1, hland⟩ := landing_box h
  obtain ⟨A, hA1, hA⟩ := exists_cell_const h hC1
  obtain ⟨N, hN⟩ := exists_tame hΘ h (A := A) hH
  set c := |Real.log ‖lam‖| + |bsum lam N| + N + 2 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨w₁, hw₁⟩ := eventually_atTop.1 (eventually_big hΘ (b := b) (b' := (1 + b) / 2) (A := A) (c := c)
    hb0 (by linarith only [hb]) (by linarith only [hb]) (zero_le_one.trans hA1) hc0)
  have hw₁0 : 0 ≤ max w₁ 0 := le_max_right _ _
  obtain ⟨B, hBc, hBd, hB⟩ := exists_catching_set h (tower (max w₁ 0 + 2))
    (show 0 < 2 * Real.pi * (1 / 4) by positivity)
  set Z : Set ℂ := {z | ∀ j : ℕ, (expMap lam)^[j + 1] z ∉ B} with hZdef
  have hmeas : Measurable (expMap lam) := (differentiable_expMap lam).continuous.measurable
  have hZ : MeasurableSet Z := by
    have : Z = ⋂ j : ℕ, (expMap lam)^[j + 1] ⁻¹' Bᶜ := by
      ext z; simp [hZdef]
    rw [this]
    exact MeasurableSet.iInter fun j => (hmeas.iterate (j + 1)) hBc.isClosed.measurableSet.compl
  have hfZ : ∀ z ∈ Z, expMap lam z ∈ Z := by
    intro z hz j
    have := hz (j + 1)
    rwa [Function.iterate_succ_apply] at this
  have hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z) := by
    intro z w hzw
    have : ∀ j : ℕ, (expMap lam)^[j + 1] z = (expMap lam)^[j + 1] w := fun j => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hzw]
    simp only [hZdef, mem_ofPred_eq, this]
  have hbound := recur_bound hΘ h hC1 hland hA hA1 hZ hfZ hper hN le_rfl
    (w₁ := max w₁ 0 + 1) (fun v hv => hw₁ v ((le_max_left _ _).trans (hΘ.le_of_le (by linarith) hv))) fun a ha hlow => by
      have h1 : a.re ≤ tower (max w₁ 0 + 2) := by
        have h2 : Real.exp a.re ≤ tower (max w₁ 0 + 2) := by
          by_contra hcon
          have h3 := height_strictMonoOn (mem_Ici.2 (tower_nonneg (by linarith))) (mem_Ici.2 (Real.exp_pos _).le)
            (not_le.1 hcon)
          rw [height_tower _ (by linarith)] at h3
          have h4 := (hΘ.near (height_nonneg (Real.exp_pos a.re).le)).1
          unfold ht at hlow
          linarith only [hlow, h3, h4]
        linarith only [Real.add_one_le_exp a.re, h2]
      refine (measure_mono (inter_subset_inter_right _ fun ζ hζ => ?_)).trans (hB a ha h1)
      exact hζ 0
  have hnull := null_of_bound h hZ hfZ le_rfl (by norm_num) (by norm_num) hbound
  have hvis : ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B := by
    have h1 : ∀ᵐ z : ℂ, ∀ k : ℕ, (expMap lam)^[k] z ∉ Z := by
      rw [ae_all_iff]
      intro k
      exact (MeasureTheory.QuasiMeasurePreserving.iterate (expMap_quasiMeasurePreserving h.1) k).ae (measure_eq_zero_iff_ae_notMem.1 hnull)
    filter_upwards [h1] with z hz
    rw [frequently_atTop]
    intro k
    have h2 := hz k
    simp only [hZdef, mem_ofPred_eq] at h2
    push Not at h2
    obtain ⟨j, hj⟩ := h2
    rw [← Function.iterate_add_apply] at hj
    exact ⟨j + 1 + k, by omega, hj⟩
  exact (lemma_5_4_ii lam h B hBc hBd hvis).2

/-- Theorem A(i) for the height `Θ ∘ H`. -/
theorem theorem_A_i_height {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, ht Θ ‖orb lam n‖ ≤
      ht Θ n - 1 + 1 / ht Θ n + b / (ht Θ n * Real.log (ht Θ n))) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  have hH' : ∀ᶠ n : ℕ in atTop, ht Θ ‖orb lam n‖ ≤ leftStep (max b 0) (ht Θ n) := by
    filter_upwards [hH, (hΘ.ht_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4]
      with n h1 h2
    have h3 : 4 ≤ ht Θ (n : ℝ) := h2
    have h4 := one_lt_log h3
    refine h1.trans ?_
    unfold leftStep
    gcongr
    exact le_max_left _ _
  have hvis := visits_of_below hΘ h (le_max_right b 0) (max_lt hb one_pos) hH'
  obtain ⟨h1, h2, h3⟩ := conclusions_of_visits hvis
  exact ⟨h1, h2, hvis, h3⟩

/-- **Theorem A(i).** Below the critical speed `f` is ergodic and recurrent, almost every orbit visits
every set of positive measure infinitely often, and almost every orbit is dense in the sphere. -/
theorem theorem_A_i (lam : ℂ) (b : ℝ) (h : Escaping lam) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, height ‖orb lam n‖ ≤
      height n - 1 + 1 / height n + b / (height n * Real.log (height n))) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ :=
  theorem_A_i_height rescaling_id lam b h hb hH

end ExpEscape
