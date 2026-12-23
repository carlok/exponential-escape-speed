import Solutions.ExpEscape_Golden
import Solutions.ExpEscape_TheoremB

/-! A map whose singular orbit follows the labels: the height of `s_n` is `snap (H(n))`, up to an error
that is smaller than any power of `e^{-H(n)}`. -/

open Filter Topology Set

namespace ExpEscape

/-- The tower function beats exponentials. -/
theorem exp_le_tower (j : ℕ) (a C : ℝ) : ∀ᶠ h : ℝ in atTop, C * Real.exp (a * h) ≤ tower (h - j) := by
  filter_upwards [pow_le_tower (j + 1) 1 (a + 1), Real.tendsto_exp_atTop.eventually_ge_atTop C,
    eventually_ge_atTop ((j : ℝ) + 1)] with h h1 h2 h3
  have h4 : tower (h - j) = Real.exp (tower (h - ((j + 1 : ℕ) : ℝ))) := by
    rw [← tower_add_one (by push_cast; linarith only [h3])]; congr 1; push_cast; ring
  rw [h4]
  calc C * Real.exp (a * h) ≤ Real.exp h * Real.exp (a * h) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((a + 1) * h ^ 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 h1

/-- There is an escaping map whose singular orbit follows the labels. -/
theorem exists_snapped : ∃ lam : ℂ, Escaping lam ∧
    ∀ᶠ n : ℕ in atTop, |height ‖orb lam n‖ - snap (height n)| ≤ Real.exp (-(4 * height n)) := by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  obtain ⟨d1, d2⟩ := gdel_bounds
  set H : ℕ → ℝ := fun j => height ((j : ℝ) + 1) with hH
  set G : ℕ → ℝ := fun j => snap (H j) with hG
  set T : ℕ → ℝ := fun j => tower (G j) with hT
  have hj1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop := height_tendsto.comp hj1
  have hH1 : ∀ j, 1 ≤ H j := fun j => by
    have := height_mono zero_le_one (by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)] : (1 : ℝ) ≤ j + 1)
    rwa [height_of_le_one le_rfl] at this
  have hGn : ∀ j, |G j - (H j - gdel)| ≤ 1 / 40 := fun j =>
    (snap_near (H j)).trans (one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.one_le_exp (zero_le_one.trans (hH1 j))]))
  have hG0 : ∀ j, 0.3 ≤ G j := fun j => by linarith only [(abs_le.1 (hGn j)).1, hH1 j, d2]
  have hGH : ∀ j, H j + -1 ≤ G j := fun j => by linarith only [(abs_le.1 (hGn j)).1, d2]
  have hGt : Tendsto G atTop atTop :=
    tendsto_atTop_mono hGH (tendsto_atTop_add_const_right _ _ hHt)
  have hTt : Tendsto T atTop atTop := tower_tendsto.comp hGt
  have hT0 : ∀ j, 0 < T j := fun j => tower_pos (by linarith only [hG0 j])
  have hstep : ∀ᶠ j : ℕ in atTop, Real.log (T (j + 1)) ≤ Real.sqrt (T j) := by
    filter_upwards [hj1.eventually height_add_one_le,
      hGt.eventually (tower_sub_le (by norm_num : (0 : ℝ) < 1 / 4)), hGt.eventually_ge_atTop 6,
      (hGt.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 2] with j a1 a2 a3 a4
    simp only [Function.comp] at a4
    have b1 : H (j + 1) ≤ H j + 1 / 2 := by simp only [hH]; push_cast; exact a1
    have b2 : G (j + 1) - 1 ≤ G j - 1 / 4 := by
      linarith only [b1, (abs_le.1 (hGn j)).1, (abs_le.1 (hGn (j + 1))).2]
    have b3 : Real.log (T (j + 1)) = tower (G (j + 1) - 1) := log_tower (by linarith only [a4])
    have b4 : Real.log (T j) = tower (G j - 1) := log_tower (by linarith only [a3])
    have b5 : 4 ≤ Real.log (T j) := by
      rw [b4]; linarith only [le_tower (G j - 1) (by linarith only [a3]), a3]
    have b6 : Real.sqrt (Real.log (T j)) ≤ Real.log (T j) / 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith only [b5], by nlinarith only [b5]⟩
    rw [b3]
    refine (tower_mono (by linarith only [a4]) b2).trans (a2.trans ?_)
    refine (Real.exp_le_exp.2 b6).trans (le_of_eq ?_)
    rw [Real.exp_half, Real.exp_log (hT0 j)]
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hstep.and (hTt.eventually_ge_atTop 1000))
  set K : ℕ := 10 + ⌈∑ j ∈ Finset.range (J + 2), T j⌉₊ with hK
  have hTK : ∀ j < J + 2, T j ≤ K := by
    intro j hj
    have h1 := Finset.single_le_sum (f := T) (fun i _ => (hT0 i).le) (Finset.mem_range.2 hj)
    have h2 := Nat.le_ceil (∑ j ∈ Finset.range (J + 2), T j)
    rw [hK]; push_cast; linarith only [h1, h2]
  set k : ℕ → ℕ := fun j => max K ⌊T j / (2 * Real.pi)⌋₊ with hk
  have hdiv : ∀ j, T j / (2 * Real.pi) ≤ T j := fun j =>
    div_le_self (hT0 j).le (by linarith only [hpi])
  have hdiv' : ∀ j, T j / 7 ≤ T j / (2 * Real.pi) := fun j =>
    div_le_div_of_nonneg_left (hT0 j).le (by linarith only [hpi]) (by linarith only [hpi2])
  have hfl : ∀ j, (⌊T j / (2 * Real.pi)⌋₊ : ℝ) ≤ T j / (2 * Real.pi) := fun j =>
    Nat.floor_le (div_nonneg (hT0 j).le (by linarith only [hpi]))
  have hfl' : ∀ j, T j / (2 * Real.pi) - 1 ≤ (⌊T j / (2 * Real.pi)⌋₊ : ℝ) := fun j => by
    linarith only [Nat.lt_floor_add_one (T j / (2 * Real.pi))]
  have hkK : ∀ j, (K : ℝ) ≤ k j := fun j => by exact_mod_cast le_max_left _ _
  have hkf : ∀ j, (⌊T j / (2 * Real.pi)⌋₊ : ℝ) ≤ k j := fun j => by exact_mod_cast le_max_right _ _
  have hK10 : (10 : ℝ) ≤ K := by rw [hK]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (⌈∑ j ∈ Finset.range (J + 2), T j⌉₊ : ℕ))]
  have hk0 : k 0 = K := by
    refine max_eq_left ?_
    have h1 : (⌊T 0 / (2 * Real.pi)⌋₊ : ℝ) ≤ K := (hfl 0).trans ((hdiv 0).trans (hTK 0 (by omega)))
    exact_mod_cast h1
  have hsq : ∀ j ≥ J, 31 ≤ Real.sqrt (T j) ∧ Real.sqrt (T j) ≤ T j / 7 - 1 := by
    intro j hj
    have h1 : 31 ≤ Real.sqrt (T j) := Real.le_sqrt_of_sq_le (by linarith only [(hJ j hj).2])
    have h2 := Real.sq_sqrt (hT0 j).le
    exact ⟨h1, by nlinarith only [h1, h2]⟩
  have hlogk : ∀ j, Real.log (k j) ≤ max (Real.log K) (Real.log (T j)) := by
    intro j
    have hp : (0 : ℝ) < k j := by linarith only [hkK j, hK10]
    rcases le_total ⌊T j / (2 * Real.pi)⌋₊ K with h1 | h1
    · have : k j = K := max_eq_left h1
      rw [this]; exact le_max_left _ _
    · have h2 : k j = ⌊T j / (2 * Real.pi)⌋₊ := max_eq_right h1
      refine le_trans (Real.log_le_log hp ?_) (le_max_right _ _)
      rw [h2]; exact (hfl j).trans (hdiv j)
  have hlogK : Real.log K ≤ K := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hK10] : (0 : ℝ) < K)]
  have hlog : ∀ j, Real.log (k (j + 1)) ≤ k j := by
    intro j
    refine (hlogk (j + 1)).trans (max_le (hlogK.trans (hkK j)) ?_)
    rcases lt_or_ge j J with hj | hj
    · have h1 := hTK (j + 1) (by omega)
      linarith only [Real.log_le_sub_one_of_pos (hT0 (j + 1)), h1, hkK j]
    · linarith only [(hJ j hj).1, (hsq j hj).2, hdiv' j, hfl' j, hkf j]
  obtain ⟨lam, h0, horb⟩ := exists_orbit_near k (by rw [hk0, hK]; omega)
    (fun j => by rw [hk0]; exact le_max_left _ _) hlog
  -- the size of the singular orbit
  have hsize : ∀ᶠ j : ℕ in atTop, |‖orb lam (j + 1)‖ - T j| ≤ 2 * Real.sqrt (T j) := by
    filter_upwards [eventually_ge_atTop J, hTt.eventually_ge_atTop (7 * (K + 1)),
      (Real.tendsto_sqrt_atTop.comp hTt).eventually_ge_atTop (Real.log K)] with j a1 a2 a3
    simp only [Function.comp] at a3
    have b1 : k j = ⌊T j / (2 * Real.pi)⌋₊ := by
      refine max_eq_right ?_
      have : (K : ℝ) ≤ ⌊T j / (2 * Real.pi)⌋₊ := by linarith only [hfl' j, hdiv' j, a2]
      exact_mod_cast this
    have b2 : Real.log (k (j + 1)) ≤ Real.sqrt (T j) := (hlogk (j + 1)).trans (max_le a3 (hJ j a1).1)
    have b3 : ‖2 * Real.pi * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * k j := by
      simp [abs_of_pos Real.pi_pos]
    have b4 := (abs_norm_sub_norm_le (orb lam (j + 1)) (2 * Real.pi * Complex.I * (k j : ℂ))).trans (horb j)
    rw [b3] at b4
    have b5 : |2 * Real.pi * k j - T j| ≤ 2 * Real.pi := by
      have e1 : 2 * Real.pi * (T j / (2 * Real.pi)) = T j := by field_simp
      have e2 := mul_le_mul_of_nonneg_left (hfl j) (by linarith only [hpi] : 0 ≤ 2 * Real.pi)
      have e3 := mul_le_mul_of_nonneg_left (hfl' j) (by linarith only [hpi] : 0 ≤ 2 * Real.pi)
      rw [mul_sub, e1, mul_one] at e3
      rw [e1] at e2
      rw [b1]
      exact abs_le.2 ⟨by linarith only [e3], by linarith only [e2, hpi]⟩
    have b6 := abs_sub_le ‖orb lam (j + 1)‖ (2 * Real.pi * k j) (T j)
    linarith only [b2, b4, b5, b6, hpi2, (hsq j a1).1]
  have hesc : Escaping lam := by
    refine ⟨h0, ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_atTop_mono' _ ?_ (hTt.atTop_div_const (two_pos : (0 : ℝ) < 2))
    filter_upwards [hsize, eventually_ge_atTop J] with j a1 a2
    linarith only [(abs_le.1 a1).1, (hsq j a2).2, (hsq j a2).1, hT0 j]
  refine ⟨lam, hesc, ?_⟩
  have hev : ∀ᶠ j : ℕ in atTop, |height ‖orb lam (j + 1)‖ - G j| ≤ Real.exp (-(4 * H j)) := by
    filter_upwards [hsize, eventually_ge_atTop J, hHt.eventually (exp_le_tower 1 8 16),
      hHt.eventually_ge_atTop 2] with j a1 a2 a3 a4
    obtain ⟨c1, c2⟩ := hsq j a2
    have hs2 := Real.sq_sqrt (hT0 j).le
    set σ := Real.sqrt (T j) with hσ
    obtain ⟨b1, b2⟩ := abs_le.1 a1
    have e1 : height (T j) = G j := height_tower _ (by linarith only [hG0 j])
    have e2 : |height ‖orb lam (j + 1)‖ - height (T j)| ≤ 4 / σ := by
      have hσ0 : 0 < σ := by linarith only [c1]
      have h7 : T j / 2 ≤ ‖orb lam (j + 1)‖ := by linarith only [b1, c2, hT0 j]
      rcases le_total (T j) ‖orb lam (j + 1)‖ with h1 | h1
      · rw [abs_of_nonneg (sub_nonneg.2 (height_mono (hT0 j).le h1))]
        refine (height_sub_le_div (by nlinarith only [hs2, c1]) h1).trans ?_
        rw [div_le_div_iff₀ (hT0 j) hσ0]
        nlinarith only [b2, hs2, hσ0]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (height_mono (norm_nonneg _) h1))]
        have h8 : 0 < ‖orb lam (j + 1)‖ := by linarith only [h7, hT0 j]
        refine (height_sub_le_div (by nlinarith only [hs2, c1, h7]) h1).trans ?_
        rw [div_le_div_iff₀ h8 hσ0]
        nlinarith only [b1, hs2, hσ0, h7]
    rw [← e1]
    refine e2.trans ?_
    have h3 : 4 * Real.exp (4 * H j) ≤ σ := by
      refine Real.le_sqrt_of_sq_le ?_
      have h4 : (4 * Real.exp (4 * H j)) ^ 2 = 16 * Real.exp (8 * H j) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
      rw [h4]
      refine a3.trans (tower_mono ?_ ?_)
      · push_cast; linarith only [a4]
      · push_cast; linarith only [hGH j]
    rw [Real.exp_neg, div_le_iff₀ (by linarith only [c1]), ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 := hN j (by omega)
  simp only [hG, hH] at h1
  push_cast
  exact h1

end ExpEscape
