import Solutions.ExpEscape_Height
import Solutions.ExpEscape_Orbit

open Filter Topology Set

namespace ExpEscape

/-- Two-sided bound for the singular orbit of `exists_orbit_near`. -/
theorem norm_bounds_of_near {z : ℂ} {a b : ℝ} (ha : 10 ≤ a) (hb : b ≤ a)
    (h : ‖z - 2 * Real.pi * Complex.I * (a : ℂ)‖ ≤ b + 1) : a ≤ ‖z‖ ∧ ‖z‖ ≤ 10 * a := by
  have hc : ‖(2 * Real.pi * Complex.I * (a : ℂ))‖ = 2 * Real.pi * a := by
    simp [abs_of_pos Real.pi_pos, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a)]
  have h1 := abs_norm_sub_norm_le z (2 * Real.pi * Complex.I * (a : ℂ))
  rw [hc] at h1
  have h2 := abs_le.1 (h1.trans h)
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  constructor <;> nlinarith [h2.1, h2.2]

/-- There is an escaping exponential map whose singular orbit has speed about `n`; so the
hypothesis of the corollary on polynomial speed can be satisfied. -/
theorem exists_linear_speed :
    ∃ lam : ℂ, Escaping lam ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 : ℝ) ≤ ‖orb lam n‖ ∧ ‖orb lam n‖ ≤ (n : ℝ) ^ (2 : ℝ) := by
  obtain ⟨lam, h0, h⟩ := exists_orbit_near (fun n => n + 10) (by simp) (fun n => by simp)
    (fun n => by
      have := Real.log_le_sub_one_of_pos (x := ((n + 1 + 10 : ℕ) : ℝ)) (by positivity)
      push_cast at this ⊢
      linarith)
  have key : ∀ n : ℕ, ((n + 10 : ℕ) : ℝ) ≤ ‖orb lam (n + 1)‖ ∧
      ‖orb lam (n + 1)‖ ≤ 10 * ((n + 10 : ℕ) : ℝ) := by
    intro n
    refine norm_bounds_of_near (b := Real.log ((n + 1 + 10 : ℕ) : ℝ)) (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ?_ ?_
    · have := Real.log_le_sub_one_of_pos (x := ((n + 1 + 10 : ℕ) : ℝ)) (by positivity)
      push_cast at this ⊢
      linarith
    · have := h n
      simpa using this
  refine ⟨lam, ⟨h0, ?_⟩, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := (key n).1
    push_cast at this
    linarith
  · filter_upwards [eventually_ge_atTop 20] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := key m
    have h2 : (19 : ℝ) ≤ m := by exact_mod_cast (by omega : 19 ≤ m)
    rw [Real.rpow_one, Real.rpow_two]
    push_cast at h1 ⊢
    constructor
    · linarith [h1.1]
    · nlinarith [h1.2]

/-- `H(x + 1) ≤ H(x) + 1/2` for large `x`. -/
theorem height_add_one_le : ∀ᶠ x : ℝ in atTop, height (x + 1) ≤ height x + 1 / 2 := by
  have h1 := (height_tendsto.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).eventually
    ((tower_sub_le_half (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1))
  filter_upwards [h1, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨h2, h3⟩ := hx
  simp only [Function.comp, id_eq] at h2 h3
  rw [tower_height (by linarith)] at h2
  have h4 : tower (height (x + 1) - 1 / 2) ≤ tower (height x) := by
    rw [tower_height (by linarith)]; linarith
  have h5 := (tower_strictMonoOn.le_iff_le (mem_Ici.2 (by linarith))
    (mem_Ici.2 (height_nonneg (by linarith)))).1 h4
  linarith

/-- Theorem B, last claim: maps with the regular speed of height `H(n) - del` exist. -/
theorem exists_logRegular (del : ℝ) (h2 : del < 1) :
    ∃ lam : ℂ, Escaping lam ∧ LogRegular lam del := by
  -- the wanted size of `log |s_(j+1)|`
  set M : ℕ → ℝ := fun j => tower (max 0 (height ((j : ℝ) + 1) - 1 - del)) with hM
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hj1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hcast
  have hH : Tendsto (fun j : ℕ => height ((j : ℝ) + 1)) atTop atTop := height_tendsto.comp hj1
  have hMmono : ∀ i j : ℕ, i ≤ j → M i ≤ M j := by
    intro i j hij
    apply tower_strictMonoOn.monotoneOn (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _))
    apply max_le_max le_rfl
    have : height ((i : ℝ) + 1) ≤ height ((j : ℝ) + 1) :=
      height_strictMonoOn.monotoneOn (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
        (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
            linarith)
    linarith
  have hMtop : Tendsto M atTop atTop := by
    refine tower_tendsto.comp ?_
    refine tendsto_atTop_mono (fun j => le_max_right _ _) ?_
    have := tendsto_atTop_add_const_right atTop (-1 - del) hH
    refine this.congr fun j => by ring
  -- one step of `M` is less than half an exponential
  have hstep : ∀ᶠ j : ℕ in atTop, M (j + 1) ≤ Real.exp (M j) / 2 := by
    have e1 := hj1.eventually height_add_one_le
    have e2 := (tendsto_atTop_add_const_right atTop (-del) hH).eventually
      (tower_sub_le_half (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [e1, e2, hH.eventually_ge_atTop 4] with j a1 a2 a3
    have b1 : max 0 (height ((j : ℝ) + 1) - 1 - del) = height ((j : ℝ) + 1) - 1 - del :=
      max_eq_right (by linarith)
    have b2 : Real.exp (M j) = tower (height ((j : ℝ) + 1) + -del) := by
      simp only [hM]
      rw [b1, ← tower_add_one (by linarith)]
      congr 1; ring
    rw [b2]
    refine le_trans ?_ a2
    simp only [hM]
    push_cast
    apply tower_strictMonoOn.monotoneOn (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (by linarith))
    apply max_le (by linarith)
    linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hstep.and (hMtop.eventually_ge_atTop 1))
  set K : ℕ := max 10 ⌈M J⌉₊ with hK
  set k : ℕ → ℕ := fun j => max K ⌊Real.exp (M j)⌋₊ with hk
  have hK10 : 10 ≤ K := le_max_left _ _
  have hKM : M J ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hkK : ∀ j, (K : ℝ) ≤ k j := fun j => by exact_mod_cast le_max_left _ _
  have hk10 : ∀ j, (10 : ℝ) ≤ k j := fun j => le_trans (by exact_mod_cast hK10) (hkK j)
  have hfl : ∀ j, ((⌊Real.exp (M j)⌋₊ : ℕ) : ℝ) ≤ k j := fun j => by exact_mod_cast le_max_right _ _
  have hMk : ∀ j, M (j + 1) ≤ k j := by
    intro j
    by_cases hj : J ≤ j
    · obtain ⟨a1, a2⟩ := hJ j hj
      have a3 := Nat.lt_floor_add_one (Real.exp (M j))
      have a4 := Real.add_one_le_exp (M j)
      linarith [hfl j]
    · exact ((hMmono (j + 1) J (by omega)).trans hKM).trans (hkK j)
  have hlogk : ∀ j, Real.log (k j) ≤ max (Real.log K) (M j) := by
    intro j
    rcases le_total ⌊Real.exp (M j)⌋₊ K with h | h
    · have : k j = K := max_eq_left h
      rw [this]; exact le_max_left _ _
    · have : k j = ⌊Real.exp (M j)⌋₊ := max_eq_right h
      rw [this]
      refine le_trans ?_ (le_max_right _ _)
      have h0 : (0 : ℝ) < (⌊Real.exp (M j)⌋₊ : ℕ) := by
        rw [← this]; linarith [hk10 j]
      rw [Real.log_le_iff_le_exp h0]
      exact Nat.floor_le (Real.exp_pos _).le
  have hlog : ∀ j, Real.log (k (j + 1)) ≤ k j := by
    intro j
    refine (hlogk (j + 1)).trans (max_le ?_ (hMk j))
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    linarith [Real.log_le_sub_one_of_pos hKpos, hkK j]
  obtain ⟨lam, h0, horb⟩ := exists_orbit_near k (by exact_mod_cast hk10 0)
    (fun j => by
      apply max_le (le_max_left _ _)
      refine le_trans (Nat.floor_le_floor (Real.exp_le_exp.2 (hMmono 0 j (Nat.zero_le _)))) ?_
      exact le_max_right _ _) hlog
  have hnb : ∀ j, (k j : ℝ) ≤ ‖orb lam (j + 1)‖ ∧ ‖orb lam (j + 1)‖ ≤ 10 * k j := fun j =>
    norm_bounds_of_near (hk10 j) (hlog j) (by simpa using horb j)
  have hktop : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hMtop
    filter_upwards with j
    have a3 := Nat.lt_floor_add_one (Real.exp (M j))
    have a4 := Real.add_one_le_exp (M j)
    linarith [hfl j]
  refine ⟨lam, ⟨h0, ?_⟩, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_atTop_mono (fun j => (hnb j).1) hktop
  -- regularity
  refine ⟨fun i => 4 * Real.exp 3 * Real.exp (-1) ^ i, ?_, ?_⟩
  · exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
  have hev : ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, (i : ℝ) ≤ height ((j : ℝ) + 1) →
      |Real.log ‖orb lam (j + 1)‖ / tower (height ((j : ℝ) + 1) - 1 - del) - 1|
        ≤ 4 * Real.exp 3 * Real.exp (-1) ^ i := by
    filter_upwards [hH.eventually_ge_atTop 4, hMtop.eventually_ge_atTop (K + 1)] with j a1 a2 i hi
    set H := height ((j : ℝ) + 1) with hHdef
    have b1 : max 0 (H - 1 - del) = H - 1 - del := max_eq_right (by linarith)
    have b2 : tower (H - 1 - del) = M j := by simp only [hM]; rw [← hHdef, b1]
    have b3 : Real.exp (H - 3) ≤ M j := by
      rw [← b2]
      have e1 : tower (H - 1 - del) = Real.exp (tower (H - 2 - del)) := by
        rw [← tower_add_one (by linarith)]; congr 1; ring
      rw [e1]
      apply Real.exp_le_exp.2
      linarith [le_tower (H - 2 - del) (by linarith)]
    have hMpos : 0 < M j := (Real.exp_pos _).trans_le b3
    have c1 := Real.add_one_le_exp (M j)
    have c2 := Nat.lt_floor_add_one (Real.exp (M j))
    have hK0 : (10 : ℝ) ≤ K := by exact_mod_cast hK10
    have c3 : k j = ⌊Real.exp (M j)⌋₊ := by
      apply max_eq_right
      apply Nat.le_floor
      linarith
    have c4 : (k j : ℝ) ≤ Real.exp (M j) := by
      rw [c3]; exact Nat.floor_le (Real.exp_pos _).le
    have c5 : Real.exp (M j) / 2 ≤ k j := by rw [c3]; linarith
    obtain ⟨d1, d2⟩ := hnb j
    have hkp : (0 : ℝ) < k j := by linarith [hk10 j]
    have hsp : 0 < ‖orb lam (j + 1)‖ := hkp.trans_le d1
    have f1 : M j - 1 ≤ Real.log ‖orb lam (j + 1)‖ := by
      rw [Real.le_log_iff_exp_le hsp]
      refine le_trans ?_ (c5.trans d1)
      rw [Real.exp_sub]
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have f2 : Real.log ‖orb lam (j + 1)‖ ≤ M j + 4 := by
      rw [Real.log_le_iff_le_exp hsp, Real.exp_add]
      have g1 : (10 : ℝ) ≤ Real.exp 4 := by
        have g2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [g2]
        have g3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (10 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := by gcongr
      nlinarith [Real.exp_pos (M j)]
    rw [b2]
    have f3 : Real.log ‖orb lam (j + 1)‖ / M j - 1 = (Real.log ‖orb lam (j + 1)‖ - M j) / M j := by
      field_simp
    rw [f3, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    have f4 : |Real.log ‖orb lam (j + 1)‖ - M j| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    refine f4.trans ?_
    have f5 : Real.exp (-1) ^ i = Real.exp (-(i : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [f5]
    have f6 : 1 ≤ Real.exp 3 * Real.exp (-(i : ℝ)) * M j := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (3 + -(i : ℝ) + (H - 3)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 3 * Real.exp (-(i : ℝ)) * Real.exp (H - 3) := by
          rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := by gcongr
    linarith
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hev] with j hj i hi
  push_cast at hi ⊢
  exact hj i hi

end ExpEscape
