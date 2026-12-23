import Solutions.ExpEscape_Cells
import Solutions.ExpEscape_Density
import Solutions.ExpEscape_Potential
import Solutions.ExpEscape_Conclusions

/-! Theorem A(i): below the critical speed.

`Z` is the set of points whose orbit never visits a certain compact set `B` that is disjoint from the
singular orbit. We bound the fraction of a box that `exp` maps into `Z`: it is at most `1/2` for every
box in the right half-plane. A density point of `Z` would contradict this bound, so `Z` is a null set. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ExpEscape

/-- A box in the right half-plane. -/
theorem right_unit {lam : ℂ} (hlam : lam ≠ 0) {Z : Set ℂ} (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z) (a : ℂ) :
    volume (pbox a ∩ Z) ≤ volume (pbox (a + Complex.log lam) ∩ {ζ | Complex.exp ζ ∈ Z}) := by
  have h1 : pbox a ∩ Z ⊆ (fun z => z + Complex.log lam) ⁻¹'
      (pbox (a + Complex.log lam) ∩ {ζ | Complex.exp ζ ∈ Z}) := by
    rintro z ⟨⟨h1, h2, h3, h4⟩, hz⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Complex.add_re]; linarith only [h1]
    · simp only [Complex.add_re]; linarith only [h2]
    · simp only [Complex.add_im]; linarith only [h3]
    · simp only [Complex.add_im]; linarith only [h4]
    · change Complex.exp (z + Complex.log lam) ∈ Z
      rw [Complex.exp_add, Complex.exp_log hlam, mul_comm]
      exact hfZ z hz
  exact (measure_mono h1).trans (measure_preimage_add_right volume _ _).le

theorem bsum_ge {lam : ℂ} {N : ℕ} (hy : ∀ m ≥ N, 1 ≤ ylen lam m) (j : ℕ) :
    bsum lam N + j ≤ bsum lam (N + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : bsum lam (N + j + 1) = bsum lam (N + j) + ylen lam (N + j) := bsum_succ lam _
    have h2 := hy (N + j) (by omega)
    rw [← add_assoc, h1]; push_cast; linarith only [ih, h2]

/-- What we need of the singular orbit from the index `N` on. -/
structure Tame (Θ : ℝ → ℝ) (lam : ℂ) (b A : ℝ) (N : ℕ) : Prop where
  len : ∀ m ≥ N, 1 ≤ ylen lam m
  four : ∀ m ≥ N, 4 ≤ ht Θ ((m + 1 : ℕ) : ℝ)
  speed : ∀ m ≥ N, ht Θ ‖orb lam (m + 1)‖ ≤ leftStep b (ht Θ ((m + 1 : ℕ) : ℝ))
  slow : ∀ m ≥ N, 3 * A * max 4 (ht Θ ‖orb lam (m + 1)‖) ≤ Real.sqrt (ylen lam m)

set_option maxHeartbeats 4000000 in
/-- One step of the induction. -/
theorem recur_step {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {lam : ℂ} (h : Escaping lam) {b b' A C c β μ : ℝ} {N : ℕ} (hC : 1 ≤ C)
    (hland : Lands lam C)
    (hA : ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
      p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1)))
    (hA1 : 1 ≤ A) {Z : Set ℂ} (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z))
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hN : Tame Θ lam b A N)
    (hc : |Real.log ‖lam‖| + |bsum lam N| + N + 2 ≤ c)
    (hIH : ∀ a : ℂ, 0 ≤ a.re → volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
      ≤ ENNReal.ofReal (2 * Real.pi * (pot β (max 4 (ht Θ (Real.exp a.re))) + μ)))
    {a₀ : ℂ} (hbig : Big Θ b b' A c (height (Real.exp a₀.re)))
    (hM : β * Real.log (Real.log (ht Θ (Real.exp a₀.re))) ≤ 1) :
    volume (pbox a₀ ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi *
      (pot β (ht Θ (Real.exp a₀.re)) + μ - 1 / (8 * ht Θ (Real.exp a₀.re) ^ 3))) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set ρ := Real.exp a₀.re with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set v := ht Θ ρ with hv
  obtain ⟨h100, hAv, hdrift, hleft_le, hle_left, hslow, hsq, hleft, hrange, herr1, herr2, hwide,
    hloglen⟩ := hbig
  have htow : tower (height ρ) = ρ := tower_height hρ0.le
  have hΘv : Θ (height ρ) = v := rfl
  rw [htow] at hsq hleft hrange herr1 herr2 hwide hloglen
  simp only [hΘv] at h100 hAv hdrift hleft_le hle_left hslow hsq hleft herr1 herr2
  have hv0 : 0 < v := by linarith only [h100]
  set η := 1 / (100 * v ^ 3) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 100 := by
    rw [hη]
    have : (1 : ℝ) ≤ v ^ 3 := one_le_pow₀ (by linarith only [h100])
    gcongr
    linarith only [this]
  set Ln := ⌈Real.sqrt ρ⌉₊ with hLn
  have hsqρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ0
  have hLn1 : 1 ≤ Ln := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hsqρ).ne'
  set L : ℝ := (Ln : ℝ) with hL
  have hL1 : 1 ≤ L := by rw [hL]; exact_mod_cast hLn1
  have hLr : Real.sqrt ρ ≤ L := Nat.le_ceil _
  have habs1 := abs_nonneg (Real.log ‖lam‖)
  have habs2 := abs_nonneg (bsum lam N)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set lst := leftStep b' v with hlst
  have hlst4 : 4 ≤ lst := by linarith only [h100, hη0, hη1, hle_left]
  -- values of the potential
  have hpotv : pot β v ≤ 3 / 2 := by
    unfold pot
    have : 0 ≤ 1 / v := by positivity
    linarith only [hM, this]
  have hpotl : pot β lst ≤ 3 / 2 := (pot_mono hβ hlst4 hleft_le).trans hpotv
  have hpotr : pot β (v + 1) ≤ 5 / 2 := by
    have := pot_add_le hβ hβ1 (by linarith only [h100, hη0, hη1] : 4 ≤ v) zero_le_one
    linarith only [hpotv, this]
  have hpotl0 := pot_ge hβ hlst4
  have hpotr0 := pot_ge hβ (by linarith only [h100, hη0, hη1] : 4 ≤ v + 1)
  set pR := pot β (v + 1) + η + μ with hpR
  set pL := pot β lst + μ + η with hpL
  set S : Set ℝ := Icc (-(L + |bsum lam N|)) |Real.log ‖lam‖| with hS
  set Y := Real.log ρ with hY
  have hY0 : 0 < Y := by linarith only [hη0, hη1, hloglen]
  -- the loss at the ends of a wide box
  have hends : 2 * Y * pL + A * Real.sqrt Y ≤ L * η := by
    have h1 : Real.sqrt Y ≤ Y := by
      rw [Real.sqrt_le_left hY0.le, sq]; exact le_mul_of_one_le_right hY0.le hloglen
    have h2 : pL ≤ 8 := by rw [hpL]; linarith only [hμ1, hη0, hη1, hpotl]
    calc 2 * Y * pL + A * Real.sqrt Y ≤ 2 * Y * 8 + A * Y := by gcongr
      _ = (16 + A) * (Y / Real.sqrt ρ) * Real.sqrt ρ := by field_simp; ring
      _ ≤ η * L := by gcongr
      _ = L * η := mul_comm _ _
  have key := wbox_average hZ (a₀ := a₀) (L := L) (by linarith only [hη0, hη1, hL1]) hwide (S := S) measurableSet_Icc
    (by constructor <;> linarith) (m := L + |bsum lam N| + |Real.log ‖lam‖|) (pR := pR) (pL := pL + η)
    ((add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (one_pos.trans_le hL1) habs2) habs1).le) (by rw [hS, Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith only))
    (by linarith only [hμ0, hη0, hη1, hpotl0]) (by linarith only [hμ0, hη0, hη1, hpotr0]) (by linarith only [hμ1, hη0, hη1, hpotl, hpotr]) ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 50 * ((L + |bsum lam N| + |Real.log ‖lam‖|) / ρ) ≤ 50 * ((L + c) / ρ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hc, hη0, hη1]) hρ0.le) (by norm_num)
    have h2 := hdrift β hβ
    have h3 : 1 / (4 * v ^ 3) = 25 * η := by rw [hη]; field_simp; norm_num
    have h4 : 1 / (8 * v ^ 3) = 25 / 2 * η := by rw [hη]; field_simp; norm_num
    have h5 : 2 / (100 * v ^ 3) = 2 * η := by rw [hη]; ring
    rw [h3] at h2
    rw [h5] at herr2
    rw [h4]
    have h6 : Real.pi * (pR + (pL + η)) ≤ 2 * Real.pi * (pot β v + μ - 47 / 2 * η) := by
      have h7 : pR + (pL + η) ≤ 2 * (pot β v + μ - 47 / 2 * η) := by rw [hpR, hpL]; linarith only [h2]
      linarith only [mul_le_mul_of_nonneg_left h7 hpi.le, h7, hpi]
    have h8 : 3 * η ≤ Real.pi * η := mul_le_mul_of_nonneg_right hpi3.le hη0.le
    linarith only [hη0, herr2, h1, h6, h8]
  · -- boxes in the right half-plane
    intro a haS ha0 ha4
    have h1 : |Real.log ‖lam‖| < a.re := by
      by_contra hcon
      exact haS ⟨by linarith only [hη0, hη1, hL1, habs2, ha0], not_lt.1 hcon⟩
    have hneg := neg_abs_le (Real.log ‖lam‖)
    have hpos := le_abs_self (Real.log ‖lam‖)
    refine (strip_le Z a.re (a.re + L) a.im hLn1 le_rfl).trans ?_
    have h2 : ∀ j ∈ Finset.range Ln, volume (pbox (⟨a.re + j, a.im⟩ : ℂ) ∩ Z)
        ≤ ENNReal.ofReal (2 * Real.pi * pR) := by
      intro j hj
      have hjL : (j : ℝ) + 1 ≤ L := by rw [hL]; exact_mod_cast Finset.mem_range.1 hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      set a' : ℂ := (⟨a.re + j, a.im⟩ : ℂ) + Complex.log lam with ha'
      have hre : a'.re = a.re + j + Real.log ‖lam‖ := by rw [ha', Complex.add_re, Complex.log_re]
      have h3 : 0 ≤ a'.re := by rw [hre]; linarith only [h1, hneg]
      refine (right_unit h.1 hfZ _).trans ((hIH a' h3).trans (ENNReal.ofReal_le_ofReal ?_))
      have h4 : ht Θ (Real.exp a'.re) ≤ v + 1 + η := by
        rw [hΘ.ht_exp h3]
        have := hsq a'.re h3 (by rw [hre]; linarith only [hc, hη0, hη1, hrange, habs2, ha4, hpos, hjL])
        linarith only [this]
      have h5 : pot β (max 4 (ht Θ (Real.exp a'.re))) ≤ pot β (v + 1) + η :=
        (pot_mono hβ (le_max_left _ _) (max_le (by linarith only [h100, hη0, hη1]) h4)).trans
          (pot_add_le hβ hβ1 (by linarith only [h100, hη0, hη1]) hη0.le)
      exact mul_le_mul_of_nonneg_left (by rw [hpR]; linarith only [h5]) (by positivity)
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  · -- boxes in the left half-plane
    intro a haS ha0 ha4
    have h1 : a.re < -(L + |bsum lam N|) := by
      by_contra hcon
      exact haS ⟨not_lt.1 hcon, by exact (ha0.trans_le habs1).le⟩
    have hbN := le_abs_self (bsum lam N)
    have hbN' := neg_abs_le (bsum lam N)
    -- the heights of the points of the singular orbit that matter
    have hidx : ∀ m ≥ N, bsum lam m ≤ -a.re → ∀ i ≤ 1, ht Θ ‖orb lam (m + i + 1)‖ ≤ lst := by
      intro m hm hbm i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h2 := bsum_ge hN.len j
      have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast hi
      refine (hN.speed _ (by omega)).trans (hleft _ (Nat.cast_nonneg _) ?_ (hN.four _ (by omega)))
      push_cast
      linarith only [hc, hη0, hη1, hrange, hL1, habs1, ha4, hbN', hbm, h2, hi']
    have hnorm : ∀ m, ht Θ ‖orb lam (m + 1)‖ ≤ lst → ylen lam m ≤ Y := by
      intro m hm
      have h2 : ‖orb lam (m + 1)‖ ≤ ρ := by
        by_contra hcon
        have := hΘ.ht_strictMonoOn (mem_Ici.2 hρ0.le) (mem_Ici.2 (norm_nonneg _)) (not_le.1 hcon)
        linarith only [hleft_le, hm, this]
      exact Real.log_le_log (norm_pos_iff.2 (orb_succ_ne_zero h.1 m)) h2
    refine (wide_left h hC hland hA (by linarith only [hA1, hη0, hη1]) hZ hfZ hper
      (P := fun m => pot β (max 4 (ht Θ ‖orb lam (m + 1)‖)) + μ) (pL := pL) (Y := Y)
      (by linarith only [hμ0, hη0, hη1, hpotl0]) (by linarith only [hη0, hη1, hL1]) hN.len (a := a) (by linarith only [h1, hbN]) ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · intro m hm hbm
      have h2 := hidx m hm hbm 0 (by norm_num)
      have h3 := hidx m hm hbm 1 le_rfl
      rw [add_zero] at h2
      set u := max 4 (ht Θ ‖orb lam (m + 1)‖) with hu
      have hu4 : 4 ≤ u := le_max_left _ _
      have hul : u ≤ lst := max_le hlst4 h2
      have hpu := pot_ge hβ hu4
      have hpu' := pot_mono hβ hu4 hul
      have hy1 := hN.len m hm
      set y := ylen lam m with hy
      have hsy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith only [hη0, hη1, hy1])
      have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith only [hη0, hη1, hy1])
      refine ⟨by linarith only [hμ0, hη0, hη1, hpu], by linarith only [hμ1, hη0, hη1, hpotl, hpu'], ?_, ?_, hnorm m h2, hnorm (m + 1) h3⟩
      · have hsub := pot_sub hβ hu4 hul
        suffices hs : A * Real.sqrt y ≤ y * (pot β lst - pot β u + η) by
          rw [hpL]; linarith only [hs]
        by_cases hcase : y ≤ v ^ 20
        · -- the slow points
          have h5 : u ≤ v / 2 := by
            refine max_le (by linarith only [h100, hη0, hη1]) ?_
            have h6 : ‖orb lam (m + 1)‖ = Real.exp y := by
              rw [hy, ylen, Real.exp_log (norm_pos_iff.2 (orb_succ_ne_zero h.1 m))]
            rw [h6, hΘ.ht_exp (by linarith only [hη0, hη1, hy1])]
            have := hΘ.ht_mono (by linarith only [hη0, hη1, hy1] : 0 ≤ y) hcase
            linarith only [hslow, this]
          have h7 : 1 / (3 * u) ≤ 1 / u - 1 / lst := by
            have h8 : 1 / lst ≤ 2 / (3 * u) := by
              rw [div_le_div_iff₀ (by linarith only [h100, hη0, hη1, hle_left]) (by linarith only [hη0, hη1, hu4])]; linarith only [h100, hη0, hη1, hle_left, h5]
            have h9 : 1 / u = 1 / (3 * u) + 2 / (3 * u) := by field_simp; norm_num
            linarith only [h8, h9]
          have h10 : A ≤ Real.sqrt y * (1 / (3 * u)) := by
            rw [← div_eq_mul_one_div, le_div_iff₀ (by linarith only [hη0, hη1, hu4])]
            have := hN.slow m hm
            rw [← hu] at this
            linarith only [this]
          calc A * Real.sqrt y ≤ Real.sqrt y * (1 / (3 * u)) * Real.sqrt y := by gcongr
            _ = y * (1 / (3 * u)) := by rw [mul_right_comm, hsy]
            _ ≤ _ := by gcongr; linarith only [hη0, hsub, h7]
        · -- the fast points
          push Not at hcase
          have h5 : v ^ 10 ≤ Real.sqrt y := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [← pow_mul]; exact hcase.le
          have h6 : 100 * v ^ 3 * A ≤ v ^ 10 := by
            calc 100 * v ^ 3 * A ≤ v * v ^ 3 * v := by gcongr
              _ = v ^ 5 := by ring
              _ ≤ v ^ 10 := pow_le_pow_right₀ (by linarith only [h100, hη0, hη1]) (by norm_num)
          have h7 : A ≤ Real.sqrt y * η := by
            rw [hη, ← div_eq_mul_one_div, le_div_iff₀ (mul_pos Nat.ofNat_pos (pow_pos hv0 _))]
            linarith only [h5, h6]
          calc A * Real.sqrt y ≤ Real.sqrt y * η * Real.sqrt y := by gcongr
            _ = y * η := by rw [mul_right_comm, hsy]
            _ ≤ _ := by gcongr; linarith only [hpu']
      · intro a' ha' hle
        refine (hIH a' ha').trans (ENNReal.ofReal_le_ofReal ?_)
        have h5 := hΘ.ht_mono (Real.exp_pos a'.re).le hle
        have h6 := pot_mono hβ (le_max_left _ _) (max_le_max (le_refl (4 : ℝ)) h5)
        gcongr
    · calc 2 * Real.pi * (L * pL + (2 * Y * pL + A * Real.sqrt Y))
          ≤ 2 * Real.pi * (L * pL + L * η) := by gcongr
        _ = 2 * Real.pi * L * (pL + η) := by ring

set_option maxHeartbeats 1000000 in
/-- The bound for all boxes in the right half-plane. -/
theorem recur_bound {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {lam : ℂ} (h : Escaping lam) {b b' A C c w₁ : ℝ} {N : ℕ} (hC : 1 ≤ C)
    (hland : Lands lam C)
    (hA : ∀ (m : ℕ) (p : ℝ), p ≤ 3 → 1 ≤ ylen lam (m + 1) →
      p + 3 * Real.log (1 + Real.exp 1 * ((1 + 8 * (|(orb lam (m + 1)).re| + 7)) / ‖lam‖))
        + 3 * Real.log (1 + Real.exp 1 * (6 * C + ‖lam‖)) ≤ A * Real.sqrt (ylen lam (m + 1)))
    (hA1 : 1 ≤ A) {Z : Set ℂ} (hZ : MeasurableSet Z) (hfZ : ∀ z ∈ Z, expMap lam z ∈ Z)
    (hper : ∀ z w, expMap lam z = expMap lam w → (z ∈ Z ↔ w ∈ Z)) (hN : Tame Θ lam b A N)
    (hc : |Real.log ‖lam‖| + |bsum lam N| + N + 2 ≤ c)
    (hbig : ∀ v, w₁ ≤ Θ v → Big Θ b b' A c v)
    (hlow : ∀ a : ℂ, 0 ≤ a.re → ht Θ (Real.exp a.re) ≤ w₁ →
      volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * (1 / 4)))
    (a : ℂ) (ha : 0 ≤ a.re) :
    volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z}) ≤ ENNReal.ofReal (2 * Real.pi * (1 / 2)) := by
  have hpi := Real.pi_pos
  set v := max 4 (ht Θ (Real.exp a.re)) with hv
  have hv4 : 4 ≤ v := le_max_left _ _
  set q := max 1 (v * Real.log (Real.log v)) with hq
  have hq1 : 1 ≤ q := le_max_left _ _
  set M := Real.exp (Real.exp q) with hM
  have hM0 : 0 < M := Real.exp_pos _
  set β := 1 / q with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (zero_lt_one.trans_le hq1)]; exact hq1
  set δ := 1 / (8 * M ^ 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hall : ∀ k : ℕ, ∀ a : ℂ, 0 ≤ a.re → volume (pbox a ∩ {ζ | Complex.exp ζ ∈ Z})
      ≤ ENNReal.ofReal (2 * Real.pi * (pot β (max 4 (ht Θ (Real.exp a.re))) + max 0 (1 - k * δ))) := by
    intro k
    induction k with
    | zero =>
      intro a _
      refine (volume_pbox_inter_le a _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := pot_ge hβ0 (le_max_left 4 (ht Θ (Real.exp a.re)))
      have h2 : (1 : ℝ) ≤ max 0 (1 - ((0 : ℕ) : ℝ) * δ) := by simp
      exact le_mul_of_one_le_right (by positivity) (by linarith only [h1, h2])
    | succ k ih =>
      intro a ha
      have hμ0 : 0 ≤ max 0 (1 - ((k + 1 : ℕ) : ℝ) * δ) := le_max_left _ _
      have h1 := pot_ge hβ0 (le_max_left 4 (ht Θ (Real.exp a.re)))
      rcases le_or_gt (ht Θ (Real.exp a.re)) w₁ with hlo | hlo
      · refine (hlow a ha hlo).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        linarith only [hμ0, h1]
      · have hB := hbig _ hlo.le
        have h100 : 100 ≤ ht Θ (Real.exp a.re) := hB.h100
        have hmax : max 4 (ht Θ (Real.exp a.re)) = ht Θ (Real.exp a.re) :=
          max_eq_right (by linarith only [h100])
        rw [hmax] at h1 ⊢
        have hl1 := one_lt_log (by linarith only [h100] : 4 ≤ ht Θ (Real.exp a.re))
        rcases le_or_gt M (ht Θ (Real.exp a.re)) with hhi | hhi
        · refine (volume_pbox_inter_le a _).trans (ENNReal.ofReal_le_ofReal ?_)
          have h2 : q ≤ Real.log (Real.log (ht Θ (Real.exp a.re))) := by
            rw [Real.le_log_iff_exp_le (zero_lt_one.trans hl1), Real.le_log_iff_exp_le (by linarith only [h100])]
            exact hhi
          have h3 : 1 ≤ β * Real.log (Real.log (ht Θ (Real.exp a.re))) := by
            rw [hβ, one_div_mul_eq_div, le_div_iff₀ (zero_lt_one.trans_le hq1)]; linarith only [h2]
          have h4 : 1 / ht Θ (Real.exp a.re) ≤ 1 / 100 := by gcongr
          have h5 : 1 ≤ pot β (ht Θ (Real.exp a.re)) := by unfold pot; linarith only [h3, h4]
          exact le_mul_of_one_le_right (by positivity) (by linarith only [hμ0, h5])
        · have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
          refine (recur_step hΘ h hC hland hA hA1 hZ hfZ hper hβ0 hβ1 (le_max_left _ _)
            (max_le zero_le_one (sub_le_self _ hkδ)) hN hc ih hB ?_).trans (ENNReal.ofReal_le_ofReal ?_)
          · have h2 : Real.log (Real.log (ht Θ (Real.exp a.re))) ≤ q := by
              rw [Real.log_le_iff_le_exp (zero_lt_one.trans hl1), Real.log_le_iff_le_exp (by linarith only [h100])]
              exact hhi.le
            rw [hβ, one_div_mul_eq_div, div_le_one (zero_lt_one.trans_le hq1)]
            exact h2
          · have h2 : δ ≤ 1 / (8 * ht Θ (Real.exp a.re) ^ 3) := by
              rw [hδ]
              have : 0 < ht Θ (Real.exp a.re) := by linarith only [h100]
              gcongr
            have h3 : max 0 (1 - (k : ℝ) * δ) ≤ max 0 (1 - ((k + 1 : ℕ) : ℝ) * δ) + δ := by
              refine max_le (add_nonneg hμ0 hδ0.le) ?_
              have := le_max_right 0 (1 - ((k + 1 : ℕ) : ℝ) * δ)
              push_cast at this ⊢
              linarith only [this]
            gcongr
            linarith only [h2, h3]
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / δ)
  have h1 : max 0 (1 - (k : ℝ) * δ) = 0 := by
    refine max_eq_left ?_
    rw [div_le_iff₀ hδ0] at hk
    exact sub_nonpos.2 hk
  have h2 := hall k a ha
  rw [h1, add_zero, ← hv] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : β * Real.log (Real.log v) ≤ 1 / v := by
    rw [hβ, one_div_mul_eq_div, div_le_div_iff₀ (zero_lt_one.trans_le hq1) (zero_lt_four.trans_le hv4), one_mul, mul_comm]
    exact le_max_right _ _
  gcongr
  unfold pot
  linarith only [h3]

end ExpEscape
