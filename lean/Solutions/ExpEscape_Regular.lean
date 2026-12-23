import Solutions.ExpEscape_HeightDeriv
import Solutions.ExpEscape_Strips
import Solutions.ExpEscape_Recurrent

/-! The strips that meet a wide box at distance about `e^u` have almost the same length `lift (-δ) u`, if
the singular orbit is regular. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

theorem eventually_exp_beats : ∀ᶠ w : ℝ in atTop,
    16 * (w ^ 2 + 1) ^ 2 * Real.exp w ^ 2 ≤ Real.exp (w ^ 2 / 2) ∧
      w ^ 2 + 2 + Real.exp w ≤ Real.exp (w ^ 2 / 2) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))
  filter_upwards [h1, eventually_ge_atTop 6] with w hw h6
  have h2 : 64 * w ^ 4 ≤ Real.exp w := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)] at hw
    linarith
  have h3 : Real.exp w * Real.exp w ^ 2 ≤ Real.exp (w ^ 2 / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have h4 : 36 ≤ w ^ 2 := by nlinarith
  have h5 : (w ^ 2 + 1) ^ 2 ≤ 4 * w ^ 4 := by
    calc (w ^ 2 + 1) ^ 2 ≤ (2 * w ^ 2) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h6 : 1 ≤ Real.exp w := Real.one_le_exp (by linarith)
  constructor
  · refine le_trans ?_ h3
    gcongr
    linarith
  · have h7 : w ^ 2 + 2 ≤ Real.exp w := by nlinarith
    have h8 : 2 * Real.exp w ≤ Real.exp w * Real.exp w := by
      have : 2 ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
      gcongr
    have h9 : Real.exp w * Real.exp w * 1 ≤ Real.exp w * Real.exp w * Real.exp w := by gcongr
    calc _ ≤ Real.exp w * Real.exp w * Real.exp w := by linarith
      _ = Real.exp w * Real.exp w ^ 2 := by ring
      _ ≤ _ := h3

/-- Everything that is needed about the size of a large `u`. -/
theorem eventually_slow {del : ℝ} (h1 : -1 < del) (h2 : del < 1) : ∀ᶠ u : ℝ in atTop,
    16 ≤ u ∧ 4 ≤ height (u - Real.sqrt u) ∧
    Real.log (lift (-del) (u + 2)) ≤ Real.exp (Real.sqrt (Real.log u)) ∧
    16 * height u ^ 2 * Real.exp (Real.sqrt (Real.log u)) ^ 2 ≤ Real.sqrt u ∧
    Real.log (4 * u) + Real.exp (Real.sqrt (Real.log u)) ≤ Real.sqrt u := by
  set g := (1 + del) / 2 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hw : Tendsto (fun u : ℝ => Real.sqrt (Real.log u)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hsub : Tendsto (fun u : ℝ => u - Real.sqrt u) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop 4] with u hu
    have h3 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
    have h4 : 2 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
    change u / 2 ≤ _
    nlinarith
  filter_upwards [eventually_ge_atTop 16, (height_tendsto.comp hsub).eventually_ge_atTop 4,
    hw.eventually eventually_exp_beats, height_tendsto.eventually (tower_sub_le hg0),
    eventually_ge_atTop (2 / g), height_tendsto.eventually_ge_atTop 4] with u hu hH hb ht hug hH4
  have hu0 : 0 < u := by linarith
  have hl0 : 1 < Real.log u := one_lt_log (by linarith)
  have hsq : Real.sqrt (Real.log u) ^ 2 = Real.log u := Real.sq_sqrt (by linarith)
  have hsu : Real.exp (Real.sqrt (Real.log u) ^ 2 / 2) = Real.sqrt u := by
    rw [hsq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu0]; congr 1; ring
  rw [hsu, hsq] at hb
  have hHu : height u ≤ Real.log u + 1 := by
    rw [height_log (by linarith)]
    have := height_sub_le (le_refl 0) (by linarith : (0 : ℝ) ≤ Real.log u)
    rw [height_of_le_one zero_le_one] at this
    linarith
  refine ⟨hu, hH, ?_, ?_, ?_⟩
  · have h3 := height_sub_le_div (by linarith : 1 ≤ u) (by linarith : u ≤ u + 2)
    have h4 : (u + 2 - u) / u ≤ g := by
      rw [add_sub_cancel_left, div_le_iff₀ hu0]
      rwa [div_le_iff₀ hg0, mul_comm] at hug
    have h5 := height_mono hu0.le (by linarith : u ≤ u + 2)
    rw [lift, log_tower (by linarith)]
    rw [tower_height hu0.le] at ht
    refine le_trans (tower_mono (by linarith) ?_) ht
    rw [hg] at h4 ⊢
    linarith
  · refine le_trans ?_ hb.1
    have := height_nonneg hu0.le
    gcongr
  · have h3 : Real.log (4 * u) ≤ Real.log u + 2 := by
      rw [Real.log_mul (by norm_num) hu0.ne']
      have : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h4]; nlinarith
      linarith
    linarith [hb.2]

/-- `lift (-δ)` is almost constant on `[u - √u, u + 2]`. -/
theorem lift_near {del u s : ℝ} (h2 : del < 1) (hu : 16 ≤ u) (hH : 4 ≤ height (u - Real.sqrt u))
    (hlog : Real.log (lift (-del) (u + 2)) ≤ Real.exp (Real.sqrt (Real.log u)))
    (hbig : 16 * height u ^ 2 * Real.exp (Real.sqrt (Real.log u)) ^ 2 ≤ Real.sqrt u)
    (hs1 : u - Real.sqrt u ≤ s) (hs2 : s ≤ u + 2) :
    |lift (-del) s - lift (-del) u| ≤ 1 / (4 * height u ^ 2) * lift (-del) u ∧
      lift (-del) s ≤ 2 * lift (-del) u := by
  have hu0 : 0 < u := by linarith
  have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hs4 : 4 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hus : 1 ≤ u - Real.sqrt u := by nlinarith
  have hHu : 4 ≤ height u := hH.trans (height_mono (by linarith) (by linarith))
  have hs1' : 1 ≤ s := hus.trans hs1
  have hHs : 4 ≤ height s := hH.trans (height_mono (by linarith) hs1)
  have he := Real.exp_one_gt_d9
  have hge : ∀ x, 4 ≤ height x → 1 ≤ Real.log (lift (-del) x) := by
    intro x hx
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    rw [← tower_two]
    exact tower_mono zero_le_two (by linarith)
  have hpos : ∀ x, 4 ≤ height x → 0 < lift (-del) x := fun x hx => tower_pos (by linarith)
  -- the main estimate
  have key : ∀ x x', u - Real.sqrt u ≤ x → x ≤ x' → x' ≤ u + 2 → x' - x ≤ Real.sqrt u →
      lift (-del) x' - lift (-del) x ≤ lift (-del) x' * (1 / (8 * height u ^ 2)) := by
    intro x x' h3 h4 h5 h6
    have hx1 : 1 ≤ x := hus.trans h3
    have hHx : 4 ≤ height x := hH.trans (height_mono (by linarith) h3)
    have hHx' : 4 ≤ height x' := hHx.trans (height_mono (by linarith) h4)
    have h7 := lift_sub_le (k := -del) hx1 h4 (by linarith)
    refine h7.trans (mul_le_mul_of_nonneg_left ?_ (hpos x' hHx').le)
    have h8 : Real.log (lift (-del) x') ≤ Real.exp (Real.sqrt (Real.log u)) := by
      refine (Real.log_le_log (hpos x' hHx') ?_).trans hlog
      exact lift_mono (by linarith) (by linarith) h5
    have h9 : (x' - x) / x ≤ 2 / Real.sqrt u := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h10 := hge x' hHx'
    calc Real.log (lift (-del) x') ^ 2 * ((x' - x) / x)
        ≤ Real.exp (Real.sqrt (Real.log u)) ^ 2 * (2 / Real.sqrt u) := by gcongr
      _ ≤ 1 / (8 * height u ^ 2) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
          linarith
  have h16 : 1 / (8 * height u ^ 2) ≤ 1 / 2 := by
    gcongr
    nlinarith
  have hYp := hpos u hHu
  have hsp := hpos s hHs
  have hq : 1 / (4 * height u ^ 2) = 2 * (1 / (8 * height u ^ 2)) := by field_simp; norm_num
  have hq0 : 0 ≤ 1 / (8 * height u ^ 2) := by positivity
  rw [hq]
  rcases le_total s u with h3 | h3
  · have h4 := key s u hs1 h3 (by linarith) (by linarith)
    have h5 := lift_mono (k := -del) (by linarith : 0 ≤ s) (by linarith) h3
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h6 := mul_nonneg hq0 hYp.le
    exact ⟨by linarith, by linarith⟩
  · have h4 := key u s (by linarith) h3 hs2 (by linarith)
    have h5 := lift_mono (k := -del) hu0.le (by linarith) h3
    have h6 : lift (-del) s * (1 / (8 * height u ^ 2)) ≤ lift (-del) s * (1 / 2) := by gcongr
    have h7 : lift (-del) s ≤ 2 * lift (-del) u := by linarith
    rw [abs_of_nonneg (by linarith)]
    have h8 := mul_le_mul_of_nonneg_right h7 hq0
    exact ⟨by linarith, h7⟩

/-- Elementary facts about the size of `e^u`. -/
theorem eventually_exp_size (M : ℝ) : ∀ᶠ u : ℝ in atTop,
    M ≤ Real.exp u ∧ M + Real.exp (u / 2) ≤ Real.exp u / (2 * u) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have h2 : Tendsto (fun u : ℝ => u / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop M, h2.eventually h1, eventually_gt_atTop 0,
    (Real.tendsto_exp_atTop.comp h2).eventually_ge_atTop M] with u hu hu2 hu0 hu3
  refine ⟨hu, ?_⟩
  rw [pow_one, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)] at hu2
  have h3 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by rw [← Real.exp_add]; ring_nf
  rw [le_div_iff₀ (by positivity), h3]
  have h4 : M ≤ Real.exp (u / 2) := hu3
  have h5 := Real.exp_pos (u / 2)
  calc (M + Real.exp (u / 2)) * (2 * u) ≤ (Real.exp (u / 2) + Real.exp (u / 2)) * (2 * u) := by gcongr
    _ = Real.exp (u / 2) * (4 * u) := by ring
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 1000000 in
/-- **The strips near `-e^u` have length about `lift (-δ) u`.** -/
theorem regular_strips {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1) {e : ℕ → ℝ}
    (hes : Summable e) (hL : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ height n →
      |Real.log ‖orb lam n‖ / tower (height n - 1 - del) - 1| ≤ e k) :
    ∃ N : ℕ, (∀ m ≥ N, 1 ≤ ylen lam m) ∧ ∀ᶠ u : ℝ in atTop,
      bsum lam N ≤ Real.exp u / u - Real.exp (u / 2) ∧
      ∀ m ≥ N, Real.exp u / u - Real.exp (u / 2) < bsum lam (m + 1) → bsum lam m ≤ 4 * Real.exp u →
        |ylen lam m - lift (-del) u| ≤ (2 * e ⌊height u⌋₊ + 1 / (4 * height u ^ 2)) * lift (-del) u ∧
          ylen lam m ≤ 4 * lift (-del) u ∧ ylen lam (m + 1) ≤ 4 * lift (-del) u := by
  obtain ⟨K, hK⟩ := (hes.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  have hlogT : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ ylen lam m ∧ 4 ≤ height (Real.log ((m : ℝ) + 1)) ∧
      1 ≤ Real.log ((m : ℝ) + 1) ∧ (K : ℝ) ≤ height (Real.log ((m : ℝ) + 1)) ∧
      ∀ k : ℕ, (k : ℝ) ≤ height (Real.log ((m : ℝ) + 1)) + 1 →
        |ylen lam m / lift (-del) (Real.log ((m : ℝ) + 1)) - 1| ≤ e k := by
    filter_upwards [(tendsto_ylen h).eventually_ge_atTop 1, (height_tendsto.comp hlogT).eventually_ge_atTop 4,
      hlogT.eventually_ge_atTop 1, (height_tendsto.comp hlogT).eventually_ge_atTop (K : ℝ),
      (tendsto_add_atTop_nat 1).eventually hL, eventually_ge_atTop 1] with m g1 g2 g3 g4 g5 g6
    refine ⟨g1, g2, g3, g4, fun k hk => ?_⟩
    have hm : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast g6
      linarith
    have h3 : height ((m + 1 : ℕ) : ℝ) = height (Real.log ((m : ℝ) + 1)) + 1 := by
      push_cast; exact height_log hm
    have h4 := g5 k (by rw [h3]; exact hk)
    rw [h3] at h4
    have h5 : height (Real.log ((m : ℝ) + 1)) + 1 - 1 - del = height (Real.log ((m : ℝ) + 1)) + -del := by ring
    rwa [h5] at h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hpos : ∀ x, 4 ≤ height x → 0 < lift (-del) x := fun x hx => tower_pos (by linarith)
  have hs_mono : ∀ m m' : ℕ, m ≤ m' → Real.log ((m : ℝ) + 1) ≤ Real.log ((m' : ℝ) + 1) := by
    intro m m' hmm
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact Real.log_le_log (by positivity) (by linarith)
  have hl_mono : ∀ m m' : ℕ, N ≤ m → m ≤ m' →
      lift (-del) (Real.log ((m : ℝ) + 1)) ≤ lift (-del) (Real.log ((m' : ℝ) + 1)) := by
    intro m m' hm hmm
    obtain ⟨-, g2, g3, -, -⟩ := hN m hm
    exact lift_mono (by linarith) (by linarith) (hs_mono m m' hmm)
  -- crude upper bound for one strip
  have hy2 : ∀ m ≥ N, ylen lam m ≤ 2 * lift (-del) (Real.log ((m : ℝ) + 1)) := by
    intro m hm
    obtain ⟨-, g2, -, g4, g5⟩ := hN m hm
    have h3 := (abs_le.1 (g5 K (by linarith))).2
    have h4 := hpos _ g2
    have h5 : ylen lam m / lift (-del) (Real.log ((m : ℝ) + 1)) ≤ 2 := by linarith
    rwa [div_le_iff₀ h4] at h5
  have hy1 : ∀ m ≥ N, 1 ≤ ylen lam m := fun m hm => (hN m hm).1
  -- crude upper bound for a sum of strips
  have hsum : ∀ j : ℕ, bsum lam (N + j + 1)
      ≤ bsum lam N + ((j : ℝ) + 1) * (2 * lift (-del) (Real.log (((N + j : ℕ) : ℝ) + 1))) := by
    intro j
    induction j with
    | zero =>
      have h3 := hy2 N le_rfl
      have h4 : bsum lam (N + 1) = bsum lam N + ylen lam N := bsum_succ lam N
      simp only [add_zero, CharP.cast_eq_zero, zero_add, one_mul]
      linarith
    | succ j ih =>
      have h3 := hy2 (N + j + 1) (by omega)
      have h4 : bsum lam (N + j + 1 + 1) = bsum lam (N + j + 1) + ylen lam (N + j + 1) := bsum_succ lam _
      have h5 := hl_mono (N + j) (N + j + 1) (by omega) (by omega)
      have h6 : ((j : ℝ) + 1) * (2 * lift (-del) (Real.log (((N + j : ℕ) : ℝ) + 1)))
          ≤ ((j : ℝ) + 1) * (2 * lift (-del) (Real.log (((N + j + 1 : ℕ) : ℝ) + 1))) := by gcongr
      rw [show N + (j + 1) = N + j + 1 by omega]
      have h7 : (((j + 1 : ℕ) : ℝ) + 1) = ((j : ℝ) + 1) + 1 := by push_cast; ring
      rw [h7, h4]
      linarith
  refine ⟨N, hy1, ?_⟩
  filter_upwards [eventually_slow h1 h2, eventually_exp_size (|bsum lam N| + N + 2),
    height_tendsto.eventually_ge_atTop 4] with u hslow hsize hHu4
  obtain ⟨hu16, hH4, hlog, hbig, hsmall⟩ := hslow
  obtain ⟨hsz1, hsz2⟩ := hsize
  have hu0 : 0 < u := by linarith
  have habs := le_abs_self (bsum lam N)
  have habs' := neg_abs_le (bsum lam N)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hρ0 := Real.exp_pos u
  have hhalf : Real.exp u / (2 * u) + Real.exp u / (2 * u) = Real.exp u / u := by field_simp; norm_num
  have hhalf0 : 0 < Real.exp u / (2 * u) := by positivity
  have hYpos := hpos u hHu4
  refine ⟨by linarith, fun m hm hm1 hm2 => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  -- the index is not too large
  have hj : (j : ℝ) + bsum lam N ≤ 4 * Real.exp u := by linarith [bsum_ge hy1 j]
  have hupper : ((N + j + 1 : ℕ) : ℝ) + 1 ≤ 5 * Real.exp u := by push_cast; linarith
  have hs2' : Real.log (((N + j + 1 : ℕ) : ℝ) + 1) ≤ u + 2 := by
    refine (Real.log_le_log (by positivity) hupper).trans ?_
    rw [Real.log_mul (by norm_num) hρ0.ne', Real.log_exp]
    have : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h4]; nlinarith
    linarith
  have hs12 := hs_mono (N + j) (N + j + 1) (by omega)
  set s := Real.log (((N + j : ℕ) : ℝ) + 1) with hs
  obtain ⟨-, g2, g3, -, g5⟩ := hN (N + j) hm
  -- the index is not too small
  have hs1 : u - Real.sqrt u ≤ s := by
    by_contra hcon
    push Not at hcon
    have h3 : ((N + j : ℕ) : ℝ) + 1 = Real.exp s := (Real.exp_log (by positivity)).symm
    have h4 : (j : ℝ) + 1 ≤ Real.exp (u - Real.sqrt u) := by
      have h5 : (j : ℝ) + 1 ≤ ((N + j : ℕ) : ℝ) + 1 := by push_cast; linarith
      rw [h3] at h5
      exact h5.trans (Real.exp_le_exp.2 hcon.le)
    have h5 : lift (-del) s ≤ Real.exp (Real.exp (Real.sqrt (Real.log u))) := by
      have h6 : lift (-del) s ≤ lift (-del) (u + 2) :=
        lift_mono (by linarith) (by linarith) (hs12.trans hs2')
      refine h6.trans ?_
      have h7 : 0 < lift (-del) (u + 2) := (hpos s g2).trans_le h6
      rwa [← Real.log_le_iff_le_exp h7]
    have h6 : 4 * u * (Real.exp (u - Real.sqrt u) * Real.exp (Real.exp (Real.sqrt (Real.log u)))) ≤ Real.exp u := by
      have h7 : 4 * u = Real.exp (Real.log (4 * u)) := (Real.exp_log (by positivity)).symm
      rw [h7, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h7 : ((j : ℝ) + 1) * (2 * lift (-del) s) ≤ Real.exp u / (2 * u) := by
      calc ((j : ℝ) + 1) * (2 * lift (-del) s)
          ≤ Real.exp (u - Real.sqrt u) * (2 * Real.exp (Real.exp (Real.sqrt (Real.log u)))) := by
            have := (hpos s g2).le
            gcongr
        _ ≤ _ := by
            rw [le_div_iff₀ (by positivity)]
            linarith
    linarith [hsum j]
  have hs2 : s ≤ u + 2 := hs12.trans hs2'
  have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hs4 : 4 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨n1, n2⟩ := lift_near h2 hu16 hH4 hlog hbig hs1 hs2
  obtain ⟨-, n3⟩ := lift_near h2 hu16 hH4 hlog hbig (hs1.trans hs12) hs2'
  have hy3 := hy2 (N + j) hm
  have hy4 := hy2 (N + j + 1) (by omega)
  refine ⟨?_, by linarith, by linarith⟩
  -- the error in the hypothesis
  have hfl : (⌊height u⌋₊ : ℝ) ≤ height s + 1 := by
    refine (Nat.floor_le (by linarith)).trans ?_
    have h3 := height_sub_le_div (by nlinarith : 1 ≤ u - Real.sqrt u) (by linarith : u - Real.sqrt u ≤ u)
    have h4 : (u - (u - Real.sqrt u)) / (u - Real.sqrt u) ≤ 1 := by
      rw [div_le_one (by nlinarith)]; nlinarith
    have h5 := height_mono (by nlinarith : 0 ≤ u - Real.sqrt u) hs1
    linarith
  have h3 := g5 _ hfl
  have hsp := hpos s g2
  have h4 : |ylen lam (N + j) - lift (-del) s| ≤ e ⌊height u⌋₊ * lift (-del) s := by
    have h5 : ylen lam (N + j) - lift (-del) s = (ylen lam (N + j) / lift (-del) s - 1) * lift (-del) s := by
      field_simp
    rw [h5, abs_mul, abs_of_pos hsp]
    exact mul_le_mul_of_nonneg_right h3 hsp.le
  have he0 : 0 ≤ e ⌊height u⌋₊ := (abs_nonneg _).trans h3
  have h5 : e ⌊height u⌋₊ * lift (-del) s ≤ e ⌊height u⌋₊ * (2 * lift (-del) u) :=
    mul_le_mul_of_nonneg_left n2 he0
  calc |ylen lam (N + j) - lift (-del) u|
      = |(ylen lam (N + j) - lift (-del) s) + (lift (-del) s - lift (-del) u)| := by congr 1; ring
    _ ≤ |ylen lam (N + j) - lift (-del) s| + |lift (-del) s - lift (-del) u| := abs_add_le _ _
    _ ≤ _ := by linarith

end ExpEscape
