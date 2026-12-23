import Solutions.ExpEscape_PhaseStep

/-! Theorem C: under fast regular escape the map is not ergodic.

Under condition (F) the height of `|s_n|` is close to a sequence `g n` that grows slowly and satisfies
`g n ≥ H(n) + 1`, up to summable errors. If a point is at distance `x` to the left, and the orbit follows
the singular orbit up to `s_n`, then `log |s_n|` has almost the same height as `x` (`fast_height`). So a
passage raises the height by about `1`, like a step to the right. The height modulo `1` keeps its phase,
and `not_ergodic_of_good` applies with `δ = -1`. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

theorem le_tower_of_height_le {y w : ℝ} (hy : 0 ≤ y) (h : height y ≤ w) : y ≤ tower w := by
  have h0 := height_nonneg hy
  have := tower_strictMonoOn.monotoneOn (mem_Ici.2 h0) (mem_Ici.2 (h0.trans h)) h
  rwa [tower_height hy] at this

/-- If all lengths up to `n` and `n` itself are at most `v`, the sum of the lengths is at most
`v ^ 2`, up to a constant. -/
theorem bsum_upper {lam : ℂ} {N₁ : ℕ} {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (hn : N₁ ≤ n)
    (hy : ∀ i, N₁ < i → i ≤ n → Real.log ‖orb lam i‖ ≤ v) : bsum lam n ≤ |bsum lam N₁| + n * v := by
  induction n, hn using Nat.le_induction with
  | base => linarith only [le_abs_self (bsum lam N₁), mul_nonneg (Nat.cast_nonneg (α := ℝ) N₁) hv]
  | succ n hn ih =>
    rw [bsum_succ]
    have h1 := ih fun i h1 h2 => hy i h1 (by omega)
    have h2 := hy (n + 1) (by omega) le_rfl
    push_cast
    linarith only [h1, h2]

theorem bsum_lower {lam : ℂ} {N₁ : ℕ} (hy : ∀ i, N₁ < i → 0 ≤ Real.log ‖orb lam i‖) (n : ℕ) (hn : N₁ ≤ n) :
    -|bsum lam N₁| ≤ bsum lam n := by
  induction n, hn using Nat.le_induction with
  | base => exact neg_abs_le _
  | succ n hn ih =>
    rw [bsum_succ]
    linarith only [ih, hy (n + 1) (by omega)]

/-- The passage at distance `x` has a length of almost the same height as `x`. Here `θ` bounds the error
in condition (F) at all large heights, and `ω` bounds it at heights from `h - 1` on. -/
theorem fast_height {lam : ℂ} {g : ℕ → ℝ} {om : ℝ → ℝ} {N₁ : ℕ} {h κ : ℝ} (hg : Monotone g) (hom : Antitone om)
    (hN : ∀ n ≥ N₁, 3 ≤ ‖orb lam n‖ ∧ om (g n) ≤ 1 / 8 ∧ height n + 1 - om (g n) ≤ g n ∧
      g (n + 1) - g n ≤ om (g n) ∧ |height ‖orb lam n‖ - g n| ≤ om (g n))
    (hκ : κ ≤ 1 / 8)
    (hnear : ∀ v : ℝ, tower h ^ (1 / 8 : ℝ) ≤ v → v ≤ tower h ^ 2 → |height v - h| ≤ κ)
    (hρ : |bsum lam N₁| + tower h ^ (1 / 3 : ℝ) ≤ Real.sqrt (tower h)) (hρ2 : 5 * tower h ≤ tower h ^ 2)
    (hρ1 : 1 ≤ tower h) (hb : |bsum lam N₁| ≤ tower h) {k : ℝ} (hk : k + 1 ≤ h) {m : ℕ} (hm : N₁ + 1 ≤ m) {x : ℝ}
    (hx1 : Real.sqrt (tower h) ≤ x) (hx2 : x ≤ 4 * tower h) (hx3 : bsum lam m ≤ x) (hx4 : x ≤ bsum lam (m + 1)) :
    |height (Real.log ‖orb lam (m + 1)‖) - h| ≤ κ + 3 * om k := by
  have hlog : ∀ i ≥ N₁, 0 ≤ Real.log ‖orb lam i‖ ∧ height ‖orb lam i‖ = height (Real.log ‖orb lam i‖) + 1 := by
    intro i hi
    have h1 := (hN i hi).1
    exact ⟨Real.log_nonneg (by linarith only [h1]), height_log (by linarith only [h1])⟩
  have hρ0 : 0 < tower h := one_pos.trans_le hρ1
  -- a bound for all lengths up to `n` is at least `ρ ^ (1 / 8)`
  have low : ∀ w : ℝ, (∀ i, N₁ < i → i ≤ m + 1 → height (Real.log ‖orb lam i‖) ≤ w) →
      height ((m + 1 : ℕ) : ℝ) ≤ w → h - κ ≤ w := by
    intro w hw1 hw2
    have hw0 : 0 ≤ w := (height_nonneg (Nat.cast_nonneg _)).trans hw2
    have hv0 := tower_nonneg hw0
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ tower w := le_tower_of_height_le (Nat.cast_nonneg _) hw2
    have h2 := bsum_upper hv0 (m + 1) (by omega : N₁ ≤ m + 1) fun i hi1 hi2 =>
      le_tower_of_height_le (hlog i (by omega)).1 (hw1 i hi1 hi2)
    have h3 := mul_le_mul_of_nonneg_right h1 hv0
    have h4 : tower h ^ (1 / 8 : ℝ) ≤ tower w := by
      by_contra hcon
      push Not at hcon
      have h5 : tower w * tower w < tower h ^ (1 / 8 : ℝ) * tower h ^ (1 / 8 : ℝ) :=
        mul_self_lt_mul_self hv0 hcon
      rw [← Real.rpow_add hρ0] at h5
      have h6 : tower h ^ ((1 / 8 : ℝ) + 1 / 8) ≤ tower h ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      linarith only [h2, h3, h5, h6, hρ, hx1, hx4]
    have h7 : tower h ^ (1 / 8 : ℝ) ≤ tower h ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
      rw [Real.rpow_one]; linarith only [hρ2, hρ0]
    have h8 := height_mono (Real.rpow_nonneg hρ0.le _) h4
    rw [height_tower w hw0] at h8
    linarith only [(abs_le.1 (hnear _ le_rfl h7)).1, h8]
  obtain ⟨-, a2, a3, a4, a5⟩ := hN (m + 1) (by omega)
  obtain ⟨-, b2, b3, b4, b5⟩ := hN m (by omega)
  obtain ⟨c1, c2⟩ := hlog (m + 1) (by omega)
  obtain ⟨d1, d2⟩ := hlog m (by omega)
  -- first a rough bound for `g n`
  have rough : h - κ ≤ g (m + 1) - 7 / 8 := by
    refine low _ (fun i hi1 hi2 => ?_) (by linarith only [a2, a3])
    obtain ⟨-, e2, -, -, e5⟩ := hN i (by omega)
    linarith only [(abs_le.1 e5).2, e2, (hlog i (by omega)).2, hg hi2]
  have omn : om (g (m + 1)) ≤ om k := hom (by linarith only [rough, hκ, hk])
  have omm : om (g m) ≤ om k := hom (by linarith only [rough, hκ, hk, a2, b2, b4])
  -- then the exact one
  have exact' : h - κ ≤ g (m + 1) - 1 + om k := by
    have om0 : 0 ≤ om k := (abs_nonneg _).trans (a5.trans omn)
    refine low _ (fun i hi1 hi2 => ?_) (by linarith only [a3, omn])
    obtain ⟨-, e2, -, -, e5⟩ := hN i (by omega)
    have e6 := (abs_le.1 e5).2
    have e7 := (hlog i (by omega)).2
    rcases le_total k (g i) with hki | hki
    · linarith only [e6, e7, hg hi2, hom hki]
    · linarith only [e6, e7, e2, hki, hk, rough, hκ, om0]
  -- the bound from above, from the previous length
  have up : height (Real.log ‖orb lam m‖) ≤ h + κ := by
    have f1 := bsum_lower (lam := lam) (N₁ := N₁) (fun i hi => (hlog i hi.le).1) (m - 1) (by omega)
    have f2 : bsum lam m = bsum lam (m - 1) + Real.log ‖orb lam m‖ := by
      have := bsum_succ lam (m - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    have f3 : Real.log ‖orb lam m‖ ≤ tower h ^ 2 := by linarith only [f1, f2, hx3, hx2, hb, hρ2]
    have f4 : tower h ^ (1 / 8 : ℝ) ≤ tower h ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
      rw [Real.rpow_one]; linarith only [hρ2, hρ0]
    exact (height_mono d1 f3).trans (by linarith only [(abs_le.1 (hnear _ f4 le_rfl)).2])
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [exact', (abs_le.1 a5).1, omn, c2, (abs_nonneg _).trans (a5.trans omn)]
  · linarith only [up, (abs_le.1 a5).2, (abs_le.1 b5).1, omn, omm, b4, c2, d2]

/-- Powers of `tower h` have almost the height `h`. -/
theorem near_tower {h : ℝ} (hh : 6 ≤ h) (hT : 8 ≤ tower (h - 2)) {v : ℝ} (h1 : tower h ^ (1 / 8 : ℝ) ≤ v)
    (h2 : v ≤ tower h ^ 2) : |height v - h| ≤ 6 / tower (h - 2) := by
  have hh0 : 0 ≤ h := by linarith only [hh]
  have hLL : Real.log (Real.log (tower h)) = tower (h - 2) := by
    rw [log_tower (by linarith only [hh]), log_tower (by linarith only [hh])]; congr 1; ring
  have h3 := near_height (by linarith only [hh, le_tower h hh0]) (by rw [hLL]; exact hT) h1 h2
  rwa [hLL, height_tower h hh0] at h3

/-- Under condition (F) every large height is good, with `δ = -1`. -/
theorem eventually_good_fast {lam : ℂ} {g : ℕ → ℝ} {om : ℝ → ℝ} {N₁ : ℕ} (hg : Monotone g) (hom : Antitone om)
    (hs : Summable fun k : ℕ => om k)
    (hN : ∀ n ≥ N₁, 3 ≤ ‖orb lam n‖ ∧ om (g n) ≤ 1 / 8 ∧ height n + 1 - om (g n) ≤ g n ∧
      g (n + 1) - g n ≤ om (g n) ∧ |height ‖orb lam n‖ - g n| ≤ om (g n))
    (C C₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ h : ℝ in atTop, Good lam (-1) (fun k => 2 * om k) C C₀ t (N₁ + 1) h := by
  set l := Real.log ‖lam‖ with hl
  have hsh : Tendsto (fun h : ℝ => tower (h - 2)) atTop atTop :=
    tower_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (range_eventually l)
  -- the parts that do not involve `δ` are those of `eventually_fine`
  filter_upwards [eventually_fine lam (del := 0) (by simp) (hs.mul_left 2) (C := C) C₀ ht, pow_le_tower 2 2 6,
    pow_le_tower 4 2 6, tower_tendsto.eventually (rpow_third_le (-|bsum lam N₁|)),
    tower_tendsto.eventually_ge_atTop 50, tower_tendsto.eventually_ge_atTop |bsum lam N₁|,
    hsh.eventually_ge_atTop Y₀, eventually_ge_atTop 6] with h hfin p1 p2 r1 b1 b2 r2 hh
  push_cast at p1 p2
  set k := ⌊h⌋₊ - 1 with hk
  have hh0 : 0 ≤ h := by linarith only [hh]
  have hsq : 36 ≤ h ^ 2 := by nlinarith only [hh]
  have hT8 : 8 ≤ tower (h - 2) := by linarith only [p1, hsq]
  have hT8' : 8 ≤ tower (h - 4) := by linarith only [p2, hsq]
  have hTT : 0 < tower (h - 2) := by linarith only [hT8]
  have hfl : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by push_cast; linarith only [hh])
  have hk1 : (k : ℝ) + 1 ≤ h := by
    have h1 : k + 1 = ⌊h⌋₊ := by omega
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ h := by rw [h1]; exact Nat.floor_le hh0
    exact_mod_cast h2
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hinv : 1 / h ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hkpos 2) (pow_le_pow_left₀ hkpos.le hk1 2)
  have q1 : 6 / tower (h - 2) ≤ 1 / h ^ 2 := by
    rw [div_le_div_iff₀ hTT (by linarith only [hsq])]; linarith only [p1]
  have q2 : 6 / tower (h - 4) ≤ 1 / h ^ 2 := by
    rw [div_le_div_iff₀ (by linarith only [hT8']) (by linarith only [hsq])]; linarith only [p2]
  have q3 : 1 / h ^ 2 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hsq])
  have hρ1 : 1 ≤ tower h := by linarith only [b1]
  have hρ2 : 50 * tower h ≤ tower h ^ 2 := by nlinarith only [b1]
  have near : ∀ v : ℝ, tower h ^ (1 / 8 : ℝ) ≤ v → v ≤ tower h ^ 2 → |height v - h| ≤ 6 / tower (h - 2) :=
    fun v h1 h2 => near_tower hh hT8 h1 h2
  have hpow : ∀ a : ℝ, 1 / 8 ≤ a → a ≤ 1 → h - 1 ≤ height (tower h ^ a) := by
    intro a ha ha1
    have h2 : tower h ^ a ≤ tower h ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hρ1 ha1).trans ?_
      rw [Real.rpow_one]; linarith only [hρ2, hρ1]
    linarith only [(abs_le.1 (near _ (Real.rpow_le_rpow_of_exponent_le hρ1 ha) h2)).1, q1, q3]
  have hρ0 : 0 < tower h := one_pos.trans_le hρ1
  have hlong : ∀ n ≥ N₁, (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log ‖orb lam n‖) →
      tower (h - 2) ≤ Real.log ‖orb lam n‖ := by
    intro n hn hP
    obtain ⟨a1, a2, a3, -, a5⟩ := hN n hn
    have c1 : 0 ≤ Real.log ‖orb lam n‖ := Real.log_nonneg (by linarith only [a1])
    have c2 : height ‖orb lam n‖ = height (Real.log ‖orb lam n‖) + 1 := height_log (by linarith only [a1])
    have h3 : h - 2 ≤ height (Real.log ‖orb lam n‖) := by
      rcases hP with hP | hP
      · have h4 := (hpow _ le_rfl (by norm_num)).trans (height_mono (Real.rpow_nonneg hρ0.le _) hP)
        linarith only [h4, a2, a3, (abs_le.1 a5).1, c2]
      · have h4 := (hpow (1 / 4) (by norm_num) (by norm_num)).trans
          (height_mono (Real.rpow_nonneg hρ0.le _) hP)
        linarith only [h4]
    have h4 := tower_strictMonoOn.monotoneOn (mem_Ici.2 (by linarith only [hh] : 0 ≤ h - 2))
      (mem_Ici.2 (height_nonneg c1)) h3
    rwa [tower_height c1] at h4
  refine ⟨hfin.right, fun n hn hP => ?_, fun m hm hP _ x hx1 hx2 hx3 hx4 u hu1 hu2 => ?_, hfin.small, hfin.big,
    hfin.fine, hfin.three⟩
  · linarith only [hlong n (by omega) hP, hTT]
  · have c2 := hlong (m + 1) (by omega) hP
    have key := fast_height hg hom hN (q1.trans q3) near
      (by linarith only [r1]) (by linarith only [hρ2, hρ1]) hρ1 b2 hk1 hm hx1 hx2 hx3 hx4
    set y := Real.log ‖orb lam (m + 1)‖ with hy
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
    have e2 : height (Real.exp u) = height u + 1 := height_exp (w3.trans hu1)
    have e3 : height (Real.exp u) - (h - -1) = (height u - height y) + (height y - h) := by rw [e2]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have h9 : 2 * serr (fun k => 2 * om k) k = 2 * |2 * om k| + 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [serr]; ring
    rw [h9]
    linarith only [key, a3, q1, q2, hinv, le_abs_self (2 * om k), abs_nonneg (2 * om k)]

/-- Under condition (F), the bounds used below hold from some index on. -/
theorem fast_eventually {lam : ℂ} {g : ℕ → ℝ} {om : ℝ → ℝ} (h : Escaping lam) (hg : Monotone g) (hom : Antitone om)
    (hs : Summable fun k : ℕ => om k)
    (hF : ∀ᶠ n : ℕ in atTop, height n + 1 - om (g n) ≤ g n ∧ g (n + 1) - g n ≤ om (g n) ∧
      |height ‖orb lam n‖ - g n| ≤ om (g n)) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ ‖orb lam n‖ ∧ om (g n) ≤ 1 / 8 ∧ height n + 1 - om (g n) ≤ g n ∧
      g (n + 1) - g n ≤ om (g n) ∧ |height ‖orb lam n‖ - g n| ≤ om (g n) := by
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hgt : Tendsto g atTop atTop := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hF
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (1 - om (g N)) hht)
    filter_upwards [eventually_ge_atTop N] with n hn
    linarith only [(hN n hn).1, hom (hg hn)]
  obtain ⟨k₀, hk₀⟩ := (hs.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)).exists
  filter_upwards [hF, h.2.eventually_ge_atTop 3, hgt.eventually_ge_atTop (k₀ : ℝ)] with n h1 h2 h3
  exact ⟨h2, (hom h3).trans hk₀, h1⟩

/-- **Theorem C.** Under fast regular escape the map is not ergodic. -/
theorem theorem_C (lam : ℂ) (g : ℕ → ℝ) (om : ℝ → ℝ) (h : Escaping lam)
    (hg : Monotone g) (hom : Antitone om) (hs : Summable fun k : ℕ => om k)
    (hF : ∀ᶠ n : ℕ in atTop, height n + 1 - om (g n) ≤ g n ∧ g (n + 1) - g n ≤ om (g n) ∧
      |height ‖orb lam n‖ - g n| ≤ om (g n)) :
    ¬ IsErgodic (expMap lam) := by
  have hev := fast_eventually h hg hom hs hF
  have hgrow := growth_of_step h (by
    filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with n h1 h2
    obtain ⟨-, a2, -, a4, a5⟩ := h1
    obtain ⟨-, b2, -, -, b5⟩ := h2
    linarith only [a2, a4, (abs_le.1 a5).1, b2, (abs_le.1 b5).2])
  obtain ⟨N₁, hN⟩ := eventually_atTop.1 (hev.and (((tendsto_orb_re h).eventually_ge_atTop 0).and hgrow))
  have hκ : 0 < 1 - Real.exp (-(1 / 2)) := sub_pos.2 ((Real.exp_lt_exp.2 (by norm_num)).trans_eq Real.exp_zero)
  have hc : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  refine not_ergodic_of_good h (del := -1) hc.ge one_pos hκ one_half_pos ?_ (hs.mul_left 2) (N₀ := N₁ + 1)
    (fun n hn => ⟨(hN n (by omega)).2.1, (hN n (by omega)).1.1, (hN n (by omega)).2.2⟩) fun C C₀ τ hτ => ?_
  · rw [hc]
    refine le_of_eq ?_
    norm_num
  · rw [hc]
    exact eventually_good_fast hg hom hs (fun n hn => (hN n hn).1) C C₀ hτ

/-- Condition (F) puts the map above the critical speed, so Theorem A(ii) applies. -/
theorem nonrecurrent_of_fast {lam : ℂ} {g : ℕ → ℝ} {om : ℝ → ℝ} (h : Escaping lam)
    (hg : Monotone g) (hom : Antitone om) (hs : Summable fun k : ℕ => om k)
    (hF : ∀ᶠ n : ℕ in atTop, height n + 1 - om (g n) ≤ g n ∧ g (n + 1) - g n ≤ om (g n) ∧
      |height ‖orb lam n‖ - g n| ≤ om (g n)) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  have hht : Tendsto (fun n : ℕ => height n) atTop atTop := height_tendsto.comp tendsto_natCast_atTop_atTop
  refine theorem_A_ii lam 2 h one_lt_two ?_
  filter_upwards [fast_eventually h hg hom hs hF, hht.eventually_ge_atTop 3] with n h1 h6
  obtain ⟨-, a2, a3, -, a5⟩ := h1
  have h8 : 0 < height n := by linarith only [h6]
  have h10 : 2 / (height n * Real.log (height n)) ≤ 2 / height n :=
    div_le_div_of_nonneg_left zero_le_two h8 (le_mul_of_one_le_right h8.le (one_le_log h6))
  have h11 : 3 / height n ≤ 1 := by rw [div_le_one h8]; exact h6
  have h12 : 1 / height n + 2 / height n = 3 / height n := by ring
  linarith only [a2, a3, (abs_le.1 a5).1, h10, h11, h12]

end ExpEscape
