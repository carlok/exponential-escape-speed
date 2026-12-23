import Solutions.ExpEscape_Critical
import Solutions.ExpEscape_Recurrent

/-! The heights that occur in one step under condition (G), up to a summable error.

If `h` is the height of `ρ`, a step to the right leads to the height `h + 1` and a passage near the
singular orbit to the height `h - δ`. The error is at most `2 (|e k| + 1 / (k + 1)^2)` with
`k = ⌊h⌋ - 1`, where `e` is the error in condition (G). -/

open Filter Topology Set

namespace ExpEscape

/-- The height hardly changes when `y` is replaced by a power of `y`. -/
theorem near_height {y v : ℝ} (hy : 1 < y) (hL : 8 ≤ Real.log (Real.log y)) (h1 : y ^ (1 / 8 : ℝ) ≤ v)
    (h2 : v ≤ y ^ 2) : |height v - height y| ≤ 6 / Real.log (Real.log y) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hl : 0 < Real.log y := Real.log_pos hy
  have h3 := height_rpow (a := 1 / 8) hy (by norm_num) (by norm_num) log_third.2.2 hL
  have h4 : height (y ^ (1 / 8 : ℝ)) ≤ height v := height_mono (Real.rpow_nonneg hy0.le _) h1
  have hle : Real.log (Real.log y) ≤ Real.log (Real.log (y ^ 2)) := by
    refine Real.log_le_log hl ?_
    rw [Real.log_pow]; push_cast; linarith only [hl]
  have h5 := height_rpow (x := y ^ 2) (a := 1 / 2) (one_lt_pow₀ hy two_ne_zero) (by norm_num) (by norm_num)
    (by
      have := log_third.1
      have h6 : Real.log (1 / 3) ≤ Real.log (1 / 2) := Real.log_le_log (by norm_num) (by norm_num)
      linarith only [this, h6]) (hL.trans hle)
  have h6 : (y ^ 2) ^ (1 / 2 : ℝ) = y := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hy0.le]
  rw [h6] at h5
  have h7 : height v ≤ height (y ^ 2) := height_mono ((Real.rpow_nonneg hy0.le _).trans h1) h2
  have h8 : 6 / Real.log (Real.log (y ^ 2)) ≤ 6 / Real.log (Real.log y) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hL]) hle
  exact abs_le.2 ⟨by linarith only [h3, h4], by linarith only [h5, h7, h8]⟩

theorem loglog_tendsto : Tendsto (fun y : ℝ => Real.log (Real.log y)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem near_eventually {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y : ℝ in atTop, ∀ v : ℝ, y ^ (1 / 8 : ℝ) ≤ v → v ≤ y ^ 2 →
    |height v - height y| ≤ ε := by
  filter_upwards [loglog_tendsto.eventually_ge_atTop 8, loglog_tendsto.eventually_ge_atTop (6 / ε),
    eventually_gt_atTop 1] with y h1 h2 h3 v h4 h5
  refine (near_height h3 h1 h4 h5).trans ?_
  rw [div_le_iff₀ (by linarith only [h1])]
  rwa [div_le_iff₀ hε, mul_comm] at h2

/-- The range of the real part after a passage. -/
theorem range_eventually (l : ℝ) : ∀ᶠ y : ℝ in atTop, y ^ (1 / 8 : ℝ) ≤ Real.sqrt y + l ∧
    y + |l| ≤ y ^ 2 ∧ 0 ≤ Real.sqrt y + l := by
  filter_upwards [rpow_third_le l, eventually_ge_atTop (|l| + 2)] with y h1 h2
  have h0 := abs_nonneg l
  have hy : 1 ≤ y := by linarith only [h2, h0]
  have h3 : y ^ (1 / 8 : ℝ) ≤ y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  refine ⟨h3.trans h1, ?_, (Real.rpow_nonneg (by linarith only [hy]) _).trans h1⟩
  nlinarith only [h2, h0, hy]

/-- If the height of the singular orbit grows by at most `1/2` in one step, the centre of the annulus
after a passage is small compared with the radius. -/
theorem growth_of_step {lam : ℂ} (h : Escaping lam)
    (hG : ∀ᶠ n : ℕ in atTop, height ‖orb lam (n + 1)‖ ≤ height ‖orb lam n‖ + 1 / 2) :
    ∀ᶠ n : ℕ in atTop, (orb lam n).re ≤ Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖) := by
  set l := Real.log ‖lam‖ with hl
  have hy : Tendsto (fun n : ℕ => Real.log ‖orb lam n‖) atTop atTop := Real.tendsto_log_atTop.comp h.2
  have hy' := hy.comp (tendsto_add_atTop_nat 1)
  have near := near_eventually (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [hG, hy.eventually near, hy'.eventually near,
    hy.eventually (range_eventually l), hy'.eventually (range_eventually l), hy.eventually_gt_atTop 1,
    hy'.eventually_gt_atTop 1, h.2.eventually_gt_atTop 1,
    (h.2.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 1]
    with n g1 n1 n2 r1 r2 y1 y2 o1 o2
  simp only [Function.comp] at n2 r2 y2 o2
  set y := Real.log ‖orb lam n‖ with hydef
  set y' := Real.log ‖orb lam (n + 1)‖ with hydef'
  have hre : (orb lam n).re = y' - l := orb_re_eq h n
  by_contra hcon
  push Not at hcon
  have e1 : height ‖orb lam n‖ = height y + 1 := height_log o1
  have e2 : height ‖orb lam (n + 1)‖ = height y' + 1 := height_log o2
  have e3 : height (Real.exp (Real.sqrt y + l)) = height (Real.sqrt y + l) + 1 := height_exp r1.2.2
  have hyy : Real.sqrt y ≤ y := by
    rw [Real.sqrt_le_left (by linarith only [y1])]
    nlinarith only [y1]
  have a1 := (abs_le.1 (n1 (Real.sqrt y + l) r1.1 (by linarith only [r1.2.1, le_abs_self l, hyy]))).1
  have hy2 : y' ^ (1 / 8 : ℝ) ≤ y' ^ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le y2.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
    rw [Real.rpow_one]; nlinarith only [y2]
  have a2 := (abs_le.1 (n2 (y' ^ 2) hy2 le_rfl)).2
  have a4 : height (Real.exp (Real.sqrt y + l)) ≤ height (y' ^ 2) :=
    height_mono (Real.exp_nonneg _) (by linarith only [hcon, hre, r2.2.1, neg_abs_le l])
  linarith only [a1, a2, a4, g1, e1, e2, e3]

/-- Under condition (G) the centre of the annulus after a passage is small compared with the radius. -/
theorem growth_of_regular {lam : ℂ} {del : ℝ} (h : Escaping lam) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hG : ∀ᶠ n : ℕ in atTop, |height ‖orb lam n‖ - height n + del| ≤ τ) :
    ∀ᶠ n : ℕ in atTop, (orb lam n).re ≤ Real.exp (Real.sqrt (Real.log ‖orb lam n‖) + Real.log ‖lam‖) := by
  refine growth_of_step h ?_
  filter_upwards [hG, (tendsto_add_atTop_nat 1).eventually hG, tendsto_natCast_atTop_atTop.eventually
    (near_eventually (show (0 : ℝ) < 1 / 8 by norm_num)), eventually_ge_atTop 2] with n g1 g2 n3 hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have a3 := (abs_le.1 (n3 ((n : ℝ) + 1) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hn2'])
    (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; linarith only))
    (by nlinarith only [hn2']))).2
  have b1 := (abs_le.1 g1).1
  have b2 := (abs_le.1 g2).2
  push_cast at b2
  linarith only [a3, b1, b2, hτ]

/-- The error of one step at height `h`. -/
noncomputable def serr (e : ℕ → ℝ) (k : ℕ) : ℝ := |e k| + 1 / ((k : ℝ) + 1) ^ 2

theorem serr_pos (e : ℕ → ℝ) (k : ℕ) : 0 < serr e k :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (by positivity)

theorem serr_summable {e : ℕ → ℝ} (he : Summable e) : Summable (serr e) := by
  refine he.abs.add ?_
  have h1 : Summable fun k : ℕ => 1 / ((k : ℝ)) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
  have h2 := (summable_nat_add_iff 1).2 h1
  simpa using h2

/-- Everything that is needed of a large height `h`. Here `ρ = tower h`, `Y = tower (h - 2) / 2` and
`η = serr e (⌊h⌋₊ - 1)`. -/
structure Fine (lam : ℂ) (del : ℝ) (e : ℕ → ℝ) (C C₀ t : ℝ) (h : ℝ) : Prop where
  right : ∀ u : ℝ, Real.sqrt (tower h) - (|Real.log ‖lam‖| + 1) ≤ u → u ≤ 4 * tower h + |Real.log ‖lam‖| →
    0 ≤ u ∧ |height u - h| ≤ serr e (⌊h⌋₊ - 1)
  long : ∀ (n : ℕ) (A : ℝ), 3 ≤ A → |height A - height n + del| ≤ (1 - |del|) / 8 →
    (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) → tower (h - 2) / 2 ≤ Real.log A
  left : ∀ (n : ℕ) (A : ℝ), 3 ≤ A → |height A - height n + del| ≤ (1 - |del|) / 8 →
    (∀ k : ℕ, (k : ℝ) ≤ height n → |height A - height n + del| ≤ e k) →
    (tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) → (n : ℝ) ≤ 4 * tower h + C₀ →
      ∀ u : ℝ, Real.sqrt (Real.log A) + Real.log ‖lam‖ ≤ u → u ≤ Real.log A + Real.log ‖lam‖ →
        |height (Real.exp u) - (h - del)| ≤ 2 * serr e (⌊h⌋₊ - 1)
  small : 1 ≤ tower (h - 2) / 2 ∧ C * Real.exp (-Real.sqrt (tower (h - 2) / 2)) ≤ 1 / 2 ∧
    1 / Real.sqrt (tower (h - 2) / 2) ≤ serr e (⌊h⌋₊ - 1)
  big : 50 ≤ tower h ∧ C₀ ≤ tower h ∧ tower (h - 2) / 2 ≤ tower h
  fine : serr e (⌊h⌋₊ - 1) ≤ t
  three : 3 ≤ h

/-- A lower bound for the time and for the length of a passage. -/
theorem long_aux {del h : ℝ} (hd : |del| < 1) (hh : 6 ≤ h) (hT8 : 8 ≤ tower (h - 2))
    (hk : 6 / tower (h - 2) ≤ (1 - |del|) / 8) {n : ℕ} {A : ℝ} (hA : 3 ≤ A)
    (hG : |height A - height n + del| ≤ (1 - |del|) / 8)
    (hP : tower h ^ (1 / 8 : ℝ) ≤ n ∨ tower h ^ (1 / 4 : ℝ) ≤ Real.log A) :
    h - 6 / tower (h - 2) ≤ height n ∧ tower (h - 2) ≤ Real.log A ∧ height A = height (Real.log A) + 1 := by
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  have d1 := neg_abs_le del
  have d2 := le_abs_self del
  have hh0 : 0 ≤ h := by linarith only [hh]
  have hρ1 : 1 < tower h := by linarith only [hh, le_tower h hh0]
  have hρ0 : 0 < tower h := one_pos.trans hρ1
  have hLL : Real.log (Real.log (tower h)) = tower (h - 2) := by
    rw [log_tower (by linarith only [hh]), log_tower (by linarith only [hh])]; congr 1; ring
  have hy0 : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [hA])
  have e1 : height A = height (Real.log A) + 1 := height_log (by linarith only [hA])
  have hpow : ∀ a : ℝ, 1 / 8 ≤ a → a ≤ 1 → h - 6 / tower (h - 2) ≤ height (tower h ^ a) := by
    intro a ha ha1
    have h2 : tower h ^ a ≤ tower h ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hρ1.le ha1).trans ?_
      rw [Real.rpow_one]; nlinarith only [hρ1]
    have h3 := (abs_le.1 (near_height hρ1 (by rw [hLL]; exact hT8)
      (Real.rpow_le_rpow_of_exponent_le hρ1.le ha) h2)).1
    rw [hLL, height_tower h hh0] at h3
    linarith only [h3]
  have hn : h - 6 / tower (h - 2) ≤ height n := by
    rcases hP with hP | hP
    · exact (hpow _ le_rfl (by norm_num)).trans (height_mono (Real.rpow_nonneg hρ0.le _) hP)
    · have h2 := (hpow (1 / 4) (by norm_num) (by norm_num)).trans (height_mono (Real.rpow_nonneg hρ0.le _) hP)
      linarith only [h2, e1, g2, d1, hd]
  refine ⟨hn, ?_, e1⟩
  have h3 : h - 2 ≤ height (Real.log A) := by linarith only [hn, hk, e1, g1, d2, hd]
  have h4 := tower_strictMonoOn.monotoneOn (a := h - 2) (b := height (Real.log A))
    (by simp only [mem_Ici]; linarith only [hh]) (height_nonneg hy0) h3
  rwa [tower_height hy0] at h4

theorem eventually_fine (lam : ℂ) {del : ℝ} (hd : |del| < 1) {e : ℕ → ℝ} (he : Summable e) {C : ℝ}
    (C₀ : ℝ) {t : ℝ} (ht : 0 < t) : ∀ᶠ h : ℝ in atTop, Fine lam del e C C₀ t h := by
  set l := Real.log ‖lam‖ with hl
  have hd0 : 0 < 1 - |del| := by linarith only [hd]
  have hsh : ∀ c : ℝ, Tendsto (fun h : ℝ => tower (h - c)) atTop atTop := fun c =>
    tower_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hY : Tendsto (fun h : ℝ => tower (h - 2) / 2) atTop atTop := (hsh 2).atTop_div_const two_pos
  have hexp : Tendsto (fun h : ℝ => C * Real.exp (-Real.sqrt (tower (h - 2) / 2))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp hY)).const_mul C)
  have hserr : Tendsto (fun h : ℝ => serr e (⌊h⌋₊ - 1)) atTop (𝓝 0) :=
    (serr_summable he).tendsto_atTop_zero.comp ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (range_eventually l)
  filter_upwards [pow_le_tower 2 2 6, pow_le_tower 4 2 6, pow_le_tower 2 4 2,
    tower_tendsto.eventually (range_eventually (-(|l| + 1))), (hsh 2).eventually_ge_atTop Y₀,
    tower_tendsto.eventually_ge_atTop 50, tower_tendsto.eventually_ge_atTop C₀,
    tower_tendsto.eventually_ge_atTop |l|, hexp.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hserr.eventually_le_const ht, (hsh 2).eventually_ge_atTop (6 / ((1 - |del|) / 8)), eventually_ge_atTop 6]
    with h p1 p2 p3 r1 r2 b1 b2 b3 s1 s2 s3 hh
  push_cast at p1 p2 p3
  set k := ⌊h⌋₊ - 1 with hk
  have hh0 : 0 ≤ h := by linarith only [hh]
  have hhp : 0 < h := by linarith only [hh]
  have hsq : 36 ≤ h ^ 2 := by nlinarith only [hh]
  have hT8 : 8 ≤ tower (h - 2) := by linarith only [p1, hsq]
  have hT8' : 8 ≤ tower (h - 4) := by linarith only [p2, hsq]
  have hTT : 0 < tower (h - 2) := by linarith only [hT8]
  have hκ : 6 / tower (h - 2) ≤ (1 - |del|) / 8 := by
    rw [div_le_iff₀ hTT]
    rwa [div_le_iff₀ (by linarith only [hd0]), mul_comm] at s3
  -- the index `k`
  have hfl : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by push_cast; linarith only [hh])
  have hk1 : (k : ℝ) + 1 ≤ h := by
    have h1 : k + 1 = ⌊h⌋₊ := by omega
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ h := by rw [h1]; exact Nat.floor_le hh0
    exact_mod_cast h2
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hinv : 1 / h ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hkpos 2) (pow_le_pow_left₀ hkpos.le hk1 2)
  have hs1 : 1 / ((k : ℝ) + 1) ^ 2 ≤ serr e k := by rw [serr]; linarith only [abs_nonneg (e k)]
  have q1 : 6 / tower (h - 2) ≤ 1 / h ^ 2 := by
    rw [div_le_div_iff₀ hTT (by linarith only [hsq])]; linarith only [p1]
  have q2 : 6 / tower (h - 4) ≤ 1 / h ^ 2 := by
    rw [div_le_div_iff₀ (by linarith only [hT8']) (by linarith only [hsq])]; linarith only [p2]
  -- heights near `h`
  have hρ1 : 1 < tower h := by linarith only [b1]
  have hLL : Real.log (Real.log (tower h)) = tower (h - 2) := by
    rw [log_tower (by linarith only [hh]), log_tower (by linarith only [hh])]; congr 1; ring
  have near : ∀ v : ℝ, tower h ^ (1 / 8 : ℝ) ≤ v → v ≤ tower h ^ 2 → |height v - h| ≤ 6 / tower (h - 2) := by
    intro v h1 h2
    have h3 := near_height hρ1 (by rw [hLL]; exact hT8) h1 h2
    rwa [hLL, height_tower h hh0] at h3
  have hρ2 : 50 * tower h ≤ tower h ^ 2 := by nlinarith only [b1]
  refine ⟨?_, ?_, ?_, ⟨?_, s1, ?_⟩, ⟨b1, b2, ?_⟩, s2, by linarith only [hh]⟩
  · intro u hu1 hu2
    have h1 : tower h ^ (1 / 8 : ℝ) ≤ u := by linarith only [r1.1, hu1]
    refine ⟨(Real.rpow_nonneg (by linarith only [hρ1]) _).trans h1, ?_⟩
    exact (near u h1 (by linarith only [hu2, b3, hρ2, b1])).trans (q1.trans (hinv.trans hs1))
  · intro n A hA hG hP
    have := (long_aux hd hh hT8 hκ hA hG hP).2.1
    linarith only [this, hTT]
  · intro n A hA hG hGe hP hn u hu1 hu2
    obtain ⟨c1, c2, c3⟩ := long_aux hd hh hT8 hκ hA hG hP
    set y := Real.log A with hy
    obtain ⟨w1, w2, w3⟩ := hY₀ y (r2.trans c2)
    have hy1 : 1 < y := by linarith only [c2, hT8]
    -- the height of `n`
    have hn2 : (n : ℝ) ≤ tower h ^ 2 := by linarith only [hn, b1, b2, hρ2]
    have hn1 : tower h ^ (1 / 8 : ℝ) ≤ n ∨ (n : ℝ) < tower h ^ (1 / 8 : ℝ) := le_or_gt _ _
    have a1 : |height n - h| ≤ 6 / tower (h - 2) := by
      rcases hn1 with h1 | h1
      · exact near n h1 hn2
      · have h2 : height n ≤ height (tower h ^ (1 / 8 : ℝ)) := height_mono (Nat.cast_nonneg n) h1.le
        have h3 := near (tower h ^ (1 / 8 : ℝ)) le_rfl (by
          refine (Real.rpow_le_rpow_of_exponent_le hρ1.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
          rw [Real.rpow_one]; linarith only [hρ2, hρ1])
        exact abs_le.2 ⟨by linarith only [c1], by linarith only [h2, (abs_le.1 h3).2]⟩
    have a2 : |height A - height n + del| ≤ e k := by
      refine hGe k ?_
      have h1 : 6 / tower (h - 2) ≤ 1 := by rw [div_le_one hTT]; linarith only [hT8]
      linarith only [hk1, c1, h1]
    -- the height of `u`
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
    have e3 : height (Real.exp u) - (h - del) =
        (height u - height y) + (height A - height n + del) + (height n - h) := by rw [e2, c3]; ring
    rw [e3]
    refine (abs_add_three _ _ _).trans ?_
    have h9 : 2 * serr e k = |e k| + |e k| + (1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) ^ 2) := by
      rw [serr]; ring
    rw [h9]
    linarith only [a1, a2, a3, q1, q2, hinv, le_abs_self (e k), abs_nonneg (e k)]
  · linarith only [hT8]
  · refine le_trans ?_ (hinv.trans hs1)
    refine one_div_le_one_div_of_le (by linarith only [hsq]) (Real.le_sqrt_of_sq_le ?_)
    linarith only [p3]
  · have := tower_strictMonoOn.monotoneOn (a := h - 2) (b := h) (by simp only [mem_Ici]; linarith only [hh])
      (by simp only [mem_Ici]; linarith only [hh]) (by linarith only)
    linarith only [this, hTT]

end ExpEscape
