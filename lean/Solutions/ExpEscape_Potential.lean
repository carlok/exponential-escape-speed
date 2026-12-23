import Solutions.ExpEscape_LogDrift
import Solutions.ExpEscape_Rescale

/-! The potential of the recurrent case, and the inequalities that hold for large heights. -/

open Filter Topology Set

namespace ExpEscape

/-- The potential `β log log v + 1/2 - 1/v`. -/
noncomputable def pot (β v : ℝ) : ℝ := β * Real.log (Real.log v) + 1 / 2 - 1 / v

theorem one_lt_log_four : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith only [Real.exp_one_lt_d9]

theorem one_lt_log {v : ℝ} (hv : 4 ≤ v) : 1 < Real.log v :=
  one_lt_log_four.trans_le (Real.log_le_log (by norm_num) hv)

theorem pot_ge {β v : ℝ} (hβ : 0 ≤ β) (hv : 4 ≤ v) : 1 / 4 ≤ pot β v := by
  have h1 : 0 ≤ Real.log (Real.log v) := Real.log_nonneg (one_lt_log hv).le
  have h2 : 1 / v ≤ 1 / 4 := by gcongr
  unfold pot
  nlinarith only [mul_nonneg hβ h1, h2, hβ, h1]

/-- The potential increases at least as fast as `-1/v`. -/
theorem pot_sub {β u v : ℝ} (hβ : 0 ≤ β) (hu : 4 ≤ u) (huv : u ≤ v) :
    1 / u - 1 / v ≤ pot β v - pot β u := by
  have h1 := one_lt_log hu
  have h2 : Real.log (Real.log u) ≤ Real.log (Real.log v) :=
    Real.log_le_log (zero_lt_one.trans h1) (Real.log_le_log (zero_lt_four.trans_le hu) huv)
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  unfold pot
  linarith only [h3]

theorem pot_mono {β u v : ℝ} (hβ : 0 ≤ β) (hu : 4 ≤ u) (huv : u ≤ v) : pot β u ≤ pot β v := by
  have h1 := pot_sub hβ hu huv
  have h2 : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (zero_lt_four.trans_le hu) huv
  linarith only [h1, h2]

theorem pot_add_le {β u t : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hu : 4 ≤ u) (ht : 0 ≤ t) :
    pot β (u + t) ≤ pot β u + t := by
  have hu0 : 0 < u := zero_lt_four.trans_le hu
  have h1 := one_lt_log hu
  have h2 : Real.log (u + t) ≤ Real.log u + t / 4 := by
    have h3 : u + t = u * (1 + t / u) := by field_simp
    rw [h3, Real.log_mul hu0.ne' (by positivity)]
    have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t / u)
    have h5 : t / u ≤ t / 4 := by gcongr
    linarith only [h4, h5]
  have h6 : Real.log (Real.log (u + t)) ≤ Real.log (Real.log u) + t / 4 := by
    have h7 : Real.log u + t / 4 ≤ Real.log u * (1 + t / 4) := by nlinarith only [ht, h1]
    calc Real.log (Real.log (u + t)) ≤ Real.log (Real.log u * (1 + t / 4)) := by
          refine Real.log_le_log ?_ (h2.trans h7)
          exact lt_of_lt_of_le (zero_lt_one.trans h1) (Real.log_le_log hu0 (by exact le_add_of_nonneg_right ht : u ≤ u + t))
      _ = Real.log (Real.log u) + Real.log (1 + t / 4) := Real.log_mul (by linarith only [h1]) (by positivity)
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t / 4)
          linarith only [this]
  have h8 : 1 / u - 1 / (u + t) ≤ t / 4 := by
    rw [div_sub_div _ _ hu0.ne' ((add_pos_of_pos_of_nonneg hu0 ht).ne'), div_le_div_iff₀ (mul_pos hu0 (add_pos_of_pos_of_nonneg hu0 ht)) (by norm_num)]
    nlinarith only [mul_nonneg ht hu0.le, ht, hu0, hu]
  have h9 : β * Real.log (Real.log (u + t)) ≤ β * Real.log (Real.log u) + t / 4 := by
    calc _ ≤ β * (Real.log (Real.log u) + t / 4) := by gcongr
      _ = β * Real.log (Real.log u) + β * (t / 4) := by ring
      _ ≤ _ := by nlinarith only [hβ1, ht]
  unfold pot
  linarith only [ht, h8, h9]

/-- The inequalities for a large height `Θ h`, with `ρ = T(h)`. Here `c` bounds a few constants and
`A` is the constant of the strips. -/
structure Big (Θ : ℝ → ℝ) (b b' A c h : ℝ) : Prop where
  h100 : 100 ≤ Θ h
  hA : A ≤ Θ h
  drift : ∀ β : ℝ, 0 ≤ β →
    (pot β (Θ h + 1) + pot β (leftStep b' (Θ h))) / 2 ≤ pot β (Θ h) - 1 / (4 * Θ h ^ 3)
  left_le : leftStep b' (Θ h) ≤ Θ h
  le_left : Θ h - 1 ≤ leftStep b' (Θ h)
  slow : ht Θ (Θ h ^ 20) + 1 ≤ Θ h / 2
  hsq : ∀ x, 0 ≤ x → x ≤ tower h ^ 2 → ht Θ x ≤ Θ h + 1 / (100 * Θ h ^ 3)
  left : ∀ x, 0 ≤ x → x ≤ tower h ^ 2 → 4 ≤ ht Θ x → leftStep b (ht Θ x) ≤ leftStep b' (Θ h)
  range : 4 * tower h + ⌈Real.sqrt (tower h)⌉₊ + c ≤ tower h ^ 2
  err1 : (16 + A) * (Real.log (tower h) / Real.sqrt (tower h)) ≤ 1 / (100 * Θ h ^ 3)
  err2 : 200 * ((⌈Real.sqrt (tower h)⌉₊ + 7) / tower h)
    + 50 * ((⌈Real.sqrt (tower h)⌉₊ + c) / tower h) ≤ 2 / (100 * Θ h ^ 3)
  wide : 7 * (⌈Real.sqrt (tower h)⌉₊ + 7) ≤ tower h
  loglen : 1 ≤ Real.log (tower h)

set_option maxHeartbeats 4000000 in
theorem eventually_big {Θ : ℝ → ℝ} {K : ℝ} (hΘ : Rescaling Θ K) {b b' A c : ℝ} (hb : 0 ≤ b) (hbb : b < b') (hb' : b' < 1) (hA : 0 ≤ A)
    (hc : 0 ≤ c) : ∀ᶠ h : ℝ in atTop, Big Θ b b' A c h := by
  have hK1 := hΘ.one_le
  have hK0 : 0 < K := by linarith only [hK1]
  have hslow : ∀ᶠ h : ℝ in atTop, h ^ 20 ≤ tower (h / 2 - 2) := by
    have h1 := (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually
      (pow_le_tower 2 20 (2 ^ 20))
    filter_upwards [h1] with h hh
    simp only [id, Nat.cast_ofNat] at hh
    refine le_trans (le_of_eq ?_) hh
    rw [div_pow]; ring
  filter_upwards [hΘ.tendsto.eventually_ge_atTop 100, hΘ.tendsto.eventually_ge_atTop A,
    hΘ.tendsto.eventually_ge_atTop (1 + 2 * b), hΘ.tendsto.eventually (drift_recurrent_log hb'),
    hΘ.tendsto.eventually hslow, hΘ.pow_le 2 3 (600 * K), hΘ.pow_le 2 2 (6 * K / (b' - b)),
    hΘ.pow_le 1 3 (800 * (16 + A)), hΘ.pow_le 1 3 (800 * (3000 + 50 * c)),
    hΘ.pow_le 1 1 1, eventually_ge_atTop 100, pow_le_tower 2 0 100]
    with u h100 hhA hh2b hdr hsl hT2 hT2' hT1 hT1' hT1'' hu hT0
  set h := Θ u with hh
  have h0 : 0 < h := by linarith only [hb, hbb, hb', h100]
  have hh3 : (1 : ℝ) ≤ h ^ 3 := one_le_pow₀ (by linarith only [hb, hbb, hb', h100])
  have hlog1 : 1 < Real.log h := one_lt_log (by linarith only [hb, hbb, hb', h100])
  have hlogh : Real.log h ≤ h := by linarith only [Real.log_le_sub_one_of_pos h0, hb, hbb, hb', h0]
  set ρ := tower u with hρ
  set y := tower (u - 1) with hy
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, one_mul, pow_zero, mul_one] at hT2 hT2' hT1 hT1' hT1'' hT0
  have hyh : h ≤ y := hT1''
  have hy0 : 0 < y := by linarith only [hb, hbb, hb', h100, hT1'']
  have hρexp : ρ = Real.exp y := by
    rw [hρ, hy, ← tower_add_one (by linarith only [hu] : 0 ≤ u - 1)]; congr 1; ring
  have hlogρ : Real.log ρ = y := by rw [hρexp, Real.log_exp]
  have hρ0 : 0 < ρ := by rw [hρexp]; exact Real.exp_pos _
  set r := Real.sqrt ρ with hr
  have hrr : r * r = ρ := Real.mul_self_sqrt hρ0.le
  have hrexp : r = Real.exp (y / 2) := by
    rw [hr, hρexp, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  have hry : y ^ 2 / 8 ≤ r := by
    have := Real.quadratic_le_exp_of_nonneg (by exact (div_pos hy0 Nat.ofNat_pos).le : 0 ≤ y / 2)
    rw [hrexp]; linarith only [show (y / 2) ^ 2 / 2 = y ^ 2 / 8 by ring, hb, hbb, hb', h100, hT1'', this]
  have hr0 : 0 < r := by rw [hrexp]; exact Real.exp_pos _
  have hyy : 100 * y ≤ y ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (h100.trans hyh) hy0.le
  have hyr : y / r ≤ 8 / y := by
    rw [div_le_div_iff₀ hr0 hy0]; linarith only [sq y, hry]
  have hr1 : 100 ≤ r := by linarith only [hb, hbb, hb', h100, hT1'', hry, hyy]
  have hr2 : 100 * r ≤ r * r := mul_le_mul_of_nonneg_right hr1 hr0.le
  have hrinv : 1 / r ≤ 8 / y := by
    refine le_trans ?_ hyr
    gcongr
    linarith only [hb, hbb, hb', h100, hT1'']
  set Lh := (⌈r⌉₊ : ℝ) with hLh
  have hL1 : r ≤ Lh := Nat.le_ceil r
  have hL2 : Lh ≤ r + 1 := (Nat.ceil_lt_add_one hr0.le).le
  have ht0 : 0 < tower (u - 2) := by linarith only [hT0]
  -- heights of numbers below `ρ²`
  have hsq₀ : ∀ x, 0 ≤ x → x ≤ ρ ^ 2 → height x ≤ u + 6 / tower (u - 2) := by
    intro x hx0 hx
    have h1 : height x ≤ height (ρ ^ 2) := height_mono hx0 hx
    have h2 : Real.log (ρ ^ 2) = 2 * y := by rw [Real.log_pow, hlogρ]; norm_num
    have h3 : tower (u - 2) ≤ Real.log (Real.log (ρ ^ 2)) := by
      rw [h2]
      have h4 : Real.log y = tower (u - 2) := by
        rw [hy, log_tower (by linarith only [hu])]; congr 1; ring
      rw [← h4]
      exact Real.log_le_log hy0 (by linarith only [hb, hbb, hb', h100, hT1''])
    have h5 := height_rpow (x := ρ ^ 2) (a := 1 / 2) (one_lt_pow₀ (by linarith only [hb, hbb, hb', h100, hT1'', hrr, hry, hyy, hr2]) two_ne_zero)
      (by norm_num) (by norm_num) (by
        have : -3 ≤ Real.log (1 / 4 : ℝ) := log_third.2.1
        exact this.trans (Real.log_le_log (by norm_num) (by norm_num)))
      (by linarith only [hb, hbb, hb', hT0, h3])
    have h6 : (ρ ^ 2) ^ (1 / 2 : ℝ) = ρ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hρ0.le]
    rw [h6, hρ, height_tower u (by linarith only [hu])] at h5
    have h7 : 6 / Real.log (Real.log (ρ ^ 2)) ≤ 6 / tower (u - 2) := by gcongr
    rw [← hρ] at h5
    linarith only [h1, h5, h7]
  have hsq' : ∀ x, 0 ≤ x → x ≤ ρ ^ 2 → ht Θ x ≤ h + K * (6 / tower (u - 2)) := by
    intro x hx0 hx
    have := hΘ.lower (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) ht0.le)
      (sub_le_iff_le_add.2 (hsq₀ x hx0 hx))
    exact sub_le_iff_le_add.1 this
  have ht1 : K * (6 / tower (u - 2)) ≤ 1 / (100 * h ^ 3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht0 (by positivity)]; linarith only [hT2]
  have ht2 : K * (6 / tower (u - 2)) ≤ (b' - b) / (h * Real.log h) := by
    have hbb0 : 0 < b' - b := sub_pos.2 hbb
    have h1 : K * (6 / tower (u - 2)) ≤ (b' - b) / h ^ 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht0 (pow_pos h0 _)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hbb0] at hT2'
      linarith only [hT2']
    refine h1.trans ?_
    gcongr
    rw [sq]; exact mul_le_mul_of_nonneg_left hlogh h0.le
  have ht3 : (0 : ℝ) ≤ K * (6 / tower (u - 2)) := by positivity
  have hstep : leftStep b h + (b' - b) / (h * Real.log h) = leftStep b' h := by
    unfold leftStep; ring
  refine ⟨h100, hhA, fun β hβ => ?_, ?_, ?_, ?_, fun x hx0 hx => (hsq' x hx0 hx).trans (by linarith only [ht1]),
    fun x hx0 hx h4 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hdr β hβ
    unfold pot
    linarith only [this]
  · unfold leftStep
    have h1 : 1 / h ≤ 1 / 100 := by gcongr
    have h2 : b' / (h * Real.log h) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [le_mul_of_one_le_right h0.le hlog1.le, hb', h100, h0, hlog1]
    linarith only [hb, hbb, hb', h1, h2]
  · unfold leftStep
    have h1 : 0 ≤ 1 / h := by positivity
    have h2 : 0 ≤ b' / (h * Real.log h) := div_nonneg ((hb.trans_lt hbb).le) ((mul_pos h0 (one_pos.trans hlog1)).le)
    linarith only [h1, h2]
  · have h1 := height_mono (by positivity) hsl
    rw [height_tower _ (by linarith only [h100])] at h1
    have h2 := (hΘ.near (height_nonneg (by positivity : 0 ≤ h ^ 20))).2
    unfold ht
    linarith only [h1, h2]
  · have h1 := hsq' x hx0 hx
    by_cases h2 : 1 + 2 * b ≤ ht Θ x
    · have h3 := leftStep_le hb h4 h2 ht3 (ht1.trans (by
        rw [div_le_one (by positivity)]; linarith only [hb, hbb, hb', hh3])) (by linarith only [h1] : ht Θ x - K * (6 / tower (u - 2)) ≤ h)
      linarith
    · push Not at h2
      have hlx := one_lt_log h4
      have h5 : leftStep b (ht Θ x) ≤ ht Θ x := by
        unfold leftStep
        have h6 : 1 / ht Θ x ≤ 1 / 4 := by gcongr
        have h7 : b / (ht Θ x * Real.log (ht Θ x)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (mul_pos (Nat.ofNat_pos.trans_le h4) (one_pos.trans hlx)) (by norm_num)]
          linarith [le_mul_of_one_le_right (by linarith : 0 ≤ ht Θ x) hlx.le]
        linarith only [hb, hbb, hb', h4, h2]
      have h8 : h - 1 ≤ leftStep b' h := by
        unfold leftStep
        have h1 : 0 ≤ 1 / h := by positivity
        have h2 : 0 ≤ b' / (h * Real.log h) := div_nonneg (by linarith only [hb, hbb, hb', h4, h2]) ((mul_pos h0 (one_pos.trans hlog1)).le)
        linarith
      linarith only [hb, hbb, hb', h4, h2]
  · have h1 : c ≤ y := by linarith [le_mul_of_one_le_right (by linarith : 0 ≤ 800 * (3000 + 50 * c)) hh3]
    have h2 : y ≤ r := by linarith only [hb, hbb, hb', h100, hT1'', hry, hyy]
    have h3 : r ≤ ρ := by linarith only [hb, hbb, hb', h100, hT1'', hrr, hry, hyy, hr2]
    have h4 : 7 ≤ ρ := by linarith only [hb, hbb, hb', h100, hT1'', hrr, hry, hyy, hr2]
    calc 4 * ρ + Lh + c ≤ 7 * ρ := by linarith only [hb, hbb, hb', h100, hT1'', hrr, hry, hyy, hr2, hL2, h1]
      _ ≤ ρ * ρ := by gcongr
      _ = ρ ^ 2 := by ring
  · rw [hlogρ]
    calc (16 + A) * (y / r) ≤ (16 + A) * (8 / y) := by gcongr
      _ ≤ _ := by
          rw [← mul_div_assoc, div_le_div_iff₀ hy0 (by positivity)]
          linarith
  · have h1 : (Lh + 7) / ρ ≤ 9 * (1 / r) := by
      rw [← hrr, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hr0]
      linarith [mul_le_mul_of_nonneg_right (by linarith : Lh + 7 ≤ 9 * r) hr0.le]
    have h2 : (Lh + c) / ρ ≤ (2 + c) * (1 / r) := by
      rw [← hrr, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hr0 hr0) hr0]
      have h3 : Lh + c ≤ (2 + c) * r := by linarith [le_mul_of_one_le_right hc (by linarith : 1 ≤ r)]
      linarith only [mul_le_mul_of_nonneg_right h3 hr0.le, h3, hr0]
    have h3 : (3000 + 50 * c) * (1 / r) ≤ (3000 + 50 * c) * (8 / y) := by gcongr
    have h4 : (3000 + 50 * c) * (8 / y) ≤ 1 / (100 * h ^ 3) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hy0 (by positivity)]
      linarith only [hT1']
    have h5 : 2 / (100 * h ^ 3) = 1 / (100 * h ^ 3) + 1 / (100 * h ^ 3) := by ring
    have h6 : 0 ≤ 1 / (100 * h ^ 3) := by positivity
    have h7 : 0 ≤ 1 / r := (div_pos one_pos hr0).le
    rw [h5]
    linarith only [ht1, ht3, h1, h2, h3, h4, h7]
  · linarith only [hb, hbb, hb', h100, hT1'', hrr, hry, hyy, hr2, hL2]
  · rw [hlogρ]; linarith only [hb, hbb, hb', h100, hT1'']

end ExpEscape
