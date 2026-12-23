import Solutions.ExpEscape_Step
import Solutions.ExpEscape_Walk

/-! The averages of the fraction over windows of heights converge to one limit `L`, whatever the
length of the window. Climbing from a tiny window to large heights gives a bound for tiny windows,
hence for single points. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-- The average over a window of heights. -/
noncomputable def wavg (E : Set ℂ) (c x : ℝ) : ℝ := (∫ s in x..x + c, gh E s) / c

theorem window_eq (E : Set ℂ) {c : ℝ} (hc : 0 < c) (x : ℝ) : ∫ s in x..x + c, gh E s = wavg E c x * c := by
  rw [wavg, div_mul_cancel₀ _ hc.ne']

theorem wavg_nonneg (E : Set ℂ) {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ wavg E c x :=
  div_nonneg (window_nonneg E (le_add_of_nonneg_right hc.le)) hc.le

theorem wavg_le_one {E : Set ℂ} (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c) (x : ℝ) : wavg E c x ≤ 1 := by
  rw [wavg, div_le_one hc]
  have := window_le hE (show x ≤ x + c by exact le_add_of_nonneg_right hc.le)
  linarith only [this]

theorem wavg_compl {E : Set ℂ} (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    wavg Eᶜ c x = 1 - wavg E c x := by
  have h1 : ∀ s, gh Eᶜ s = 1 - gh E s := fun s => frac_compl hE _
  unfold wavg
  simp_rw [h1]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((continuous_gh hE).intervalIntegrable _ _), intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul, mul_one, sub_div, div_self hc.ne']

/-- Moving the ends of a window. -/
theorem window_compare {E : Set ℂ} (hE : MeasurableSet E) (a b a' b' : ℝ) :
    ∫ s in a..b, gh E s ≤ (∫ s in a'..b', gh E s) + |a - a'| + |b - b'| := by
  have hi : ∀ p q, IntervalIntegrable (gh E) volume p q := fun p q => (continuous_gh hE).intervalIntegrable _ _
  have hb : ∀ p q, ∫ s in p..q, gh E s ≤ |q - p| := by
    intro p q
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1) (f := gh E)
      (fun s _ => by rw [Real.norm_of_nonneg (gh_nonneg _ _)]; exact gh_le_one _ _)
    rw [one_mul, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have h1 : ∫ s in a..b, gh E s = (∫ s in a..a', gh E s) + (∫ s in a'..b', gh E s) + ∫ s in b'..b, gh E s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h2 := hb a a'
  have h3 := hb b' b
  rw [abs_sub_comm] at h2
  linarith only [h1, h2, h3]

/-- For a fixed length the averages are nearly subharmonic. -/
theorem wavg_step {lam : ℂ} {del : ℝ} {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) {x c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hex : e ⌊x⌋₊ ≤ 1 / 2) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E)
    (hstep : ∀ E : Set ℂ, MeasurableSet E → (∀ z, expMap lam z ∈ E ↔ z ∈ E) →
        ∀ c βR βL : ℝ, 0 < c → c ≤ 1 → 0 ≤ βR → 0 ≤ βL →
          (∀ a c', |a - (x + 1)| ≤ e ⌊x⌋₊ → |c' - c| ≤ e ⌊x⌋₊ * c → 0 < c' →
            ∫ s in a..a + c', gh E s ≤ βR * c') →
          (∀ a c', |a - (x - del)| ≤ e ⌊x⌋₊ → |c' - c| ≤ e ⌊x⌋₊ * c → 0 < c' →
            ∫ s in a..a + c', gh E s ≤ βL * c') →
          ∫ s in x..x + c, gh E s ≤ ((βR + βL) / 2 + e ⌊x⌋₊) * c) :
    wavg E c x ≤ (wavg E c (x + 1) + wavg E c (x - del)) / 2 + (8 / c + 1) * e ⌊x⌋₊ := by
  set t := e ⌊x⌋₊ with ht
  have ht0 : 0 ≤ t := he0 _
  have key : ∀ y a c', |a - y| ≤ t → |c' - c| ≤ t * c → 0 < c' →
      ∫ s in a..a + c', gh E s ≤ (wavg E c y + 8 / c * t) * c' := by
    intro y a c' ha hc' hc'0
    have h1 := window_compare hE a (a + c') y (y + c)
    rw [window_eq E hc y] at h1
    have h2 := abs_le.1 ha
    have h3 := abs_le.1 hc'
    have h4 : |a + c' - (y + c)| ≤ t + t * c := by rw [abs_le]; constructor <;> linarith
    have h5 : t * c ≤ 1 / 2 * c := mul_le_mul_of_nonneg_right hex hc.le
    have h6 : t * c ≤ t * 1 := mul_le_mul_of_nonneg_left hc1 ht0
    have h7 := wavg_nonneg E hc y
    have h8 := wavg_le_one hE hc y
    have h9 : wavg E c y * (c - c') ≤ t * c := by
      calc wavg E c y * (c - c') ≤ wavg E c y * (t * c) := mul_le_mul_of_nonneg_left (by linarith) h7
        _ ≤ 1 * (t * c) := mul_le_mul_of_nonneg_right h8 (mul_nonneg ht0 hc.le)
        _ = t * c := one_mul _
    have h10 : 4 * t ≤ 8 / c * t * c' := by
      calc 4 * t = 8 / c * t * (c / 2) := by field_simp; ring
        _ ≤ 8 / c * t * c' := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [ha, h1, h4, h6, h9, h10]
  have h1 := hstep E hE hinv c (wavg E c (x + 1) + 8 / c * t) (wavg E c (x - del) + 8 / c * t) hc hc1
    (by have := wavg_nonneg E hc (x + 1); positivity) (by have := wavg_nonneg E hc (x - del); positivity)
    (key _) (key _)
  rw [window_eq E hc x] at h1
  have h2 := le_of_mul_le_mul_right h1 hc
  linarith only [h2]

/-- For a fixed length the averages converge. -/
theorem wavg_tendsto {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1) (hirr : Irrational del)
    (hL : LogRegular lam del) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ Tendsto (wavg E c) atTop (𝓝 L) := by
  obtain ⟨e, he0, hes, hstep⟩ := window_step h h1 h2 hL
  have hflT : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hstep.and (hflT.eventually
    (hes.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine exists_limit h1 h2 hirr (wavg_nonneg E hc) (wavg_le_one hE hc) (A := 2 / c) (X := X) (div_pos Nat.ofNat_pos hc) ?_
    (e := fun k => (8 / c + 1) * e k) (fun k => mul_nonneg (by positivity) (he0 k)) (hes.mul_left _) ?_ ?_
  · intro x y _ _
    have h3 := window_compare hE x (x + c) y (y + c)
    rw [window_eq E hc x, window_eq E hc y, add_sub_add_right_eq_sub] at h3
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) hc
    field_simp
    ring
  · intro x hx
    exact wavg_step he0 hc hc1 (hX x hx).2 hE hinv (hX x hx).1
  · intro x hx
    have h3 := wavg_step he0 hc hc1 (hX x hx).2 hE.compl (fun z => not_congr (hinv z)) (hX x hx).1
    rw [wavg_compl hE hc, wavg_compl hE hc, wavg_compl hE hc] at h3
    linarith only [h3]

/-- The limit does not depend on the length: here for the lengths `2⁻ⁿ`. -/
theorem wavg_common {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1) (hirr : Irrational del)
    (hL : LogRegular lam del) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ ∀ n : ℕ, Tendsto (wavg E ((1 / 2) ^ n)) atTop (𝓝 L) := by
  obtain ⟨L, hL0, hL1, hLt⟩ := wavg_tendsto h h1 h2 hirr hL hE hinv one_pos le_rfl
  refine ⟨L, hL0, hL1, fun n => ?_⟩
  induction n with
  | zero => simpa using hLt
  | succ n ih =>
    set c : ℝ := (1 / 2) ^ (n + 1) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcc : (1 / 2 : ℝ) ^ n = c + c := by rw [hc, pow_succ]; ring
    obtain ⟨L', -, -, hLt'⟩ := wavg_tendsto h h1 h2 hirr hL hE hinv hc0 hc1
    have h3 : ∀ x, wavg E ((1 / 2) ^ n) x = (wavg E c x + wavg E c (x + c)) / 2 := by
      intro x
      have hi : ∀ p q, IntervalIntegrable (gh E) volume p q :=
        fun p q => (continuous_gh hE).intervalIntegrable _ _
      rw [hcc, wavg, wavg, wavg, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals (hi x (x + c)) (hi (x + c) (x + c + c))]
      field_simp
      ring
    have h4 : Tendsto (wavg E ((1 / 2) ^ n)) atTop (𝓝 ((L' + L') / 2)) := by
      rw [funext h3]
      exact (hLt'.add (hLt'.comp (tendsto_atTop_add_const_right _ c tendsto_id))).div_const 2
    have h5 := tendsto_nhds_unique ih h4
    rw [h5, add_self_div_two]
    exact hLt'

/-- Long windows, uniformly. -/
theorem window_uniform {E : Set ℂ} (hE : MeasurableSet E) {L : ℝ} (hL1 : L ≤ 1)
    (hlim : ∀ n : ℕ, Tendsto (wavg E ((1 / 2) ^ n)) atTop (𝓝 L)) {η g : ℝ} (hη : 0 < η) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ R : ℝ, ∀ x, R ≤ x → ∀ c, η ≤ c → ∫ s in x..x + c, gh E s ≤ (L + g) * c := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < g * η / 4 by exact div_pos (mul_pos hg hη) Nat.ofNat_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  set d : ℝ := (1 / 2) ^ n with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((hlim n).eventually (gt_mem_nhds (show L < L + g / 2 by linarith only [hg])))
  refine ⟨R, fun x hx c hc => ?_⟩
  have hc0 : 0 < c := hη.trans_le hc
  have hi : ∀ p q, IntervalIntegrable (gh E) volume p q := fun p q => (continuous_gh hE).intervalIntegrable _ _
  have hL0 : 0 ≤ L + g / 2 := (wavg_nonneg E hd0 R).trans (hR R le_rfl).le
  have hN : ∀ N : ℕ, ∫ s in x..x + N * d, gh E s ≤ (L + g / 2) * (N * d) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : x + ((N + 1 : ℕ) : ℝ) * d = x + N * d + d := by push_cast; ring
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi x (x + N * d)) (hi _ _), window_eq E hd0]
      have h2 := hR (x + N * d) (hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd0.le)))
      have h3 := mul_le_mul_of_nonneg_right h2.le hd0.le
      push_cast
      linarith only [ih, h3]
  have h1 := hN ⌈c / d⌉₊
  have h2 : c ≤ ⌈c / d⌉₊ * d := by rw [← div_le_iff₀ hd0]; exact Nat.le_ceil _
  have h3 : (⌈c / d⌉₊ : ℝ) * d ≤ c + d := by
    have := (Nat.ceil_lt_add_one (div_nonneg hc0.le hd0.le)).le
    have h4 := mul_le_mul_of_nonneg_right this hd0.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne'] at h4
  have h4 : ∫ s in x..x + c, gh E s ≤ ∫ s in x..x + ⌈c / d⌉₊ * d, gh E s := by
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hi x (x + c)) (hi (x + c) (x + ⌈c / d⌉₊ * d))
    have h6 := window_nonneg E (show x + c ≤ x + ⌈c / d⌉₊ * d by linarith only [h2])
    linarith only [h5, h6]
  have h5 := mul_le_mul_of_nonneg_left h3 hL0
  have h6 : (L + g / 2) * d ≤ 2 * d := mul_le_mul_of_nonneg_right (by linarith only [hL1, hg1]) hd0.le
  have h7 : g * η ≤ g * c := mul_le_mul_of_nonneg_left hc hg.le
  linarith only [hn, h1, h4, h5, h6, h7]

set_option maxHeartbeats 1000000 in
/-- **The climb.** For large `x`, every window from `x`, however short, has average at most
`L + ε + 4c`. -/
theorem climb {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hLog : LogRegular lam del) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hlim : ∀ n : ℕ, Tendsto (wavg E ((1 / 2) ^ n)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ c, 0 < c → ∫ s in x..x + c, gh E s ≤ (L + ε + 4 * c) * c := by
  obtain ⟨e, he0, hes, hstep⟩ := window_step h h1 h2 hLog
  obtain ⟨γ, κ, t, hγ, hκ, hκ1, ht0, ht1, hrate⟩ := exists_rate h1 h2
  have hflT : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have htm : 0 < min t (1 / 2) := lt_min ht0 (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hstep.and (hflT.eventually
    (hes.tendsto_atTop_zero.eventually (ge_mem_nhds htm))))
  -- the potential
  have hes10 : Summable fun k => 10 * e k := hes.mul_left 10
  have htail := (tendsto_sum_nat_add fun k => 10 * e k).const_mul (Real.exp γ / κ)
  rw [mul_zero] at htail
  have hε2 : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  obtain ⟨J, hJX, hJ⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop X).and
    (htail.eventually (ge_mem_nhds hε2))).exists
  obtain ⟨W, hWa, hW0, hW2, hWs, hWb⟩ := exists_potential hγ hκ hrate (fun k => by have := he0 k; exact mul_nonneg Nat.ofNat_pos.le this) hes10 J
  have hW3 : ∀ x, W x ≤ 3 := fun x => by
    have := hWb x
    have := wpot_le_one γ J x
    have := hJ.trans (min_le_right _ _)
    linarith
  -- the induction, for windows longer than `η`
  have hind : ∀ η : ℝ, 0 < η → ∀ g : ℝ, 0 < g → g ≤ 1 → ∃ R : ℝ, ∀ k : ℕ, ∀ x c : ℝ, 0 < c →
      ∫ s in x..x + c, gh E s ≤
        (L + g + W x + c * (1 + W x) + η / c * (1 + W x) + (1 - κ) ^ k * Real.exp (γ * (R - x))) * c := by
    intro η hη g hg hg1
    obtain ⟨R, hR⟩ := window_uniform hE hL1 hlim hη hg hg1
    refine ⟨R, fun k => ?_⟩
    have triv : ∀ x c b : ℝ, 0 < c → 1 ≤ b → ∫ s in x..x + c, gh E s ≤ b * c := by
      intro x c b hc hb
      have h3 := window_le hE (show x ≤ x + c by exact le_add_of_nonneg_right hc.le)
      have h4 := mul_le_mul_of_nonneg_right hb hc.le
      linarith only [h3, h4]
    have hκ' : 0 ≤ 1 - κ := sub_nonneg.2 hκ1.le
    induction k with
    | zero =>
      intro x c hc
      have hWx := hW0 x
      have hηc : 0 < η / c := div_pos hη hc
      have hex := Real.exp_pos (γ * (R - x))
      have h5 : 0 ≤ c * (1 + W x) := (mul_pos hc (add_pos_of_pos_of_nonneg one_pos hWx)).le
      have h6 : 0 ≤ η / c * (1 + W x) := (mul_pos hηc (add_pos_of_pos_of_nonneg one_pos hWx)).le
      rcases lt_or_ge c η with h3 | h3
      · refine triv x c _ hc ?_
        have h7 : 1 ≤ η / c := by rw [one_le_div hc]; exact h3.le
        have h8 : 0 ≤ η / c * W x := mul_nonneg hηc.le hWx
        rw [pow_zero, one_mul]
        linarith only [h7, h8, h5, hex, hL0, hg, hWx]
      · rcases le_or_gt R x with h4 | h4
        · refine (hR x h4 c h3).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
          rw [pow_zero, one_mul]
          linarith only [h5, h6, hex, hWx]
        · refine triv x c _ hc ?_
          have h7 : 1 ≤ Real.exp (γ * (R - x)) := Real.one_le_exp (mul_nonneg hγ.le (sub_nonneg.2 h4.le))
          rw [pow_zero, one_mul]
          linarith only [h5, h6, h7, hL0, hg, hWx]
    | succ k ih =>
      intro x c hc
      have hWx := hW0 x
      have hηc : 0 < η / c := div_pos hη hc
      have hD : ∀ y, 0 ≤ (1 - κ) ^ k * Real.exp (γ * (R - y)) := fun y => by exact mul_nonneg (pow_nonneg hκ' _) (Real.exp_pos _).le
      have hD' : 0 ≤ (1 - κ) ^ (k + 1) * Real.exp (γ * (R - x)) := mul_nonneg (pow_nonneg hκ' _) (Real.exp_pos _).le
      have h5 : 0 ≤ c * W x := mul_nonneg hc.le hWx
      have h6 : 0 ≤ η / c * (1 + W x) := (mul_pos hηc (add_pos_of_pos_of_nonneg one_pos hWx)).le
      rcases le_or_gt x J with h3 | h3
      · refine triv x c _ hc ?_
        linarith only [hW2 x h3, h5, h6, hD', hL0, hg, hc]
      rcases le_or_gt 1 c with h4 | h4
      · refine triv x c _ hc ?_
        linarith only [h4, h5, h6, hD', hL0, hg, hWx]
      obtain ⟨hst, hex⟩ := hX x (hJX.trans h3.le)
      set r := e ⌊x⌋₊ with hr
      have hr0 : 0 ≤ r := he0 _
      have hrt : r ≤ t := hex.trans (min_le_left _ _)
      have hr2 : r ≤ 1 / 2 := hex.trans (min_le_right _ _)
      -- the bound for windows near `y`
      have hnear : ∀ y a c' : ℝ, |a - y| ≤ r → |c' - c| ≤ r * c → 0 < c' →
          ∫ s in a..a + c', gh E s ≤ (L + g + W (y - t) + c * (1 + r) * (1 + W (y - t))
            + η / c * (1 + 2 * r) * (1 + W (y - t)) + (1 - κ) ^ k * Real.exp (γ * (R - (y - t)))) * c' := by
        intro y a c' ha hc' hc'0
        have ha1 : y - t ≤ a := by linarith only [(abs_le.1 ha).1, hrt, ha]
        have hc1 := abs_le.1 hc'
        have hWa1 : W a ≤ W (y - t) := hWa ha1
        have hWa0 := hW0 a
        have hc2 : c' ≤ c * (1 + r) := by linarith
        have hc3 : η / c' ≤ η / c * (1 + 2 * r) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hc'0 hc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          have h7 : c * (1 - r) * (1 + 2 * r) ≤ c' * (1 + 2 * r) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have h8 : 0 ≤ c * (r * (1 - 2 * r)) := mul_nonneg hc.le (mul_nonneg hr0 (by linarith only [hr2]))
          linarith only [h7, h8]
        refine (ih a c' hc'0).trans (mul_le_mul_of_nonneg_right ?_ hc'0.le)
        have hWa2 : 1 + W a ≤ 1 + W (y - t) := by linarith only [hWa1]
        have hWa3 : 0 ≤ 1 + W a := by linarith only [hWa0]
        refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl hWa1)
          (mul_le_mul hc2 hWa2 hWa3 (mul_nonneg hc.le (by linarith only [hr0]))))
          (mul_le_mul hc3 hWa2 hWa3 (mul_nonneg hηc.le (by linarith only [hr0]))))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [ha1]) hγ.le))
            (pow_nonneg hκ' k))
      have hsum := hWs x h3.le
      set Wr := W (x + 1 - t) with hWr
      set Wl := W (x - del - t) with hWl
      have hWr0 : 0 ≤ Wr := hW0 _
      have hWl0 : 0 ≤ Wl := hW0 _
      have hfin := hst E hE hinv c _ _ hc h4.le (by have := hD (x + 1 - t); positivity)
        (by have := hD (x - del - t); positivity) (hnear (x + 1)) (hnear (x - del))
      refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
      set S := (Wr + Wl) / 2 with hS
      have hS0 : 0 ≤ S := div_nonneg (add_nonneg hWr0 hWl0) Nat.ofNat_pos.le
      have hS1 : S ≤ W x - 10 * r := by linarith only [hsum]
      have hrW : r * W x ≤ r * 3 := mul_le_mul_of_nonneg_left (hW3 x) hr0
      have hrS : r * S ≤ r * W x := mul_le_mul_of_nonneg_left (by linarith only [hS1, hr0]) hr0
      have p1 : (1 + r) * (1 + S) ≤ 1 + W x := by linarith only [hS1, hrW, hrS, hr0]
      have p2 : (1 + 2 * r) * (1 + S) ≤ 1 + W x := by linarith only [hS1, hrW, hrS, hr0]
      have p3 := mul_le_mul_of_nonneg_left p1 hc.le
      have p4 := mul_le_mul_of_nonneg_left p2 hηc.le
      have p5 : ((1 - κ) ^ k * Real.exp (γ * (R - (x + 1 - t))) + (1 - κ) ^ k * Real.exp (γ * (R - (x - del - t)))) / 2
          ≤ (1 - κ) ^ (k + 1) * Real.exp (γ * (R - x)) := by
        have q1 : Real.exp (γ * (R - (x + 1 - t))) = Real.exp (γ * (R - x)) * Real.exp (-(γ * (1 - t))) := by
          rw [← Real.exp_add]; congr 1; ring
        have q2 : Real.exp (γ * (R - (x - del - t))) = Real.exp (γ * (R - x)) * Real.exp (γ * (del + t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [q1, q2, pow_succ]
        have q3 := mul_le_mul_of_nonneg_left hrate (show 0 ≤ (1 - κ) ^ k * Real.exp (γ * (R - x)) by exact mul_nonneg (pow_nonneg hκ' _) (Real.exp_pos _).le)
        linarith only [q3]
      have p6 : S + r ≤ W x := by linarith only [hS1, hr0]
      have p7 : (c * (1 + r) * (1 + Wr) + c * (1 + r) * (1 + Wl)) / 2 = c * ((1 + r) * (1 + S)) := by rw [hS]; ring
      have p8 : (η / c * (1 + 2 * r) * (1 + Wr) + η / c * (1 + 2 * r) * (1 + Wl)) / 2
          = η / c * ((1 + 2 * r) * (1 + S)) := by rw [hS]; ring
      rw [← p7] at p3
      rw [← p8] at p4
      linarith only [p3, p4, p5, p6, hS]
  -- the limit
  have hwz := (tendsto_wpot hγ J).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by exact div_pos hε Nat.ofNat_pos))
  filter_upwards [hwz] with x hx c hc
  have hWε : W x ≤ ε := by
    have h3 := hWb x
    have h4 := hJ.trans (min_le_left _ _)
    linarith only [hx, h3, h4]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set g := min 1 (δ / (6 * c)) with hg
  have hg0 : 0 < g := lt_min one_pos (div_pos hδ (mul_pos Nat.ofNat_pos hc))
  have hgc : 6 * (g * c) ≤ δ := by
    have h3 : g ≤ δ / (6 * c) := min_le_right _ _
    rw [le_div_iff₀ (mul_pos Nat.ofNat_pos hc)] at h3
    linarith only [h3]
  obtain ⟨R, hR⟩ := hind (g * c) (mul_pos hg0 hc) g hg0 (min_le_left _ _)
  have hE0 := Real.exp_pos (γ * (R - x))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < g / Real.exp (γ * (R - x)) by exact div_pos hg0 hE0)
    (show 1 - κ < 1 by linarith only [hκ])
  rw [lt_div_iff₀ hE0] at hk
  have h3 := hR k x c hc
  have h4 : g * c / c = g := by field_simp
  rw [h4] at h3
  have h5 : c * W x ≤ c * 3 := mul_le_mul_of_nonneg_left (hW3 x) hc.le
  have h6 : g * W x ≤ g * 3 := mul_le_mul_of_nonneg_left (hW3 x) hg0.le
  have h7 : L + g + W x + c * (1 + W x) + g * (1 + W x) + (1 - κ) ^ k * Real.exp (γ * (R - x))
      ≤ (L + ε + 4 * c) + 6 * g := by linarith only [h5, h6, hk, hWε]
  have h8 := mul_le_mul_of_nonneg_right h7 hc.le
  linarith only [h3, h8, hgc]

/-- The same for single points. -/
theorem frac_le_limit {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hLog : LogRegular lam del) {E : Set ℂ} (hE : MeasurableSet E) (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hlim : ∀ n : ℕ, Tendsto (wavg E ((1 / 2) ^ n)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u : ℝ in atTop, frac E u ≤ L + ε := by
  filter_upwards [height_tendsto.eventually (climb h h1 h2 hLog hE hinv hL0 hL1 hlim (show 0 < ε / 6 by exact div_pos hε Nat.ofNat_pos)),
    eventually_ge_atTop 1] with u hu hu1
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  set d := ε / 6 with hd
  have hd0 : 0 < d := by positivity
  set c := height (u + d) - height u with hc
  have hc0 : 0 < c := sub_pos.2 (height_strictMonoOn (mem_Ici.2 hu0) (mem_Ici.2 (by linarith only [hu1, hd0])) (lt_add_of_pos_right _ hd0))
  have hcd : c ≤ d := by
    have := height_sub_le hu0 (show u ≤ u + d by exact le_add_of_nonneg_right hd0.le)
    linarith only [this]
  have h3 := hu c hc0
  have h4 : (frac E u - d) * c ≤ ∫ s in height u..height u + c, gh E s := by
    have h5 : ∫ _ in height u..height u + c, (frac E u - d) ≤ ∫ s in height u..height u + c, gh E s := by
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hc0.le) (continuous_const.intervalIntegrable _ _)
        ((continuous_gh hE).intervalIntegrable _ _) fun s hs => ?_
      have h6 := height_nonneg hu0
      have h7 : u ≤ tower s := by
        have := tower_mono h6 hs.1
        rwa [tower_height hu0] at this
      have h8 : tower s ≤ u + d := by
        have h9 : s ≤ height (u + d) := by linarith only [hs.2]
        have := tower_mono (h6.trans hs.1) h9
        rwa [tower_height (by linarith only [hu1, hd0])] at this
      have h9 := frac_sub_le hE u (tower s)
      have h10 : |u - tower s| ≤ d := by rw [abs_le]; constructor <;> linarith
      simp only [gh]
      linarith only [h9, h10]
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h5
    linarith only [h5]
  have h5 := le_of_mul_le_mul_right (h4.trans h3) hc0
  linarith only [hd, hcd, h5]

/-- **The common limit.** -/
theorem exists_common_limit {lam : ℂ} {del : ℝ} (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hirr : Irrational del) (hLog : LogRegular lam del) {E : Set ℂ} (hE : MeasurableSet E)
    (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E) : ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u : ℝ in atTop, frac E u ≤ L + ε ∧ frac Eᶜ u ≤ 1 - L + ε := by
  obtain ⟨L, hL0, hL1, hlim⟩ := wavg_common h h1 h2 hirr hLog hE hinv
  refine ⟨L, fun ε hε => (frac_le_limit h h1 h2 hLog hE hinv hL0 hL1 hlim hε).and
    (frac_le_limit h h1 h2 hLog hE.compl (fun z => not_congr (hinv z)) (sub_nonneg.2 hL1) (sub_le_self _ hL0) (fun n => ?_) hε)⟩
  rw [funext (wavg_compl hE (by positivity))]
  exact (hlim n).const_sub 1

end ExpEscape
