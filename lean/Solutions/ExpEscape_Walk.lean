import Mathlib

/-! Bounded functions on a half-line that are nearly harmonic for the walk with steps `+1` and `-d`,
where `-1 < d < 1`. If the errors are summable and `d` is irrational, such a function has a limit.
No probability is used, only a maximum principle. -/

open Filter Topology Set

namespace ExpEscape

/-- **The maximum principle.** -/
theorem max_principle {g : ℝ → ℝ} {d J B S : ℝ} (hd1 : -1 < d) (hS : 0 ≤ S)
    (hbd : ∀ x, x ≤ B + 1 → g x ≤ S) (hlow : ∀ x, x < J → g x ≤ 0)
    (hhigh : ∀ x, B ≤ x → x ≤ B + 1 → g x ≤ 0)
    (hsub : ∀ x, J ≤ x → x < B → g x ≤ (g (x + 1) + g (x - d)) / 2) :
    ∀ x, x ≤ B + 1 → g x ≤ 0 := by
  -- one round improves the bound by a fixed factor
  have round : ∀ S : ℝ, 0 ≤ S → (∀ x, x ≤ B + 1 → g x ≤ S) → ∀ n : ℕ, ∀ x, B - n ≤ x → x ≤ B + 1 →
      g x ≤ (1 - (1 / 2) ^ n) * S := by
    intro S hS hbd n
    induction n with
    | zero => intro x h1 h2; simpa using hhigh x (by simpa using h1) h2
    | succ n ih =>
      intro x h1 h2
      have hq0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have hq1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hq : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
      have hnn : 0 ≤ (1 - ((1 : ℝ) / 2) ^ (n + 1)) * S := mul_nonneg (by rw [hq]; linarith only [hq1]) hS
      rcases lt_or_ge x J with h3 | h3
      · exact (hlow x h3).trans hnn
      rcases le_or_gt B x with h4 | h4
      · exact (hhigh x h4 h2).trans hnn
      have h5 := ih (x + 1) (by push_cast at h1; linarith only [h1]) (by linarith only [h4])
      have h6 := hbd (x - d) (by linarith only [hd1, h4])
      have h7 := hsub x h3 h4
      rw [hq]
      linarith only [h5, h6, h7]
  obtain ⟨n, hn⟩ := exists_nat_ge (B - J + 1)
  set q : ℝ := 1 - (1 / 2) ^ n with hq
  have hq0 : 0 ≤ q := by
    have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hq]; exact sub_nonneg.2 this
  have hq1 : q < 1 := by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    rw [hq]; linarith only [this]
  have hiter : ∀ k : ℕ, ∀ x, x ≤ B + 1 → g x ≤ q ^ k * S := by
    intro k
    induction k with
    | zero => simpa using hbd
    | succ k ih =>
      intro x hx
      have hn0 : 0 ≤ q ^ k * S := mul_nonneg (pow_nonneg hq0 _) hS
      rcases lt_or_ge x J with h3 | h3
      · exact (hlow x h3).trans (mul_nonneg (pow_nonneg hq0 _) hS)
      · have := round (q ^ k * S) hn0 ih n x (by linarith only [hn, h3]) hx
        rw [pow_succ]
        linarith only [this, show q ^ k * q * S = q * (q ^ k * S) by ring]
  intro x hx
  have hlim : Tendsto (fun k : ℕ => q ^ k * S) atTop (𝓝 (0 * S)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const S
  rw [zero_mul] at hlim
  exact ge_of_tendsto' hlim fun k => hiter k x hx

/-- There is an exponential that decreases on average along the walk, also if the steps are slightly
perturbed. -/
theorem exists_rate {d : ℝ} (hd1 : -1 < d) (hd2 : d < 1) : ∃ c k t : ℝ, 0 < c ∧ 0 < k ∧ k < 1 ∧ 0 < t ∧
    t < 1 ∧ (Real.exp (-(c * (1 - t))) + Real.exp (c * (d + t))) / 2 ≤ 1 - k := by
  set t := (1 - d) / 4 with ht
  have ht0 : 0 < t := by rw [ht]; linarith only [hd2]
  have ht1 : t < 1 := by rw [ht]; linarith only [hd1]
  -- `e^x ≤ 1 + x + x^2` for `|x| ≤ 1`
  have hexp : ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 := by
    intro x hx
    have := Real.abs_exp_sub_one_sub_id_le hx
    linarith only [(abs_le.1 this).2, this]
  set c := (1 - d) / 40 with hc
  have hc0 : 0 < c := by rw [hc]; linarith only [hd2]
  have hc1 : c < 1 / 20 := by rw [hc]; linarith only [hd1]
  refine ⟨c, c * (1 - d) / 8, t, hc0, by positivity,
    by linarith only [mul_le_mul_of_nonneg_left (by linarith only [hd1] : 1 - d ≤ 2) hc0.le, hc1], ht0, ht1, ?_⟩
  have h1 := hexp (-(c * (1 - t))) (by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hc0.le (by linarith only [ht, hc, hc0, hc1]))]
    linarith only [hc1, mul_nonneg hc0.le ht0.le])
  have h2 := hexp (c * (d + t)) (by
    rw [abs_mul, abs_of_pos hc0]
    have : |d + t| ≤ 2 := abs_le.2 ⟨by linarith only [ht, hc, hc0, hc1], by linarith only [hd2, ht, hc0, hc1]⟩
    linarith only [mul_le_mul_of_nonneg_left this hc0.le, hc1])
  have hd3 : d ^ 2 ≤ 1 := by nlinarith only [hd1, hd2]
  have h3 : (1 - t) ^ 2 + (d + t) ^ 2 ≤ 5 := by rw [ht]; linarith only [hd3, hd2]
  have h4 : c ^ 2 * ((1 - t) ^ 2 + (d + t) ^ 2) ≤ c * ((1 - d) / 8) := by
    calc _ ≤ c ^ 2 * 5 := by gcongr
      _ = c * ((1 - d) / 8) := by rw [hc]; ring
  have h5 : c * (1 - t - (d + t)) = c * ((1 - d) / 2) := by rw [ht]; ring
  linarith only [h1, h2, h4, h5, mul_nonneg hc0.le (sub_nonneg.2 hd2.le)]

/-- The basic superharmonic function. -/
noncomputable def wpot (c j x : ℝ) : ℝ := min 1 (Real.exp (-(c * (x - j))))

theorem wpot_nonneg (c j x : ℝ) : 0 ≤ wpot c j x := le_min zero_le_one (Real.exp_pos _).le

theorem wpot_le_one (c j x : ℝ) : wpot c j x ≤ 1 := min_le_left _ _

theorem wpot_antitone {c : ℝ} (hc : 0 ≤ c) (j : ℝ) : Antitone (wpot c j) := by
  intro x y hxy
  refine min_le_min le_rfl (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left hxy hc
  linarith only [this]

theorem wpot_eq_one {c j x : ℝ} (hc : 0 ≤ c) (h : x ≤ j) : wpot c j x = 1 := by
  refine min_eq_left (Real.one_le_exp_iff.2 ?_)
  have := mul_nonneg hc (sub_nonneg.2 h)
  linarith only [this]

/-- The mean of `wpot` after one step. -/
theorem wpot_step {c k t d : ℝ} (hc : 0 ≤ c)
    (hrate : (Real.exp (-(c * (1 - t))) + Real.exp (c * (d + t))) / 2 ≤ 1 - k)
    (hk : 0 ≤ k) (j x : ℝ) :
    wpot c j (x + 1 - t) + wpot c j (x - d - t) ≤ 2 * wpot c j x ∧
    (j ≤ x → wpot c j (x + 1 - t) + wpot c j (x - d - t) + 2 * (k * wpot c j x) ≤ 2 * wpot c j x) := by
  have h1 : wpot c j (x + 1 - t) + wpot c j (x - d - t) ≤ 2 * ((1 - k) * Real.exp (-(c * (x - j)))) := by
    have e1 : Real.exp (-(c * (x + 1 - t - j))) = Real.exp (-(c * (1 - t))) * Real.exp (-(c * (x - j))) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(c * (x - d - t - j))) = Real.exp (c * (d + t)) * Real.exp (-(c * (x - j))) := by
      rw [← Real.exp_add]; ring_nf
    have h2 := min_le_right 1 (Real.exp (-(c * (x + 1 - t - j))))
    have h3 := min_le_right 1 (Real.exp (-(c * (x - d - t - j))))
    rw [e1] at h2
    rw [e2] at h3
    have h4 := mul_le_mul_of_nonneg_right hrate (Real.exp_pos (-(c * (x - j)))).le
    unfold wpot
    rw [e1, e2]
    linarith only [h2, h3, h4]
  have h5 := wpot_le_one c j (x + 1 - t)
  have h6 := wpot_le_one c j (x - d - t)
  have h7 := Real.exp_pos (-(c * (x - j)))
  constructor
  · have : (wpot c j (x + 1 - t) + wpot c j (x - d - t)) / 2 ≤ wpot c j x :=
      le_min (by linarith only [h5, h6]) (by nlinarith only [h1, hk, h7])
    linarith only [this]
  · intro hjx
    have h8 : Real.exp (-(c * (x - j))) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have := mul_nonneg hc (sub_nonneg.2 hjx)
      exact neg_nonpos.2 this
    rw [show wpot c j x = Real.exp (-(c * (x - j))) from min_eq_right h8]
    linarith only [h1]

/-- **A superharmonic function that absorbs summable errors.** -/
theorem exists_potential {c k t d : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hrate : (Real.exp (-(c * (1 - t))) + Real.exp (c * (d + t))) / 2 ≤ 1 - k)
    {e : ℕ → ℝ} (he0 : ∀ n, 0 ≤ e n) (hes : Summable e) (J : ℕ) :
    ∃ W : ℝ → ℝ, Antitone W ∧ (∀ x, 0 ≤ W x) ∧ (∀ x : ℝ, x ≤ J → 2 ≤ W x) ∧
      (∀ x, (J : ℝ) ≤ x → (W (x + 1 - t) + W (x - d - t)) / 2 + e ⌊x⌋₊ ≤ W x) ∧
      ∀ x, W x ≤ 2 * wpot c J x + Real.exp c / k * ∑' i : ℕ, e (i + J) := by
  set K := Real.exp c / k with hK
  have hK0 : 0 < K := by positivity
  have hes' : Summable fun i : ℕ => e (i + J) := (summable_nat_add_iff J).2 hes
  have hsum : ∀ x, Summable fun i : ℕ => e (i + J) * wpot c (i + J : ℕ) x := fun x =>
    hes'.of_nonneg_of_le (fun i => mul_nonneg (he0 _) (wpot_nonneg _ _ _)) fun i =>
      mul_le_of_le_one_right (he0 _) (wpot_le_one _ _ _)
  have hnn : ∀ x, 0 ≤ ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) x := fun x =>
    tsum_nonneg fun i => mul_nonneg (he0 _) (wpot_nonneg _ _ _)
  refine ⟨fun x => 2 * wpot c J x + K * ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := wpot_antitone hc.le J hxy
    have h2 : ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) y ≤ ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) x :=
      (hsum y).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (wpot_antitone hc.le _ hxy) (he0 _)) (hsum x)
    have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
    change 2 * wpot c J y + _ ≤ 2 * wpot c J x + _
    linarith only [h1, h3]
  · intro x
    have h1 := wpot_nonneg c J x
    have h2 := mul_nonneg hK0.le (hnn x)
    change 0 ≤ 2 * wpot c J x + _
    linarith only [h1, h2]
  · intro x hx
    have h2 := mul_nonneg hK0.le (hnn x)
    change 2 ≤ 2 * wpot c J x + _
    rw [wpot_eq_one hc.le hx]
    linarith only [h2]
  · intro x hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg J).trans hx
    have hJf : J ≤ ⌊x⌋₊ := Nat.le_floor hx
    set i₀ := ⌊x⌋₊ - J with hi₀
    have hi : i₀ + J = ⌊x⌋₊ := by omega
    set F : ℕ → ℝ := fun i => 2 * (e (i + J) * wpot c (i + J : ℕ) x)
      - (e (i + J) * wpot c (i + J : ℕ) (x + 1 - t) + e (i + J) * wpot c (i + J : ℕ) (x - d - t)) with hF
    have hFs : HasSum F (2 * (∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) x)
        - ((∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) (x + 1 - t))
          + ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) (x - d - t))) :=
      ((hsum x).hasSum.mul_left 2).sub ((hsum _).hasSum.add (hsum _).hasSum)
    have hF0 : ∀ i, 0 ≤ F i := by
      intro i
      have h1 := mul_le_mul_of_nonneg_left (wpot_step hc.le hrate hk.le (i + J : ℕ) x).1 (he0 (i + J))
      simp only [hF]
      linarith only [h1]
    have h1 := le_hasSum hFs i₀ fun i _ => hF0 i
    have h2 : 2 * (k * (e ⌊x⌋₊ * Real.exp (-c))) ≤ F i₀ := by
      simp only [hF]
      rw [hi]
      have h3 := Nat.floor_le hx0
      have h4 := Nat.lt_floor_add_one x
      have h5 := (wpot_step hc.le hrate hk.le (⌊x⌋₊ : ℝ) x).2 h3
      have h6 : Real.exp (-c) ≤ wpot c ⌊x⌋₊ x := by
        refine le_min ?_ (Real.exp_le_exp.2 ?_)
        · rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (neg_nonpos.2 hc.le)
        · linarith only [mul_le_mul_of_nonneg_left (by linarith only [h4] : x - (⌊x⌋₊ : ℝ) ≤ 1) hc.le]
      have h7 := mul_le_mul_of_nonneg_left h5 (he0 ⌊x⌋₊)
      have h8 : k * (e ⌊x⌋₊ * Real.exp (-c)) ≤ k * (e ⌊x⌋₊ * wpot c ⌊x⌋₊ x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (he0 _)) hk.le
      linarith only [h7, h8]
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hK0.le
    have h4 : K * (2 * (k * (e ⌊x⌋₊ * Real.exp (-c)))) = 2 * e ⌊x⌋₊ := by
      rw [hK, Real.exp_neg]; field_simp
    rw [h4] at h3
    have h5 := (wpot_step hc.le hrate hk.le (J : ℝ) x).1
    simp only
    linarith only [h3, h5]
  · intro x
    have h2 : ∑' i : ℕ, e (i + J) * wpot c (i + J : ℕ) x ≤ ∑' i : ℕ, e (i + J) :=
      (hsum x).tsum_le_tsum (fun i => mul_le_of_le_one_right (he0 _) (wpot_le_one _ _ _)) hes'
    have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
    simp only
    linarith only [h3]

/-- A subharmonic function that is at most `v` on a window is at most `v`, up to the potential, below
the window. -/
theorem le_add_potential {m W : ℝ → ℝ} {d t v B : ℝ} {J : ℕ} {e : ℕ → ℝ} (hd1 : -1 < d) (ht : 0 ≤ t)
    (h1 : ∀ x, m x ≤ 1) (hv : 0 ≤ v)
    (hle : ∀ x, (J : ℝ) ≤ x → m x ≤ (m (x + 1) + m (x - d)) / 2 + e ⌊x⌋₊)
    (hWa : Antitone W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : ∀ x : ℝ, x ≤ J → 2 ≤ W x)
    (hW : ∀ x, (J : ℝ) ≤ x → (W (x + 1 - t) + W (x - d - t)) / 2 + e ⌊x⌋₊ ≤ W x)
    (hB : ∀ x, B ≤ x → x ≤ B + 1 → m x ≤ v) : ∀ x, x ≤ B + 1 → m x ≤ v + W x := by
  have h := max_principle (g := fun x => m x - v - W x) (d := d) (J := J) (B := B) (S := 1) hd1
    zero_le_one (fun x _ => by linarith only [h1 x, hW0 x, hv]) (fun x hx => by linarith only [h1 x, hW2 x hx.le, hv, hx])
    (fun x hx hx2 => by linarith only [hB x hx hx2, hW0 x, hx, hx2])
    (fun x hx _ => by
      have h2 := hle x hx
      have h3 := hW x hx
      have h4 := hWa (by exact sub_le_self _ ht : x + 1 - t ≤ x + 1)
      have h5 := hWa (by exact sub_le_self _ ht : x - d - t ≤ x - d)
      linarith only [h2, h3, h4, h5])
  intro x hx
  linarith only [h x hx, hx]

theorem tendsto_wpot {c : ℝ} (hc : 0 < c) (j : ℝ) : Tendsto (wpot c j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-(c * (x - j)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ (-j) tendsto_id).const_mul_atTop hc)
  exact squeeze_zero (wpot_nonneg c j) (fun x => min_le_right _ _) h1

/-- A window of length `1` with a finite net of points `i - j * d`, where `i` and `j` are natural
numbers. -/
theorem exists_net {d : ℝ} (hirr : Irrational d) {r : ℝ} (hr : 0 < r) :
    ∃ (σ : ℝ) (F : Finset (ℕ × ℕ)), ∀ y ∈ Icc (0 : ℝ) 1, ∃ p ∈ F, |σ + y - (p.1 - p.2 * d)| ≤ r := by
  have hdense : Dense (AddSubgroup.closure {d, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by rwa [div_one])
  have hpt : ∀ x : ℝ, ∃ a b : ℤ, |x - (a - b * d)| < r / 2 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Metric.dense_iff.1 hdense x (r / 2) (by positivity)
    obtain ⟨b, a, hab⟩ := AddSubgroup.mem_closure_pair.1 (SetLike.mem_coe.1 hxy)
    refine ⟨a, -b, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
    have h1 : ((a : ℝ) - ((-b : ℤ) : ℝ) * d) = y := by
      rw [← hab]; simp only [zsmul_eq_mul]; push_cast; ring
    rwa [h1]
  choose a b hab using hpt
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set A := ∑ q ∈ Finset.range (N + 1), (a (q / N)).natAbs with hA
  set B := ∑ q ∈ Finset.range (N + 1), (b (q / N)).natAbs with hB
  refine ⟨A - B * d, (Finset.range (N + 1)).image fun q : ℕ => ((A + a (q / N)).toNat, (B + b (q / N)).toNat),
    fun y hy => ?_⟩
  -- the nearest grid point below `y`
  have hq0 : 0 ≤ y * N := mul_nonneg hy.1 hN0.le
  set q := ⌊y * N⌋₊ with hq
  have hq1 := Nat.floor_le hq0
  have hq2 := Nat.lt_floor_add_one (y * N)
  have hqN : q ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    linarith only [mul_le_mul_of_nonneg_right hy.2 hN0.le]
  refine ⟨_, Finset.mem_image_of_mem _ hqN, ?_⟩
  have h1 : (a (q / N)).natAbs ≤ A := Finset.single_le_sum
    (f := fun q : ℕ => (a (q / N)).natAbs) (fun _ _ => Nat.zero_le _) hqN
  have h2 : (b (q / N)).natAbs ≤ B := Finset.single_le_sum
    (f := fun q : ℕ => (b (q / N)).natAbs) (fun _ _ => Nat.zero_le _) hqN
  have h3 : (((A + a (q / N)).toNat : ℕ) : ℝ) = A + a (q / N) := by
    have : (((A + a (q / N)).toNat : ℕ) : ℤ) = A + a (q / N) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h4 : (((B + b (q / N)).toNat : ℕ) : ℝ) = B + b (q / N) := by
    have : (((B + b (q / N)).toNat : ℕ) : ℤ) = B + b (q / N) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  simp only [h3, h4]
  have h5 := hab (q / N)
  have h6 : |y - q / N| ≤ r / 2 := by
    have h7 : y - q / N = (y * N - q) / N := by field_simp
    rw [h7, abs_of_nonneg (div_nonneg (sub_nonneg.2 hq1) hN0.le), div_le_iff₀ hN0]
    have h8 : 2 < N * r := by rwa [div_lt_iff₀ hr] at hN
    linarith only [h8, hq2]
  calc |A - B * d + y - (A + a (q / N) - (B + b (q / N)) * d)|
      = |(y - q / N) + (q / N - (a (q / N) - b (q / N) * d))| := by congr 1; ring
    _ ≤ |y - q / N| + |q / N - (a (q / N) - b (q / N) * d)| := abs_add_le _ _
    _ ≤ r := by linarith only [h5, h6]

/-- **The limit.** A bounded Lipschitz function on a half-line that is harmonic up to summable errors
for the walk with steps `+1` and `-d` has a limit, if `d` is irrational. -/
theorem exists_limit {d : ℝ} (hd1 : -1 < d) (hd2 : d < 1) (hirr : Irrational d) {m : ℝ → ℝ}
    (h0 : ∀ x, 0 ≤ m x) (h1 : ∀ x, m x ≤ 1) {A X : ℝ} (hA : 0 < A)
    (hlip : ∀ x y, X ≤ x → X ≤ y → m x ≤ m y + A * |x - y|) {e : ℕ → ℝ} (he0 : ∀ n, 0 ≤ e n)
    (hes : Summable e) (hle : ∀ x, X ≤ x → m x ≤ (m (x + 1) + m (x - d)) / 2 + e ⌊x⌋₊)
    (hge : ∀ x, X ≤ x → (m (x + 1) + m (x - d)) / 2 ≤ m x + e ⌊x⌋₊) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ Tendsto m atTop (𝓝 L) := by
  obtain ⟨c, k, t, hc, hk, -, ht0, -, hrate⟩ := exists_rate hd1 hd2
  set ℓ := liminf m atTop with hℓ
  have hbdd : IsBoundedUnder (· ≥ ·) atTop m := isBoundedUnder_of ⟨0, h0⟩
  have hbdd' : IsBoundedUnder (· ≤ ·) atTop m := isBoundedUnder_of ⟨1, h1⟩
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ℓ - ε < m x := fun ε hε =>
    eventually_lt_of_lt_liminf (by linarith only [hε]) hbdd
  have hfr : ∀ ε : ℝ, 0 < ε → ∃ᶠ x in atTop, m x < ℓ + ε := fun ε hε =>
    frequently_lt_of_liminf_lt hbdd'.isCoboundedUnder_ge (lt_add_of_pos_right _ hε)
  have hℓ0 : 0 ≤ ℓ := le_liminf_of_le hbdd'.isCoboundedUnder_ge (Eventually.of_forall h0)
  have hefl : Tendsto (fun x : ℝ => e ⌊x⌋₊) atTop (𝓝 0) :=
    hes.tendsto_atTop_zero.comp tendsto_nat_floor_atTop
  -- a sequence that realises the lower limit
  have hxs : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) ≤ x ∧ m x < ℓ + 1 / (n + 1) := fun n => by
    obtain ⟨x, hx1, hx2⟩ := (frequently_atTop.1 (hfr (1 / (n + 1)) (by positivity))) n
    exact ⟨x, hx1, hx2⟩
  choose xs hxs1 hxs2 using hxs
  have hxsT : Tendsto xs atTop atTop := tendsto_atTop_mono hxs1 tendsto_natCast_atTop_atTop
  have hshift : ∀ s, Tendsto (fun n => xs n + s) atTop atTop := fun s =>
    tendsto_atTop_add_const_right _ s hxsT
  have good : ∀ i j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, m (xs n + (i - j * d)) < ℓ + ε := by
    have hstep : ∀ s : ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, m (xs n + s) < ℓ + ε) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, m (xs n + (s + 1)) < ℓ + ε) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, m (xs n + (s - d)) < ℓ + ε := by
      intro s hs
      constructor
      · intro ε hε
        filter_upwards [hs (ε / 8) (div_pos hε Nat.ofNat_pos), (hshift (s - d)).eventually (hev (ε / 8) (div_pos hε Nat.ofNat_pos)),
          (hshift s).eventually_ge_atTop X,
          (hshift s).eventually (hefl.eventually (gt_mem_nhds (by exact div_pos hε Nat.ofNat_pos : 0 < ε / 8)))] with n h2 h3 h4 h5
        have h6 := hge _ h4
        rw [add_assoc, add_sub_assoc] at h6
        linarith only [hε, h2, h3, h5, h6]
      · intro ε hε
        filter_upwards [hs (ε / 8) (div_pos hε Nat.ofNat_pos), (hshift (s + 1)).eventually (hev (ε / 8) (div_pos hε Nat.ofNat_pos)),
          (hshift s).eventually_ge_atTop X,
          (hshift s).eventually (hefl.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))] with n h2 h3 h4 h5
        have h6 := hge _ h4
        rw [add_assoc, add_sub_assoc] at h6
        linarith only [hε, h2, h3, h5, h6]
    intro i
    induction i with
    | zero =>
      intro j
      induction j with
      | zero =>
        intro ε hε
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
        have := hxs2 n
        simp only [CharP.cast_eq_zero, zero_mul, sub_zero, add_zero]
        linarith only [hn, this]
      | succ j ih =>
        have := (hstep _ ih).2
        intro ε hε
        filter_upwards [this ε hε] with n hn
        convert hn using 3
        push_cast; ring
    | succ i ih =>
      intro j ε hε
      filter_upwards [(hstep _ (ih j)).1 ε hε] with n hn
      convert hn using 3
      push_cast; ring
  -- whole windows on which `m` is almost as small as the lower limit
  have hwin : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ, ∃ B, Y ≤ B ∧ ∀ x, B ≤ x → x ≤ B + 1 → m x ≤ ℓ + ε := by
    intro ε hε Y
    obtain ⟨σ, F, hF⟩ := exists_net hirr (r := ε / (2 * A)) (by positivity)
    have h2 : ∀ᶠ n in atTop, ∀ p ∈ F, m (xs n + ((p.1 : ℝ) - p.2 * d)) < ℓ + ε / 2 ∧
        X ≤ xs n + ((p.1 : ℝ) - p.2 * d) := by
      rw [Filter.eventually_all_finset]
      intro p _
      exact (good p.1 p.2 _ (div_pos hε Nat.ofNat_pos)).and ((hshift _).eventually_ge_atTop X)
    obtain ⟨n, h3, h4⟩ := (h2.and ((hshift σ).eventually_ge_atTop (max X Y))).exists
    refine ⟨xs n + σ, (le_max_right _ _).trans h4, fun x hx1 hx2 => ?_⟩
    obtain ⟨p, hp, hp2⟩ := hF (x - xs n - σ) ⟨by linarith only [hx1], by linarith only [hx2]⟩
    have h5 := hlip x (xs n + ((p.1 : ℝ) - p.2 * d)) (((le_max_left _ _).trans h4).trans hx1) (h3 p hp).2
    have h6 : |x - (xs n + ((p.1 : ℝ) - p.2 * d))| ≤ ε / (2 * A) := by
      convert hp2 using 2; ring
    have h7 : A * |x - (xs n + ((p.1 : ℝ) - p.2 * d))| ≤ ε / 2 := by
      calc _ ≤ A * (ε / (2 * A)) := by gcongr
        _ = ε / 2 := by field_simp
    linarith only [(h3 p hp).1, h5, h7]
  -- the upper limit is not larger
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, m x < ℓ + ε := by
    intro ε hε
    set K := Real.exp c / k with hK
    have htail : Tendsto (fun J : ℕ => K * ∑' i : ℕ, e (i + J)) atTop (𝓝 (K * 0)) :=
      (tendsto_sum_nat_add e).const_mul K
    rw [mul_zero] at htail
    obtain ⟨J, hJ1, hJ2⟩ := ((htail.eventually (gt_mem_nhds (by exact div_pos hε Nat.ofNat_pos : 0 < ε / 4))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop X)).exists
    obtain ⟨W, hWa, hW0, hW2, hW, hWle⟩ := exists_potential hc hk hrate he0 hes J
    have h2 := (tendsto_wpot hc (J : ℝ)).eventually (gt_mem_nhds (by exact div_pos hε Nat.ofNat_pos : 0 < ε / 8))
    filter_upwards [h2] with x hx
    obtain ⟨B, hB1, hB2⟩ := hwin (ε / 4) (div_pos hε Nat.ofNat_pos) x
    have h3 := le_add_potential hd1 ht0.le h1 (by linarith only [hℓ0, hε]) (fun x hx => hle x (hJ2.trans hx)) hWa hW0 hW2 hW
      hB2 x (by linarith only [hB1])
    have h4 := hWle x
    linarith only [hε, hJ1, hx, h3, h4]
  refine ⟨ℓ, hℓ0, ?_, ?_⟩
  · exact liminf_le_of_le hbdd fun b hb => by
      obtain ⟨x, hx⟩ := hb.exists
      exact hx.trans (h1 x)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev ε hε, hup ε hε] with x h2 h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end ExpEscape
