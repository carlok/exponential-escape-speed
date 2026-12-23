import Definitions.Def_ExpEscape

open Set Filter Topology

namespace ExpEscape

theorem exists_iter_log_le_one (x : ℝ) : ∃ n : ℕ, Real.log^[n] x ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, Real.log^[n] x ≤ x - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := Real.log_le_sub_one_of_pos (lt_trans one_pos (hcon n))
      push_cast
      linarith only [ih, h1]
  have h1 := key ⌈x⌉₊
  have h2 := hcon ⌈x⌉₊
  have h3 := Nat.le_ceil x
  linarith only [h1, h2, h3]

theorem height_of_le_one {x : ℝ} (hx : x ≤ 1) : height x = x := by
  have h0 : sInf {n : ℕ | Real.log^[n] x ≤ 1} = 0 := by
    apply Nat.sInf_eq_zero.2
    left
    simpa using hx
  simp [height, h0]

theorem height_log {x : ℝ} (hx : 1 < x) : height x = height (Real.log x) + 1 := by
  have h0 : 1 ≤ sInf {n : ℕ | Real.log^[n] x ≤ 1} := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    rcases Nat.sInf_eq_zero.1 h with h | h
    · simp only [mem_ofPred_eq, Function.iterate_zero, id_eq] at h
      linarith only [hx, h]
    · obtain ⟨n, hn⟩ := exists_iter_log_le_one x
      have : n ∈ ({n : ℕ | Real.log^[n] x ≤ 1} : Set ℕ) := hn
      rw [h] at this
      exact this
  have h1 := Nat.sInf_add (p := fun n => Real.log^[n] x ≤ 1) h0
  have h2 : {m : ℕ | Real.log^[m + 1] x ≤ 1} = {n : ℕ | Real.log^[n] (Real.log x) ≤ 1} := by
    ext m
    simp [Function.iterate_succ_apply]
  rw [h2] at h1
  unfold height
  rw [← h1, Function.iterate_succ_apply]
  push_cast
  ring

theorem height_exp {x : ℝ} (hx : 0 ≤ x) : height (Real.exp x) = height x + 1 := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.exp_zero, height_of_le_one le_rfl, height_of_le_one zero_le_one]
    norm_num
  · rw [height_log (Real.one_lt_exp_iff.2 h), Real.log_exp]

theorem unit_induction {P : ℝ → Prop} (h0 : ∀ h, 0 ≤ h → h < 1 → P h)
    (h1 : ∀ h, 0 ≤ h → P h → P (h + 1)) : ∀ h, 0 ≤ h → P h := by
  have key : ∀ n : ℕ, ∀ h : ℝ, 0 ≤ h → h < n + 1 → P h := by
    intro n
    induction n with
    | zero => intro h hh hn; exact h0 h hh (by simpa using hn)
    | succ n ih =>
      intro h hh hn
      by_cases hc : h < 1
      · exact h0 h hh hc
      · push Not at hc
        have := h1 (h - 1) (sub_nonneg.2 hc) (ih (h - 1) (sub_nonneg.2 hc) (by push_cast at hn; linarith only [hn]))
        simpa using this
  intro h hh
  exact key ⌊h⌋₊ h hh (Nat.lt_floor_add_one h)

theorem tower_of_lt_one {h : ℝ} (_h0 : 0 ≤ h) (h1 : h < 1) : tower h = h := by
  have : ⌊h⌋₊ = 0 := Nat.floor_eq_zero.2 h1
  simp [tower, this]

theorem tower_add_one {h : ℝ} (h0 : 0 ≤ h) : tower (h + 1) = Real.exp (tower h) := by
  unfold tower
  rw [Nat.floor_add_one h0, Function.iterate_succ_apply']
  congr 2
  push_cast
  ring

theorem le_tower : ∀ h : ℝ, 0 ≤ h → h ≤ tower h := by
  apply unit_induction
  · intro h h0 h1; rw [tower_of_lt_one h0 h1]
  · intro h h0 ih
    rw [tower_add_one h0]
    linarith only [Real.add_one_le_exp (tower h), ih]

theorem tower_nonneg {h : ℝ} (h0 : 0 ≤ h) : 0 ≤ tower h := h0.trans (le_tower h h0)

/-- `T` expands: `a - b ≤ T(a) - T(b)` for `0 ≤ b ≤ a`. -/
theorem sub_le_tower_sub : ∀ b : ℝ, 0 ≤ b → ∀ a, b ≤ a → a - b ≤ tower a - tower b := by
  apply unit_induction
  · intro b h0 h1 a hab
    rw [tower_of_lt_one h0 h1]
    linarith only [le_tower a (h0.trans hab), h0, hab]
  · intro b h0 ih a hab
    have h1 := ih (a - 1) (by linarith only [hab])
    have h2 : tower a = Real.exp (tower (a - 1)) := by
      have := tower_add_one (h := a - 1) (by linarith only [h0, hab])
      simpa using this
    rw [tower_add_one h0, h2]
    set A := tower (a - 1)
    set B := tower b
    have hB : 0 ≤ B := tower_nonneg h0
    have h3 : Real.exp A = Real.exp B * Real.exp (A - B) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 := Real.add_one_le_exp (A - B)
    have h5 : 1 ≤ Real.exp B := Real.one_le_exp hB
    have h6 : 0 ≤ A - B := by linarith only [hab, h1]
    nlinarith only [Real.exp_pos (A - B), h1, h3, h4, hab, h5]

theorem tower_strictMonoOn : StrictMonoOn tower (Ici 0) := by
  intro b hb a _ hab
  have := sub_le_tower_sub b hb a hab.le
  linarith only [hab, this]

theorem height_tower : ∀ h : ℝ, 0 ≤ h → height (tower h) = h := by
  apply unit_induction
  · intro h h0 h1; rw [tower_of_lt_one h0 h1, height_of_le_one h1.le]
  · intro h h0 ih
    rw [tower_add_one h0, height_exp (tower_nonneg h0), ih]

theorem exists_tower_eq (x : ℝ) (hx : 0 ≤ x) : ∃ h, 0 ≤ h ∧ tower h = x := by
  have key : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → Real.log^[n] x ≤ 1 → ∃ h, 0 ≤ h ∧ tower h = x := by
    intro n
    induction n with
    | zero =>
      intro x hx hn
      simp only [Function.iterate_zero, id_eq] at hn
      rcases hn.lt_or_eq with h | h
      · exact ⟨x, hx, tower_of_lt_one hx h⟩
      · refine ⟨1, zero_le_one, ?_⟩
        have := tower_add_one (h := 0) le_rfl
        rw [zero_add, tower_of_lt_one le_rfl one_pos, Real.exp_zero] at this
        rw [this, h]
    | succ n ih =>
      intro x hx hn
      by_cases hc : x < 1
      · exact ⟨x, hx, tower_of_lt_one hx hc⟩
      · push Not at hc
        obtain ⟨h, h0, hh⟩ := ih (Real.log x) (Real.log_nonneg hc)
          (by rwa [Function.iterate_succ_apply] at hn)
        exact ⟨h + 1, by linarith only [h0], by rw [tower_add_one h0, hh, Real.exp_log (zero_lt_one.trans_le hc)]⟩
  obtain ⟨n, hn⟩ := exists_iter_log_le_one x
  exact key n x hx hn

theorem tower_height {x : ℝ} (hx : 0 ≤ x) : tower (height x) = x := by
  obtain ⟨h, h0, rfl⟩ := exists_tower_eq x hx
  rw [height_tower h h0]

theorem height_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ height x := by
  obtain ⟨h, h0, rfl⟩ := exists_tower_eq x hx
  rwa [height_tower h h0]

theorem height_strictMonoOn : StrictMonoOn height (Ici 0) := by
  intro x hx y hy hxy
  by_contra hcon
  push Not at hcon
  have := tower_strictMonoOn.monotoneOn (height_nonneg hy) (height_nonneg hx) hcon
  rw [tower_height hx, tower_height hy] at this
  linarith only [hxy, this]

theorem height_tendsto : Tendsto height atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨tower (max b 0), fun x hx => ?_⟩
  have h0 : (0 : ℝ) ≤ max b 0 := le_max_right _ _
  have h1 := height_strictMonoOn.monotoneOn (tower_nonneg h0) ((tower_nonneg h0).trans hx) hx
  rw [height_tower _ h0] at h1
  exact (le_max_left _ _).trans h1

theorem tower_tendsto : Tendsto tower atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono le_tower) tendsto_id

/-- `T(h - g) ≤ T(h) / 2` for large `h`. -/
theorem tower_sub_le_half {g : ℝ} (hg : 0 < g) :
    ∀ᶠ h in atTop, tower (h - g) ≤ tower h / 2 := by
  wlog hg1 : g ≤ 1 generalizing g
  · filter_upwards [this one_pos le_rfl, eventually_ge_atTop g] with h hh hgh
    exact (tower_strictMonoOn.monotoneOn (mem_Ici.2 (by linarith only [hgh]))
      (mem_Ici.2 (by linarith only [hg1, hgh])) (by linarith only [hg1])).trans hh
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ g * 2 ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / g) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hg] at hN
    linarith only [hN]
  have key : ∀ n : ℕ, ∀ h : ℝ, 2 ≤ h → g * 2 ^ n ≤ tower (h + n) - tower (h + n - g) := by
    intro n
    induction n with
    | zero =>
      intro h hh
      have := sub_le_tower_sub (h - g) (by linarith only [hg1, hh]) h (sub_le_self _ hg.le)
      simpa using this
    | succ n ih =>
      intro h hh
      have h1 := ih h hh
      have e1 : tower (h + (n + 1 : ℕ)) = Real.exp (tower (h + n)) := by
        rw [← tower_add_one (by positivity)]; congr 1; push_cast; ring
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e2 : tower (h + (n + 1 : ℕ) - g) = Real.exp (tower (h + n - g)) := by
        rw [← tower_add_one (by linarith only [hg1, hh])]; congr 1; push_cast; ring
      rw [e1, e2]
      set A := tower (h + n)
      set B := tower (h + n - g)
      have hB : 1 ≤ B := le_trans (by linarith only [hg1, hh]) (le_tower (h + n - g) (by linarith only [hg1, hh]))
      have h3 : Real.exp A = Real.exp B * Real.exp (A - B) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 := Real.add_one_le_exp (A - B)
      have h5 : 2 ≤ Real.exp B := by linarith only [Real.add_one_le_exp B, hB]
      have h6 : 0 ≤ A - B := le_trans (by positivity) h1
      rw [pow_succ]
      nlinarith only [Real.exp_pos (A - B), h1, h3, h4, h5, h6]
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 3)] with h hh
  have h1 := key N (h - 1 - N) (by linarith only [hh])
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have a1 : h - 1 - N + N = h - 1 := by ring
  rw [a1] at h1
  have e1 : tower h = Real.exp (tower (h - 1)) := by
    rw [← tower_add_one (by linarith only [hh])]; congr 1; ring
  have e2 : tower (h - g) = Real.exp (tower (h - 1 - g)) := by
    rw [← tower_add_one (by linarith only [hg1, hh])]; congr 1; ring
  rw [e1, e2]
  have h2 : tower (h - 1 - g) ≤ tower (h - 1) - 1 := by linarith only [hN, h1]
  have h3 : Real.exp (tower (h - 1)) = Real.exp (tower (h - 1) - 1) * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h5 := Real.exp_le_exp.2 h2
  have h6 := Real.exp_pos (tower (h - 1) - 1)
  rw [h3]
  linarith only [h5, mul_le_mul_of_nonneg_left h4 h6.le]

/-- Lemma 2.2: lowering the height by any fixed amount beats every power. -/
theorem tower_sub_le {g : ℝ} (hg : 0 < g) :
    ∀ᶠ h in atTop, tower (h - g) ≤ Real.exp (Real.sqrt (Real.log (tower h))) := by
  have h1 := (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id).eventually
    (tower_sub_le_half hg)
  filter_upwards [h1, eventually_ge_atTop (g + 3)] with h hh h3
  simp only [id_eq] at hh
  have e0 : tower h = Real.exp (tower (h - 1)) := by
    rw [← tower_add_one (by linarith only [hg, h3])]; congr 1; ring
  have e1 : tower (h - 1) = Real.exp (tower (h + -2)) := by
    rw [← tower_add_one (by linarith only [hg, h3])]; congr 1; ring
  have e2 : tower (h - g) = Real.exp (Real.exp (tower (h + -2 - g))) := by
    rw [← tower_add_one (by linarith only [h3]), ← tower_add_one (by linarith only [h3])]; congr 1; ring
  rw [e2, e0, Real.log_exp, e1]
  apply Real.exp_le_exp.2
  rw [← Real.exp_half]
  exact Real.exp_le_exp.2 hh

end ExpEscape
