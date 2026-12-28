import Solutions.ExpEscape_Lemmas
import Solutions.ExpEscape_Univalent

/-! Expansion along an orbit that stays away from `0` and accumulates only on the singular orbit
and at infinity. Such an orbit can be small only while it follows the singular orbit, which then
carries it far out. So the products of `|f^t(z)| / 2` grow, and discs of any fixed size can be
pulled back along the orbit. -/

open MeasureTheory Filter Topology Set Metric

namespace ExpEscape

/-- Growth of the products of a sequence whose small terms sit in blocks with product at least
`2`. -/
theorem prod_growth {x : ℕ → ℝ} {q : ℝ} {L i₀ : ℕ} (hL : 1 ≤ L) (hq : 0 < q) (hq1 : 2 * q ≤ 1)
    (h : ∀ l, i₀ ≤ l → 2 ≤ x l ∨ ((∀ k ≤ L, 2 * q ≤ ∏ t ∈ Finset.range k, x (l + t)) ∧
      2 ≤ ∏ t ∈ Finset.range L, x (l + t))) :
    ∀ k l : ℕ, i₀ ≤ l → q * (1 + k / L) ≤ ∏ t ∈ Finset.range k, x (l + t) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; linarith
    rcases h l hl with h2 | ⟨hpart, hfull⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 := ih k' (by omega) (l + 1) (by omega)
      rw [Finset.prod_range_succ']
      have h3 : ∏ t ∈ Finset.range k', x (l + (t + 1)) = ∏ t ∈ Finset.range k', x (l + 1 + t) :=
        Finset.prod_congr rfl fun t _ => by congr 1; ring
      rw [h3, add_zero]
      have h4 : (0 : ℝ) ≤ k' / L := by positivity
      have h5 : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL0]; exact hL'
      have h6 : ((k' + 1 : ℕ) : ℝ) / L = k' / L + 1 / L := by push_cast; ring
      rw [h6]
      calc q * (1 + (k' / L + 1 / L)) ≤ q * (1 + k' / L) * 2 := by nlinarith
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (le_trans (by positivity) h1)
    · rcases lt_or_ge k L with hkL | hkL
      · refine le_trans ?_ (hpart k hkL.le)
        have : (k : ℝ) / L ≤ 1 := by rw [div_le_one hL0]; exact_mod_cast hkL.le
        nlinarith
      · obtain ⟨k', rfl⟩ : ∃ k', k = L + k' := ⟨k - L, by omega⟩
        have h1 := ih k' (by omega) (l + L) (by omega)
        rw [Finset.prod_range_add]
        have h3 : ∏ t ∈ Finset.range k', x (l + (L + t)) = ∏ t ∈ Finset.range k', x (l + L + t) :=
          Finset.prod_congr rfl fun t _ => by congr 1; ring
        rw [h3]
        have h4 : (0 : ℝ) ≤ k' / L := by positivity
        have h6 : ((L + k' : ℕ) : ℝ) / L = 1 + k' / L := by push_cast; field_simp
        rw [h6]
        calc q * (1 + (1 + k' / L)) ≤ 2 * (q * (1 + k' / L)) := by nlinarith
          _ ≤ _ := mul_le_mul hfull h1 (by positivity) (le_trans (by norm_num) hfull)

theorem orb_add (lam : ℂ) (i j : ℕ) : (expMap lam)^[i] (orb lam j) = orb lam (j + i) := by
  rw [orb, orb, ← Function.iterate_add_apply, add_comm]

/-- A bounded subsequence of an orbit without accumulation points off the singular orbit has a
further subsequence that converges to a point of the singular orbit. -/
theorem subseq_to_orb {lam z : ℂ}
    (hcl : ∀ ζ : ℂ, ∀ m : ℕ → ℕ, StrictMono m →
      Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ) → ζ ∈ range (orb lam))
    {A : ℝ} {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, ‖(expMap lam)^[n] z‖ ≤ A ∧ P n) :
    ∃ (m : ℕ → ℕ) (j : ℕ), StrictMono m ∧ (∀ k, P (m k)) ∧ ‖orb lam j‖ ≤ A ∧
      Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 (orb lam j)) := by
  obtain ⟨m₀, hm₀, hm₀P⟩ := extraction_of_frequently_atTop hP
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) A).tendsto_subseq
    (fun k => mem_closedBall_zero_iff.2 (hm₀P k).1)
  obtain ⟨j, rfl⟩ := hcl ζ (m₀ ∘ φ) (hm₀.comp hφ) hlim
  exact ⟨m₀ ∘ φ, j, hm₀.comp hφ, fun k => (hm₀P (φ k)).2, mem_closedBall_zero_iff.1 hζ, hlim⟩

/-- Such an orbit is unbounded. -/
theorem frequently_large {lam z : ℂ} (h : Escaping lam)
    (hcl : ∀ ζ : ℂ, ∀ m : ℕ → ℕ, StrictMono m →
      Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ) → ζ ∈ range (orb lam)) (A : ℝ) :
    ∃ᶠ n in atTop, A ≤ ‖(expMap lam)^[n] z‖ := by
  intro hcon
  have h1 : ∀ᶠ n in atTop, ‖(expMap lam)^[n] z‖ ≤ A := hcon.mono fun n hn => (not_le.1 hn).le
  obtain ⟨m, j, hm, -, -, hlim⟩ := subseq_to_orb hcl (P := fun _ => True)
    (h1.frequently.mono fun n hn => ⟨hn, trivial⟩)
  obtain ⟨N, hN⟩ := (h.2.eventually_gt_atTop A).exists_forall_of_atTop
  have h2 : Tendsto (fun k => (expMap lam)^[N] ((expMap lam)^[m k] z)) atTop
      (𝓝 ((expMap lam)^[N] (orb lam j))) :=
    ((differentiable_iterate lam N).continuous.tendsto _).comp hlim
  rw [orb_add] at h2
  have h3 : ‖orb lam (j + N)‖ ≤ A := by
    refine le_of_tendsto h2.norm ?_
    filter_upwards [(tendsto_atTop_mono (fun k => Nat.le_add_left (m k) N)
      hm.tendsto_atTop).eventually h1] with k hk
    rwa [← Function.iterate_add_apply]
  exact absurd (hN (j + N) (by omega)) (not_lt.2 h3)

/-- Expansion: from some time on, the products of `|f^t(z)| / 2` along the orbit are bounded below
and grow. -/
theorem orbit_expansion {lam z : ℂ} (h : Escaping lam) {η : ℝ} (hη : 0 < η)
    (hz : ∀ n, 1 ≤ n → η ≤ ‖(expMap lam)^[n] z‖)
    (hcl : ∀ ζ : ℂ, ∀ m : ℕ → ℕ, StrictMono m →
      Tendsto (fun k => (expMap lam)^[m k] z) atTop (𝓝 ζ) → ζ ∈ range (orb lam)) :
    ∃ (q : ℝ) (L i₀ : ℕ), 0 < q ∧ 1 ≤ L ∧ ∀ k l : ℕ, i₀ ≤ l →
      q * (1 + k / L) ≤ ∏ t ∈ Finset.range k, ‖(expMap lam)^[l + t] z‖ / 2 := by
  obtain ⟨J, hJ⟩ := (h.2.eventually_ge_atTop 6).exists_forall_of_atTop
  set e := min (η / 2) 1 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_right _ _
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 / e ^ J) (one_lt_two : (1 : ℝ) < 2)
  have hK' : 2 ≤ e ^ J * 2 ^ (K + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hK
    rw [pow_succ]
    have : 0 < (2 : ℝ) ^ K * e ^ J := by positivity
    nlinarith
  set L := J + (K + 1) with hL
  have hL1 : 1 ≤ L := by omega
  -- a small term is followed by a block that shadows the singular orbit
  have hblock : ∀ᶠ m in atTop, ‖(expMap lam)^[m] z‖ ≤ 4 →
      ∃ j, ∀ i < L, ‖(expMap lam)^[m + i] z - orb lam (j + i)‖ < 1 := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨m, j, hm, hmP, -, hlim⟩ := subseq_to_orb hcl (A := 4)
      (P := fun m => ¬ ∃ j, ∀ i < L, ‖(expMap lam)^[m + i] z - orb lam (j + i)‖ < 1)
      (hcon.mono fun m hm => by push Not at hm ⊢; exact hm)
    have h1 : ∀ᶠ k in atTop, ∀ i ∈ Finset.range L,
        ‖(expMap lam)^[m k + i] z - orb lam (j + i)‖ < 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      have h2 : Tendsto (fun k => (expMap lam)^[i] ((expMap lam)^[m k] z)) atTop
          (𝓝 ((expMap lam)^[i] (orb lam j))) :=
        ((differentiable_iterate lam i).continuous.tendsto _).comp hlim
      rw [orb_add] at h2
      filter_upwards [h2.eventually (ball_mem_nhds _ one_pos)] with k hk
      rw [dist_eq_norm, ← Function.iterate_add_apply, add_comm i] at hk
      exact hk
    obtain ⟨k, hk⟩ := h1.exists
    exact hmP k ⟨j, fun i hi => hk i (Finset.mem_range.2 hi)⟩
  obtain ⟨i₁, hi₁⟩ := hblock.exists_forall_of_atTop
  refine ⟨e ^ J / 2, L, i₁ + 1, by positivity, hL1,
    prod_growth (x := fun t => ‖(expMap lam)^[t] z‖ / 2) (q := e ^ J / 2) hL1 (by positivity) ?_
      fun l hl => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact pow_le_one₀ he0.le he1
  rcases le_or_gt ‖(expMap lam)^[l] z‖ 4 with h4 | h4
  swap
  · left; linarith
  right
  obtain ⟨j, hj⟩ := hi₁ l (by omega) h4
  have hterm : ∀ i < L, (if i < J then e else 2) ≤ ‖(expMap lam)^[l + i] z‖ / 2 := by
    intro i hi
    split_ifs with hiJ
    · exact (min_le_left _ _).trans (by linarith [hz (l + i) (by omega)])
    · have h1 := hj i hi
      have h2 := hJ (j + i) (by omega)
      have h3 := norm_le_norm_add_norm_sub' (orb lam (j + i)) ((expMap lam)^[l + i] z)
      rw [norm_sub_rev] at h3
      linarith
  have hprod : ∀ k ≤ L, ∏ i ∈ Finset.range k, (if i < J then e else (2 : ℝ)) ≤
      ∏ t ∈ Finset.range k, ‖(expMap lam)^[l + t] z‖ / 2 := fun k hk =>
    Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity)
      fun i hi => hterm i (by have := Finset.mem_range.1 hi; omega)
  have hsmall : ∀ k ≤ J, ∏ i ∈ Finset.range k, (if i < J then e else (2 : ℝ)) = e ^ k := by
    intro k hk
    rw [Finset.prod_congr rfl fun i hi => if_pos (by have := Finset.mem_range.1 hi; omega)]
    simp
  have hbig : ∀ k, ∏ i ∈ Finset.range (J + k), (if i < J then e else (2 : ℝ)) = e ^ J * 2 ^ k := by
    intro k
    rw [Finset.prod_range_add, hsmall J le_rfl]
    congr 1
    rw [Finset.prod_congr rfl fun i _ => if_neg (by omega)]
    simp
  refine ⟨fun k hk => ?_, le_trans (by rw [hL, hbig]; exact hK') (hprod L le_rfl)⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  refine le_trans ?_ (hprod k hk)
  rcases le_total k J with hkJ | hkJ
  · rw [hsmall k hkJ]; exact pow_le_pow_of_le_one he0.le he1 hkJ
  · obtain ⟨k', rfl⟩ : ∃ k', k = J + k' := ⟨k - J, by omega⟩
    rw [hbig]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

/-- A disc about `f^n(w)` can be pulled back along the orbit of `w` as long as the products of
`|f^t(w)| / 2` up to time `n` are at least its radius. -/
theorem long_branch {lam : ℂ} (hlam : lam ≠ 0) {S : ℝ} (n : ℕ) : ∀ w : ℂ,
    (∀ i < n, S ≤ ∏ t ∈ Finset.range (n - i), ‖(expMap lam)^[i + 1 + t] w‖ / 2) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball ((expMap lam)^[n] w) S) ∧ g ((expMap lam)^[n] w) = w ∧
      ∀ u ∈ ball ((expMap lam)^[n] w) S, (expMap lam)^[n] (g u) = u ∧
        ‖g u - w‖ * ∏ t ∈ Finset.range n, ‖(expMap lam)^[1 + t] w‖ / 2 ≤ S := by
  induction n with
  | zero =>
    intro w _
    exact ⟨id, differentiableOn_id, rfl, fun u hu => ⟨rfl, by simpa using (mem_ball_iff_norm.1 hu).le⟩⟩
  | succ n ih =>
    intro w hw
    set w' := expMap lam w with hw'
    have hw'0 : w' ≠ 0 := by rw [hw', expMap]; exact mul_ne_zero hlam (Complex.exp_ne_zero _)
    have hn' : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
    have hshift : ∀ t, (expMap lam)^[t + 1] w = (expMap lam)^[t] w' := fun t => by
      rw [Function.iterate_succ_apply]
    obtain ⟨g, hg, hgc, hgu⟩ := ih w' fun i hi => by
      have h1 := hw (i + 1) (by omega)
      rw [show n + 1 - (i + 1) = n - i by omega] at h1
      refine h1.trans (le_of_eq (Finset.prod_congr rfl fun t _ => ?_))
      rw [show i + 1 + 1 + t = i + 1 + t + 1 by ring, hshift]
    set Q := ∏ t ∈ Finset.range n, ‖(expMap lam)^[1 + t] w'‖ / 2 with hQ
    have hprod : ∏ t ∈ Finset.range (n + 1), ‖(expMap lam)^[1 + t] w‖ / 2 = Q * (‖w'‖ / 2) := by
      rw [Finset.prod_range_succ']
      congr 1
    have hQ0 : 0 < Q := Finset.prod_pos fun t _ => by
      rw [add_comm, Function.iterate_succ_apply', expMap]
      exact div_pos (norm_pos_iff.2 (mul_ne_zero hlam (Complex.exp_ne_zero _))) two_pos
    have hS := hw 0 (by omega)
    simp only [Nat.sub_zero, zero_add] at hS
    rw [hprod] at hS
    rw [hshift]
    have hquot : ∀ u ∈ ball ((expMap lam)^[n] w') S, ‖g u / w' - 1‖ ≤ 1 / 2 := by
      intro u hu
      have h1 := (hgu u hu).2
      have h2 : ‖g u - w'‖ ≤ ‖w'‖ / 2 := by
        refine le_of_mul_le_mul_right (h1.trans ?_) hQ0
        rw [mul_comm]; exact hS
      rw [show g u / w' - 1 = (g u - w') / w' by field_simp, norm_div, div_le_iff₀ hn']
      linarith
    have hslit : ∀ u ∈ ball ((expMap lam)^[n] w') S, g u / w' ∈ Complex.slitPlane := by
      intro u hu
      left
      have h1 := (Complex.abs_re_le_norm _).trans (hquot u hu)
      rw [Complex.sub_re, Complex.one_re, abs_le] at h1
      linarith [h1.1]
    refine ⟨fun u => w + Complex.log (g u / w'), ?_, ?_, fun u hu => ⟨?_, ?_⟩⟩
    · exact ((hg.div_const w').clog hslit).const_add w
    · simp only [hgc, div_self hw'0, Complex.log_one, add_zero]
    · rw [Function.iterate_succ_apply]
      have h1 : expMap lam (w + Complex.log (g u / w')) = g u := by
        rw [expMap, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu)),
          ← mul_assoc]
        change w' * (g u / w') = g u
        field_simp
      rw [h1]
      exact (hgu u hu).1
    · rw [hprod, add_sub_cancel_left]
      have h1 : ‖Complex.log (g u / w')‖ ≤ 3 / 2 * ‖g u / w' - 1‖ := by
        have := Complex.norm_log_one_add_half_le_self (hquot u hu)
        rwa [add_sub_cancel] at this
      have h2 : ‖g u / w' - 1‖ * ‖w'‖ = ‖g u - w'‖ := by
        rw [← norm_mul]; congr 1; field_simp
      calc ‖Complex.log (g u / w')‖ * (Q * (‖w'‖ / 2))
          ≤ 3 / 2 * ‖g u / w' - 1‖ * (Q * (‖w'‖ / 2)) := by gcongr
        _ = 3 / 4 * ((‖g u / w' - 1‖ * ‖w'‖) * Q) := by ring
        _ = 3 / 4 * (‖g u - w'‖ * Q) := by rw [h2]
        _ ≤ ‖g u - w'‖ * Q := by nlinarith [mul_nonneg (norm_nonneg (g u - w')) hQ0.le]
        _ ≤ S := (hgu u hu).2

end ExpEscape
