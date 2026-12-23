import Solutions.ExpEscape_Climb
import Solutions.ExpEscape_Recurrent

/-! Theorem B(ii): if the singular orbit escapes regularly with an irrational shift `δ`, then `f` is
ergodic. An invariant set fills the same fraction `L` of every annulus of large height, in the limit.
A set of positive measure must fill some of these annuli almost completely, so `L = 1`; the same holds
for the complement, a contradiction. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- An invariant set of positive measure fills some annuli of large height almost completely. -/
theorem frequently_full {lam : ℂ} (h : Escaping lam) {E : Set ℂ} (hE : MeasurableSet E)
    (hfE : ∀ z ∈ E, expMap lam z ∈ E) (hpos : volume E ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ᶠ u : ℝ in atTop, θ < frac E u := by
  intro hcon
  obtain ⟨U, hU⟩ := eventually_atTop.1 hcon
  refine hpos (null_of_bound h hE hfE (le_max_right U 0) hθ0 hθ1 fun a ha => ?_)
  rw [volume_eq_frac hE]
  have h1 := not_lt.1 (hU a.re ((le_max_left _ _).trans ha))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- **Theorem B(ii).** Regular escape with an irrational shift `δ` between `-1` and `1` makes `f`
ergodic. -/
theorem theorem_B_ii (lam : ℂ) (del : ℝ) (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hirr : Irrational del) (hL : LogRegular lam del) : IsErgodic (expMap lam) := by
  intro E hE hpre
  have hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E := fun z => by
    rw [← mem_preimage, hpre]
  obtain ⟨L, hLim⟩ := exists_common_limit h h1 h2 hirr hL hE hinv
  by_contra hcon
  push Not at hcon
  obtain ⟨hE0, hE1⟩ := hcon
  have hev := hLim (1 / 8) (by norm_num)
  obtain ⟨u, hu1, hu2, -⟩ := ((frequently_full h hE (fun z hz => (hinv z).2 hz) hE0
    (θ := 3 / 4) (by norm_num) (by norm_num)).and_eventually hev).exists
  obtain ⟨v, hv1, -, hv2⟩ := ((frequently_full h hE.compl (fun z hz hz' => hz ((hinv z).1 hz')) hE1
    (θ := 3 / 4) (by norm_num) (by norm_num)).and_eventually hev).exists
  linarith only [hu1, hu2, hv1, hv2]

end ExpEscape
