import Definitions.Def_ExpEscape

/-! Lemmas of the paper that the proofs of the main theorems pass through. Every theorem here is
stated only: its proof is `sorry`. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-- Lemma 2.2: a fixed loss of height costs more than a square root of the logarithm. -/
theorem tower_sub_le_exp_sqrt (g : ℝ) (hg : 0 < g) :
    ∀ᶠ h : ℝ in atTop, tower (h - g) ≤ Real.exp (Real.log (tower h) ^ (1 / 2 : ℝ)) ∧
      Real.exp (Real.log (tower h) ^ (1 / 2 : ℝ)) ≤ tower h ^ (1 / 2 : ℝ) := by
  sorry

/-- Proposition 5.2: from lower density bounds on discs to full measure. -/
theorem full_measure_of_density (lam : ℂ) (h : Escaping lam) (E : Set ℂ) (hE : MeasurableSet E)
    (hper : (fun z : ℂ => z + 2 * Real.pi * Complex.I) ⁻¹' E = E)
    (hinv : expMap lam ⁻¹' E ⊆ E)
    (hD1 : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ t : ℝ, ∀ w : ℂ, t ≤ w.re →
      ENNReal.ofReal κ * volume (Metric.ball w r) ≤ volume (E ∩ Metric.ball w r))
    (hD2 : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → ∃ κ : ℝ, 0 < κ ∧ ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ (w : ℂ) (r : ℝ), x₀ ≤ -w.re → c * -w.re ≤ r → r ≤ -w.re / 2 →
        ENNReal.ofReal κ * volume (Metric.ball w r) ≤ volume (E ∩ Metric.ball w r)) :
    volume Eᶜ = 0 := by
  sorry

/-- Lemma 5.3: almost every orbit accumulates on the closed singular orbit and at infinity. -/
theorem postSing_subset_omegaSet (lam : ℂ) (h : Escaping lam) :
    ∀ᵐ z : ℂ, ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} ⊆
      omegaSet (expMap lam) z := by
  sorry

/-- Lemma 5.4(i): no further accumulation points implies dynamical non-recurrence. -/
theorem nonrecurrent_of_omegaSet_subset (lam : ℂ) (h : Escaping lam)
    (hω : ∀ᵐ z : ℂ, omegaSet (expMap lam) z ⊆
      ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty}) :
    DynNonrecurrent (expMap lam) := by
  sorry

/-- Lemma 5.4(ii): infinitely many visits to one compact set off the singular orbit give
ergodicity and visits to every set of positive measure. -/
theorem ergodic_of_compact_visits (lam : ℂ) (h : Escaping lam) (B : Set ℂ) (hB : IsCompact B)
    (hdisj : Disjoint B (postSing lam))
    (hvis : ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ B) :
    IsErgodic (expMap lam) ∧ ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A := by
  sorry

/-- Lemmas 5.3 and 5.4 combined: an escaping map is either ergodic, with almost every orbit visiting
every set of positive measure infinitely often, or dynamically non-recurrent, with the smallest
possible `ω`-limit sets for almost every point. -/
theorem ergodic_or_nonrecurrent (lam : ℂ) (h : Escaping lam) :
    (IsErgodic (expMap lam) ∧ ∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
      ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∨
    (DynNonrecurrent (expMap lam) ∧ ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
      ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty}) := by
  sorry

/-- Lemma 11.1: maps whose singular orbit follows `2πi k n` up to a logarithmic correction. -/
theorem exists_orbit_prescribed (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (h10 : 10 ≤ k 1)
    (hmin : ∀ n : ℕ, 1 ≤ n → k 1 ≤ k n)
    (hlog : ∀ n : ℕ, 1 ≤ n → Real.log (k (n + 1)) ≤ k n) :
    ∃ lam : ℂ, Escaping lam ∧ ∀ n : ℕ, 1 ≤ n →
      ‖orb lam n - 2 * Real.pi * Complex.I * (k n : ℂ) -
        (Real.log (k (n + 1) / k 1) : ℝ)‖ ≤ 1 / 2 := by
  sorry

end ExpEscape
