import Definitions.Def_ExpEscape

/-! The main statements of the paper. Every theorem here is stated only: its proof is `sorry`. -/

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-- Goal. Question 2 of Cui, Huang and Wang has a positive answer. -/
theorem ergodic_nonrecurrent_exists :
    ∃ lam : ℂ, Escaping lam ∧ IsErgodic (expMap lam) ∧ DynNonrecurrent (expMap lam) := by
  sorry

/-- Theorem A (i): at or below the critical speed. -/
theorem recurrent_below (lam : ℂ) (b : ℝ) (h : Escaping lam) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, height ‖orb lam n‖ ≤
      height n - 1 + 1 / height n + b / (height n * Real.log (height n))) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  sorry

/-- Theorem A (ii): above the critical speed. -/
theorem nonrecurrent_above (lam : ℂ) (b : ℝ) (h : Escaping lam) (hb : 1 < b)
    (hH : ∀ᶠ n : ℕ in atTop,
      height n - 1 + 1 / height n + b / (height n * Real.log (height n)) ≤ height ‖orb lam n‖) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  sorry

/-- Theorem B (i). -/
theorem not_ergodic_of_rational (lam : ℂ) (del : ℚ) (h : Escaping lam)
    (h1 : -1 < del) (h2 : del < 1) (hG : HeightRegular lam del) :
    ¬ IsErgodic (expMap lam) := by
  sorry

/-- Theorem B (ii). -/
theorem ergodic_of_irrational (lam : ℂ) (del : ℝ) (h : Escaping lam)
    (h1 : -1 < del) (h2 : del < 1) (hirr : Irrational del) (hL : LogRegular lam del) :
    IsErgodic (expMap lam) := by
  sorry

/-- Theorem B, last claim: such maps exist for every `del < 1`. -/
theorem exists_logRegular (del : ℝ) (h2 : del < 1) :
    ∃ lam : ℂ, Escaping lam ∧ LogRegular lam del := by
  sorry

/-- Theorem C: fast regular escape. -/
theorem not_ergodic_of_fast (lam : ℂ) (g : ℕ → ℝ) (om : ℝ → ℝ) (h : Escaping lam)
    (hg : Monotone g) (hom : Antitone om) (hs : Summable fun k : ℕ => om k)
    (hF : ∀ᶠ n : ℕ in atTop, height n + 1 - om (g n) ≤ g n ∧ g (n + 1) - g n ≤ om (g n) ∧
      |height ‖orb lam n‖ - g n| ≤ om (g n)) :
    ¬ IsErgodic (expMap lam) := by
  sorry

/-- Corollary 1.2: polynomial speeds, and their iterated exponentials. -/
theorem not_ergodic_of_iterated_exp (lam : ℂ) (j : ℕ) (al be : ℝ) (hal : 0 < al)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp^[j] ((n : ℝ) ^ al) ≤ ‖orb lam n‖ ∧
      ‖orb lam n‖ ≤ Real.exp^[j] ((n : ℝ) ^ be)) :
    ¬ IsErgodic (expMap lam) := by
  sorry

/-- Theorem D: closeness in height of order `e^{-H(n)}` does not give ergodicity. -/
theorem golden_example :
    ∃ lam : ℂ, Escaping lam ∧ ¬ IsErgodic (expMap lam) ∧
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |height ‖orb lam n‖ - height n + (Real.sqrt 5 - 1) / 2| ≤ C * Real.exp (-height n) := by
  sorry

/-- Theorem A (i) for the height `Θ ∘ H`, where `Θ` is increasing, continuously differentiable and
commutes with `x ↦ x + 1`. -/
theorem recurrent_below_height (Θ : ℝ → ℝ) (hmono : StrictMono Θ)
    (hadd : ∀ x, Θ (x + 1) = Θ x + 1) (h0 : Θ 0 = 0) (hsm : ContDiff ℝ 1 Θ) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : b < 1)
    (hH : ∀ᶠ n : ℕ in atTop, Θ (height ‖orb lam n‖) ≤ Θ (height n) - 1 + 1 / Θ (height n)
      + b / (Θ (height n) * Real.log (Θ (height n)))) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  sorry

/-- Theorem A (ii) for the height `Θ ∘ H`. -/
theorem nonrecurrent_above_height (Θ : ℝ → ℝ) (hmono : StrictMono Θ)
    (hadd : ∀ x, Θ (x + 1) = Θ x + 1) (h0 : Θ 0 = 0) (hsm : ContDiff ℝ 1 Θ) (lam : ℂ) (b : ℝ)
    (h : Escaping lam) (hb : 1 < b)
    (hH : ∀ᶠ n : ℕ in atTop, Θ (height n) - 1 + 1 / Θ (height n)
      + b / (Θ (height n) * Real.log (Θ (height n))) ≤ Θ (height ‖orb lam n‖)) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  sorry

/-- Corollary 1.1, at or below the critical speed. The number `(∫₀¹ dx / p(x))⁻¹` is the harmonic
mean of `p`. -/
theorem recurrent_below_periodic (lam : ℂ) (p : ℝ → ℝ) (h : Escaping lam)
    (hp : Continuous p) (hper : ∀ x, p (x + 1) = p x) (hpos : ∀ x, 0 < p x)
    (hm : (∫ x in (0 : ℝ)..1, 1 / p x)⁻¹ < 1 ∨
      ((∫ x in (0 : ℝ)..1, 1 / p x)⁻¹ = 1 ∧ ContDiff ℝ 1 p))
    (hH : ∀ᶠ n : ℕ in atTop, height ‖orb lam n‖ ≤ height n - 1 + p (height n) / height n) :
    IsErgodic (expMap lam) ∧ ¬ DynNonrecurrent (expMap lam) ∧
      (∀ A : Set ℂ, MeasurableSet A → 0 < volume A →
        ∀ᵐ z : ℂ, ∃ᶠ n : ℕ in atTop, (expMap lam)^[n] z ∈ A) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z = univ := by
  sorry

/-- Corollary 1.1, above the critical speed. -/
theorem nonrecurrent_above_periodic (lam : ℂ) (p : ℝ → ℝ) (h : Escaping lam)
    (hp : Continuous p) (hper : ∀ x, p (x + 1) = p x) (hpos : ∀ x, 0 < p x)
    (hm : 1 < (∫ x in (0 : ℝ)..1, 1 / p x)⁻¹)
    (hH : ∀ᶠ n : ℕ in atTop, height n - 1 + p (height n) / height n ≤ height ‖orb lam n‖) :
    DynNonrecurrent (expMap lam) ∧
      ∀ᵐ z : ℂ, omegaSet (expMap lam) z =
        ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty} := by
  sorry

end ExpEscape
