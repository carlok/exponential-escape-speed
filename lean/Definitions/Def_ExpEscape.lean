import Mathlib

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-! ## The exponential family and its singular orbit -/

/-- The map `f(z) = lam * e^z`. -/
noncomputable def expMap (lam : ℂ) (z : ℂ) : ℂ := lam * Complex.exp z

/-- The singular orbit `s_n = f^n(0)`, so `s_0 = 0` and `s_1 = lam`. -/
noncomputable def orb (lam : ℂ) (n : ℕ) : ℂ := (expMap lam)^[n] 0

/-- `f` is *escaping*: `lam ≠ 0` and `|f^n(0)| → ∞`. -/
def Escaping (lam : ℂ) : Prop :=
  lam ≠ 0 ∧ Tendsto (fun n : ℕ => ‖orb lam n‖) atTop atTop

/-- The postsingular set `P(f)`, the closure of `{f^n(0) : n ≥ 0}` in the plane. -/
noncomputable def postSing (lam : ℂ) : Set ℂ := closure (range (orb lam))

/-! ## Three properties of a self-map of the plane, with respect to Lebesgue measure -/

/-- Ergodicity for a map that need not preserve the measure: an invariant measurable set is null
or has null complement. -/
def IsErgodic (f : ℂ → ℂ) : Prop :=
  ∀ E : Set ℂ, MeasurableSet E → f ⁻¹' E = E → volume E = 0 ∨ volume Eᶜ = 0

/-- Dynamical non-recurrence in the sense of Cui, Huang and Wang: some set `A` of positive measure
is disjoint from all its forward images `f^n(A)`, `n ≥ 1`. -/
def DynNonrecurrent (f : ℂ → ℂ) : Prop :=
  ∃ A : Set ℂ, MeasurableSet A ∧ 0 < volume A ∧ ∀ n : ℕ, 1 ≤ n → Disjoint A (f^[n] '' A)

/-- The `ω`-limit set of `z`, taken in the Riemann sphere `ℂ ∪ {∞}`. -/
def omegaSet (f : ℂ → ℂ) (z : ℂ) : Set (OnePoint ℂ) :=
  {w | MapClusterPt w atTop (fun n : ℕ => ((f^[n] z : ℂ) : OnePoint ℂ))}

/-! ## The iterated-logarithm height -/

/-- The height `H`: `H(x) = x` for `x ≤ 1`, and `H(e^x) = H(x) + 1` for `x ≥ 0`. In closed form,
`H(x) = n + log^[n] x` with `n` least such that `log^[n] x ≤ 1`. Only `x ≥ 0` matters. -/
noncomputable def height (x : ℝ) : ℝ :=
  (sInf {n : ℕ | Real.log^[n] x ≤ 1} : ℕ) + Real.log^[sInf {n : ℕ | Real.log^[n] x ≤ 1}] x

/-- The inverse `T` of the height on `[0, ∞)`: `T(h) = exp^[⌊h⌋] (h - ⌊h⌋)`. -/
noncomputable def tower (h : ℝ) : ℝ := Real.exp^[⌊h⌋₊] (h - ⌊h⌋₊)

/-! ## The two regularity conditions on the speed of escape

In both, the error at time `n` is bounded by `e k` for every natural number `k ≤ H(n)`, where `e`
is summable. This says that `k ↦ sup {error at n : H(n) ≥ k}` is summable. -/

/-- Condition (G): `|H(|s_n|) - H(n) + del|` is small, with an error summable over integer heights. -/
def HeightRegular (lam : ℂ) (del : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ height n →
    |height ‖orb lam n‖ - height n + del| ≤ e k

/-- The stronger condition: `log |s_n| = (1 + ε_n) T(H(n) - 1 - del)`, with `ε_n` summable over
integer heights. -/
def LogRegular (lam : ℂ) (del : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ height n →
    |Real.log ‖orb lam n‖ / tower (height n - 1 - del) - 1| ≤ e k

end ExpEscape
