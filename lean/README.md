# Lean files

Lean v4.37.1 with Mathlib v4.37.1 (`58f6e1ab`). The proofs on Prove2Me were accepted with Lean v4.33.1 and Mathlib `0df444a3`, the version it uses. The namespace is `ExpEscape`. The height H is H₀ of the paper. Theorem A is also proved for the other heights of the paper.

**All thirteen main statements are proved here.** `Theorems/ExpEscape_Main.lean` lists them, each with `sorry` as its proof. The proofs are in `Solutions/`: `recurrent_below` and `nonrecurrent_above`, the two parts of Theorem A; `recurrent_below_height` and `nonrecurrent_above_height`, the same for the other heights; `recurrent_below_periodic` and `nonrecurrent_above_periodic`, Corollary 1.1; `not_ergodic_of_rational` and `ergodic_of_irrational`, Theorem B(i) and (ii); `exists_logRegular`, the last claim of Theorem B; `not_ergodic_of_fast`, Theorem C; `not_ergodic_of_iterated_exp`, Corollary 1.2; `golden_example`, Theorem D; and `ergodic_nonrecurrent_exists`, the answer to Question 2 of Cui, Huang and Wang. `Solutions/ExpEscape_TheoremB.lean` puts Theorem B together in one statement. `Theorems/ExpEscape_Lemmas.lean` states seven lemmas in the same way, and all but Proposition 5.2 are proved in `Solutions/`.

| File | Content | `sorry` |
|---|---|---|
| `Definitions/Def_ExpEscape.lean` | the map, its singular orbit, ergodicity, non-recurrence, ω-limit set, height H and its inverse T | none |
| `Theorems/ExpEscape_Main.lean` | the thirteen statements | all |
| `Theorems/ExpEscape_Lemmas.lean` | Lemma 2.2, Proposition 5.2, Lemmas 5.3, 5.4(i), 5.4(ii) and 11.1, and the dichotomy that 5.3 and 5.4 give together, as statements | all |
| `Solutions/ExpEscape_Height.lean` | functional equations, monotonicity and inverse relation for H and T; the first inequality of Lemma 2.2 | none |
| `Solutions/ExpEscape_Nonsingular.lean` | f pulls null sets back to null sets | none |
| `Solutions/ExpEscape_Conclusions.lean` | the main step of Lemma 5.4(i); how ergodicity, recurrence and dense orbits follow once almost every orbit visits every set of positive measure | none |
| `Solutions/ExpEscape_Drift.lean` | the drift inequalities for steps +1 and −1 + c/h, with power potentials | none |
| `Solutions/ExpEscape_LogDrift.lean` | the drift inequalities used in the proof of Theorem A, with logarithmic potentials | none |
| `Solutions/ExpEscape_Orbit.lean` | maps with a prescribed speed of escape, by a fixed-point argument | none |
| `Solutions/ExpEscape_Existence.lean` | the last claim of Theorem B (`exists_logRegular`), and a map with n ≤ aₙ ≤ n² | none |
| `Solutions/ExpEscape_Slow.lean` | a map with aₙ ≤ log n; so the hypotheses of `recurrent_below` can be satisfied | none |
| `Solutions/ExpEscape_Lemmas.lean` | Lemmas 2.2, 5.4(i) and 11.1 as stated in the paper | none |
| `Solutions/ExpEscape_Koebe.lean` | Koebe's distortion and quarter theorems. **Not ours:** from OpenAI's Lean library, in the port that dbenbenn published on Prove2Me (sources in the file) | none |
| `Solutions/ExpEscape_Univalent.lean` | inverse branches of the iterates on discs that the singular orbit avoids; Koebe's theorems on an arbitrary disc; a three circles bound | none |
| `Solutions/ExpEscape_Pullback.lean` | iterates of f do not converge to the identity near a point off the singular orbit; a forward invariant set with density point z fills a disc about every point that z is pulled back from | none |
| `Solutions/ExpEscape_Visits.lean` | Lemma 5.4(ii), by an argument that differs from the paper's: no density of repelling periodic points, no topological exactness | none |
| `Solutions/ExpEscape_Expansion.lean` | an orbit that stays away from 0 and accumulates only on the singular orbit and at ∞ is expanding, and discs of any fixed size can be pulled back along it | none |
| `Solutions/ExpEscape_Omega.lean` | Lemma 5.3, by an argument that differs from the paper's: no averages over circles, no Proposition 5.2 | none |
| `Solutions/ExpEscape_Dichotomy.lean` | Lemmas 5.3 and 5.4 combined: every escaping map is either ergodic and recurrent, or non-recurrent with ω(z) = P(f) ∪ {∞} for almost every z | none |
| `Solutions/ExpEscape_HeightGrowth.lean` | how the height changes under square roots and small powers; the height after a step to the right | none |
| `Solutions/ExpEscape_Rescale.lean` | the other heights Θ ∘ H, where Θ is increasing, Lipschitz and commutes with x ↦ x + 1; their values after a step to the right and after a passage near the singular orbit | none |
| `Solutions/ExpEscape_Boxes.lean` | the averaging step: an annulus is covered by boxes, half of its weight at most lies in the left half-plane | none |
| `Solutions/ExpEscape_Passage.lean` | the passage near the singular orbit as a perturbed translation in the logarithmic coordinate, and where it lands | none |
| `Solutions/ExpEscape_BadSet.lean` | the starting points for which a passage is not controlled have small total length | none |
| `Solutions/ExpEscape_Closing.lean` | the logarithmic drift inequality absorbs all errors | none |
| `Solutions/ExpEscape_Critical.lean` | Theorem A(ii), by an argument that differs from the paper's: induction on the number of steps for one disc, then the dichotomy; no Proposition 5.2 | none |
| `Solutions/ExpEscape_Shift.lean` | the centre of an annulus can be moved at a small cost; a sum of truncated exponentials | none |
| `Solutions/ExpEscape_Windows.lean` | the averaging step with wide boxes and an annulus centred at 0 | none |
| `Solutions/ExpEscape_Cells.lean` | the left half-plane in strips: the points that a passage does not control cost only a logarithmic amount per strip, and the next strip pays for it | none |
| `Solutions/ExpEscape_Density.lean` | a compact set that catches most points after a moderate step; around a density point of a forward invariant set, discs of fixed size fill up along far-left times | none |
| `Solutions/ExpEscape_Potential.lean` | the potential β log log h + 1/2 − 1/h and the inequalities for large heights | none |
| `Solutions/ExpEscape_Below.lean` | the main estimate for Theorem A(i): a set of orbits that avoid a suitable compact set fills at most half of the image of any box in the right half-plane | none |
| `Solutions/ExpEscape_Recurrent.lean` | Theorem A(i), by an argument that differs from the paper's at the end: a density point and Lemma 5.4(ii), no Proposition 5.2 | none |
| `Solutions/ExpEscape_OtherHeights.lean` | Theorem A for the other heights of the paper, and Corollary 1.1: the height that belongs to a periodic p, and the comparison with the critical curve | none |
| `Solutions/ExpEscape_HeightDeriv.lean` | H is continuously differentiable, with a positive, decreasing and slowly varying derivative; the maps that add a constant to the height | none |
| `Solutions/ExpEscape_Walk.lean` | a bounded Lipschitz function that is harmonic up to summable errors, for steps +1 and −δ with δ irrational, has a limit; the potentials used later | none |
| `Solutions/ExpEscape_Frac.lean` | the fraction of a box that eᶻ maps into an invariant set; it depends only on the real part of the box and is 1-Lipschitz | none |
| `Solutions/ExpEscape_Halves.lean` | one averaging step over an annulus, as an integral over its right half plus a bound for its left half | none |
| `Solutions/ExpEscape_Strips.lean` | in a strip of the left half-plane of length about Y, the fraction is close to a mean over an interval of length Y | none |
| `Solutions/ExpEscape_Regular.lean` | under regular escape, the strips near −eᵘ all have about the same length | none |
| `Solutions/ExpEscape_OneStep.lean` | one step of f: the fraction at u is at most the mean of the fractions one step to the right and one step to the left, with a summable error | none |
| `Solutions/ExpEscape_Step.lean` | the same inequality for averages over windows, in the height variable | none |
| `Solutions/ExpEscape_Climb.lean` | averages over windows of any length converge to one limit L; from this, the fraction itself is at most L + o(1) | none |
| `Solutions/ExpEscape_Irrational.lean` | Theorem B(ii), by an argument that differs from the paper's: no random walk, no functions of bounded variation, no Proposition 5.2 | none |
| `Solutions/ExpEscape_Phase.lean` | the phase of a height, and a Green sum that is a supersolution for the walk with steps +1 and −δ | none |
| `Solutions/ExpEscape_RatHeights.lean` | the heights that occur in one step under condition (G), with a summable error | none |
| `Solutions/ExpEscape_PhaseStep.lean` | a map is not ergodic if in one step the height changes by +1 or −δ up to a summable error, with δ rational and −1 ≤ δ < 1: the height modulo 1/N is then almost constant, N being the denominator of δ, and two phases give two invariant sets of positive measure whose intersection is a null set | none |
| `Solutions/ExpEscape_Rational.lean` | Theorem B(i), by an argument simpler than the paper's: condition (G) gives the assumption of the previous file | none |
| `Solutions/ExpEscape_Fast.lean` | Theorem C, by the same argument with δ = −1: under fast escape every step raises the height by about 1 | none |
| `Solutions/ExpEscape_TheoremB.lean` | the rest of Theorem B: the hypothesis of (ii) implies (G), the map is non-recurrent under (G), and it is ergodic if and only if δ is irrational | none |
| `Solutions/ExpEscape_Polynomial.lean` | Corollary 1.2, polynomial speeds and their iterated exponentials: from Theorem B(i) with δ = 0 and from Theorem C | none |
| `Solutions/ExpEscape_Golden.lean` | the golden shift δ = (√5 − 1)/2, labels ι/2 + r − lδ, and why a height is close to at most one label with a small coefficient | none |
| `Solutions/ExpEscape_SnapSpeed.lean` | a map whose singular orbit follows the labels, up to an error smaller than any power of e^(−H(n)) | none |
| `Solutions/ExpEscape_Labels.lean` | the bound for the probability of leaving the labels, and its change in one step | none |
| `Solutions/ExpEscape_GoldenMap.lean` | Theorem D: labels of two types give two invariant sets of positive measure whose intersection is a null set | none |
| `Solutions/ExpEscape_Goal.lean` | Question 2 of Cui, Huang and Wang: an ergodic, non-recurrent map exists | none |

## Checking the files

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` reports a `sorry` warning for each statement in `Theorems/`. `Audit.lean` prints the axioms of the main proved results.

On every push that changes the Lean files, GitHub Actions runs [lean-proof-guard](https://github.com/carlok/lean-proof-guard). It audits every declaration of the definitions and proofs for `sorry` and for non-standard axioms. `check-statements.sh` then compares the nineteen proved statements with the ones in `Theorems/`, term by term. Neither check can tell whether a statement says what the paper means. For that, compare `Theorems/` and `Definitions/` with the paper.
