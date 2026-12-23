# Lean files

Lean v4.33.1 with Mathlib `0df444a3`, the version Prove2Me uses. The namespace is `ExpEscape`. The height is always H₀ of the paper.

**The main theorems of the paper are stated here, not proved.** `Theorems/ExpEscape_Main.lean` has nine statements, each with `sorry` as its proof. One of them, `exists_logRegular`, is proved in `Solutions/`. `Theorems/ExpEscape_Lemmas.lean` states seven lemmas in the same way, and all but Proposition 5.2 are proved in `Solutions/`.

| File | Content | `sorry` |
|---|---|---|
| `Definitions/Def_ExpEscape.lean` | the map, its singular orbit, ergodicity, non-recurrence, ω-limit set, height H and its inverse T | none |
| `Theorems/ExpEscape_Main.lean` | the nine statements | all |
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
| `Solutions/ExpEscape_Goal.lean` | Question 2 of Cui, Huang and Wang follows from three of the nine statements | through `Theorems/` |

## Checking the files

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` reports a `sorry` warning for each statement in `Theorems/`. `Audit.lean` prints the axioms of the main proved results.

On every push that changes the Lean files, GitHub Actions runs [lean-proof-guard](https://github.com/carlok/lean-proof-guard). It audits every declaration of the definitions and proofs for `sorry` and for non-standard axioms, except in `ExpEscape_Goal.lean`, which rests on unproved statements. `check-statements.sh` then compares the seven proved statements with the ones in `Theorems/`, term by term. Neither check can tell whether a statement says what the paper means. For that, compare `Theorems/` and `Definitions/` with the paper.
