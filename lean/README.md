# Lean files

Lean v4.33.1 with Mathlib `0df444a3`, the version Prove2Me uses. The namespace is `ExpEscape`. The height is always H₀ of the paper.

**The main theorems of the paper are stated here, not proved.** `Theorems/ExpEscape_Main.lean` has nine statements, each with `sorry` as its proof. One of them, `exists_logRegular`, is proved in `Solutions/`. `Theorems/ExpEscape_Lemmas.lean` states six lemmas in the same way, and three of those are proved in `Solutions/`.

| File | Content | `sorry` |
|---|---|---|
| `Definitions/Def_ExpEscape.lean` | the map, its singular orbit, ergodicity, non-recurrence, ω-limit set, height H and its inverse T | none |
| `Theorems/ExpEscape_Main.lean` | the nine statements | all |
| `Theorems/ExpEscape_Lemmas.lean` | Lemma 2.2, Proposition 5.2, Lemmas 5.3, 5.4(i), 5.4(ii) and 11.1 as statements | all |
| `Solutions/ExpEscape_Height.lean` | functional equations, monotonicity and inverse relation for H and T; the first inequality of Lemma 2.2 | none |
| `Solutions/ExpEscape_Nonsingular.lean` | f pulls null sets back to null sets | none |
| `Solutions/ExpEscape_Conclusions.lean` | the main step of Lemma 5.4(i); how ergodicity, recurrence and dense orbits follow once almost every orbit visits every set of positive measure | none |
| `Solutions/ExpEscape_Drift.lean` | the drift inequalities for steps +1 and −1 + c/h, with power potentials | none |
| `Solutions/ExpEscape_LogDrift.lean` | the drift inequalities used in the proof of Theorem A, with logarithmic potentials | none |
| `Solutions/ExpEscape_Orbit.lean` | maps with a prescribed speed of escape, by a fixed-point argument | none |
| `Solutions/ExpEscape_Existence.lean` | the last claim of Theorem B (`exists_logRegular`), and a map with n ≤ aₙ ≤ n² | none |
| `Solutions/ExpEscape_Slow.lean` | a map with aₙ ≤ log n; so the hypotheses of `recurrent_below` can be satisfied | none |
| `Solutions/ExpEscape_Lemmas.lean` | Lemmas 2.2, 5.4(i) and 11.1 as stated in the paper | none |
| `Solutions/ExpEscape_Goal.lean` | Question 2 of Cui, Huang and Wang follows from three of the nine statements | through `Theorems/` |

## Checking the files

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` reports a `sorry` warning for each statement in `Theorems/`. `Audit.lean` prints the axioms of the main proved results.
