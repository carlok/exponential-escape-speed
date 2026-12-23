# Escape speed of the exponential map

What does a typical orbit of f(z) = λeᶻ do when the singular value 0 escapes to infinity, and how does the answer depend on how fast it escapes?

**Paper:** [hexagon:2612.06509](https://hexagonmath.org/2612.06509v1), December 2026. Also here as [PDF](paper/escape-speed.pdf) and [source](paper/escape-speed.tex).

## The paper

Write aₙ = |fⁿ(0)|, and let H be the iterated-logarithm height: H(x) = x on [0, 1] and H(eˣ) = H(x) + 1. The height of log n is H(n) − 1.

- **Theorem A (critical speed).** The critical speed is H(aₙ) = H(n) − 1 + 1/H(n), slightly above log n. At or below it, f is ergodic and recurrent, and almost every orbit is dense. If H(aₙ) ≥ H(n) − 1 + c/H(n) with c > 1, then almost every orbit accumulates exactly on the closed singular orbit and at ∞, and f is dynamically non-recurrent. The paper also has the next term of the threshold, and Corollary 1.1 replaces 1/H(n) by p(H(n))/H(n) with a periodic function p; then the harmonic mean of p decides.
- **Theorem B (dichotomy).** Suppose that aₙ follows the speed of height H(n) − δ regularly, with −1 < δ < 1. Then f is non-recurrent, and it is ergodic if and only if δ is irrational.
- **Theorem C (fast escape).** If the escape is faster than that and regular, up to a certain rate, then f is not ergodic. This covers H(aₙ) = H(n) + c for every c ≥ 1.
- **Corollary 1.2.** If aₙ lies between two powers of n, or between exp(n^α) and exp(n^β), then f is not ergodic.
- **Theorem D.** For δ = (√5 − 1)/2 there is a non-ergodic f with H(aₙ) = H(n) − δ + O(e^(−H(n))). So closeness in height of this order does not replace the regularity condition in Theorem B.

What this says about questions in the literature:

- Cui, Huang and Wang ([arXiv:2609.03610](https://arxiv.org/abs/2609.03610)), Question 2: is there an escaping f that is ergodic and dynamically non-recurrent? Yes, by Theorem B.
- The same paper, Question 1: what is the optimal escape speed for non-recurrence? Theorem A answers it for speeds that stay on one side of the threshold.
- Cui and Wang ([arXiv:2308.10565](https://arxiv.org/abs/2308.10565)), Remark 2.2: is there a slowly escaping f that is not ergodic? Yes, by Corollary 1.2.
- Bergweiler and Rempe ([arXiv:2507.11370](https://arxiv.org/abs/2507.11370)), Question 5.12: partly. Fast regular escape gives non-ergodic maps. Below that, ergodic and non-ergodic speeds interlace, so no threshold in the speed decides ergodicity.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the paper; run `latexmk -pdf escape-speed.tex` to build it |
| `lean/` | Lean 4: definitions, the main theorems as statements, and proofs of all of them ([what is proved](lean/README.md)) |

**An ergodic, non-recurrent map exists, and this is proved in Lean.** It answers Question 2 of Cui, Huang and Wang (`question_2` in `lean/Solutions/ExpEscape_Goal.lean`). Theorems A, B, C and D and Corollaries 1.1 and 1.2 are proved too, all with standard axioms only (`theorem_B` in `lean/Solutions/ExpEscape_TheoremB.lean` has the whole of Theorem B, except the existence of the maps, which is `exists_logRegular`). The Lean statements are those in `lean/Theorems/ExpEscape_Main.lean`. Theorem A includes the next term of the threshold, and it is proved for H and for the other heights that the paper allows. Theorems B, C and D and the corollaries are proved for H only.

These statements, except Theorem A for the other heights, are posted in a [Prove2Me mission](https://prove2.me/missions/Escape_speed_and_ergodicity_of_the_exponential_family). The proofs of [A(i)](https://prove2.me/theorems/f1e02ddc-40c3-598b-ac3e-e08d4b5c8a1d), [A(ii)](https://prove2.me/theorems/d7883d13-9115-5401-84b5-88a33581da1f), [B(i)](https://prove2.me/theorems/fdc1cbf3-ac1e-5417-b3f4-bfce8440eba7), [B(ii)](https://prove2.me/theorems/ac5577d3-9772-5946-9ec8-9a171914e545), [C](https://prove2.me/theorems/77533dcd-aa93-5aff-8e5c-3df51bab6a2d), Corollary 1.1 ([first part](https://prove2.me/theorems/356fdedf-cbe7-5b36-992d-17e6248e5294), [second part](https://prove2.me/theorems/7bb95920-cce1-58cf-8af3-329ba7a609ff)), [Corollary 1.2](https://prove2.me/theorems/9c503901-61f9-59ed-93fa-8888037adef3), [D](https://prove2.me/theorems/813e1266-5ba2-5859-a6de-db36735689e8) and [the answer to Question 2](https://prove2.me/theorems/9d92d8b5-3e0e-57eb-8a5b-a3a191601ef2) are accepted there. The existence part of Theorem B has another proof there, by the contributor quietlantern-001.

Theorems A, B, C and D, Corollaries 1.1 and 1.2 and Lemmas 5.3 and 5.4(ii) were proved in Lean after the paper came out, by arguments that differ from the paper's in part. These do not use Proposition 5.2 or the density of repelling periodic points. The proof of B(ii) also replaces the paper's random walk by a maximum principle for averages over windows, and the proofs of B(i) and C follow only the height modulo 1/N, where N is the denominator of δ (N = 1 for C). The proof of D uses the paper's labels, with a bound for the probability of leaving them in place of the paper's typical orbits. The proof of Corollary 1.1 changes the height as in the paper, but the new height only has to be Lipschitz, so p is not replaced by a smooth function first. With Lemma 5.4(i) they give a dichotomy, also proved in Lean: every escaping f is either ergodic, with almost every orbit dense, or non-recurrent, with ω(z) = P(f) ∪ {∞} for almost every z. Lemma 5.4(ii) is also [proved on Prove2Me](https://prove2.me/theorems/c11000dd-84e1-5331-9b45-ff5733218a69).

| In the paper | On Prove2Me |
|---|---|
| Theorem A(i), recurrent case | [recurrent_below](https://prove2.me/theorems/f1e02ddc-40c3-598b-ac3e-e08d4b5c8a1d) |
| Theorem A(ii), non-recurrent case | [nonrecurrent_above](https://prove2.me/theorems/d7883d13-9115-5401-84b5-88a33581da1f) |
| Theorem B(i), rational δ | [not_ergodic_of_rational](https://prove2.me/theorems/fdc1cbf3-ac1e-5417-b3f4-bfce8440eba7) |
| Theorem B(ii), irrational δ | [ergodic_of_irrational](https://prove2.me/theorems/ac5577d3-9772-5946-9ec8-9a171914e545) |
| Theorem B, existence | [exists_logRegular](https://prove2.me/theorems/3aa0850e-0971-5070-89da-2160bb11cb1e) |
| Theorem C | [not_ergodic_of_fast](https://prove2.me/theorems/77533dcd-aa93-5aff-8e5c-3df51bab6a2d) |
| Corollary 1.1, recurrent case | [recurrent_below_periodic](https://prove2.me/theorems/356fdedf-cbe7-5b36-992d-17e6248e5294) |
| Corollary 1.1, non-recurrent case | [nonrecurrent_above_periodic](https://prove2.me/theorems/7bb95920-cce1-58cf-8af3-329ba7a609ff) |
| Corollary 1.2 | [not_ergodic_of_iterated_exp](https://prove2.me/theorems/9c503901-61f9-59ed-93fa-8888037adef3) |
| Theorem D | [golden_example](https://prove2.me/theorems/813e1266-5ba2-5859-a6de-db36735689e8) |
| An ergodic, non-recurrent map exists | [ergodic_nonrecurrent_exists](https://prove2.me/theorems/9d92d8b5-3e0e-57eb-8a5b-a3a191601ef2) |

## Status

No human expert has checked the paper. It has been through several rounds of AI refereeing. The last four referees found no false theorem and no gap they could not fill, and each recommended a minor revision. Their corrections are in the text, but the last ones have not been read by a referee.

No earlier answers to these questions were found in the sources read. MathSciNet and zbMATH were not searched, and Rees (1986) and Bock (1996, 1998) were not available.

Corrections are welcome as issues.

## Authorship

The mathematics, the text and the Lean files were produced by Claude (Anthropic), in sessions directed by Carlo Perassi. The referees were Claude agents too, and they were not fully blind. The last section of the paper describes how it was written.

**Licence.** Apache-2.0 for this repository. The version of the paper on Hexagon is under CC BY 4.0. `lean/Solutions/ExpEscape_Koebe.lean` is a proof of Koebe's theorems by OpenAI, also Apache-2.0; its header says where it comes from and what was changed.
