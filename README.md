# Lean-verified proofs of matrix conjectures

This repository contains proofs of open matrix conjectures, verified in Lean.

| Conjecture | What is proved here | Folder | Proof accepted in [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA) |
|---|---|---|---|
| Fallat–Xing (SP-08), for every $`a\in[-1,1)`$ | Proved the whole conjecture | [`sp08-full/`](sp08-full/) | Combination of [Issue #449](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/449) and [PR #462](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/462) |
| Fallat–Xing (SP-08), for $`-1< a\le 0`$ | Proved the conjecture for $`-1< a\le 0`$ | [`sp08-negative/`](sp08-negative/) | [Issue #449](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/449) |
| Fallat–Xing (SP-08), for $`43/50 < a < 1`$ | Proved the conjecture for $`43/50 < a < 1`$ | [`sp08-tail/`](sp08-tail/) | [PR #462](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/462) |
| RILU conditioning for the Neumann problem on smooth planar domains (IE-24) | Proved the whole conjecture | [`ie24-smooth-domains/`](ie24-smooth-domains/) | [Issue #476](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/476) |
| Perturbed MILU conditioning for Neumann problems in two and three dimensions (IE-25) | Disproved: it fails for the unit ball in three dimensions | [`ie25-3d-counterexample/`](ie25-3d-counterexample/) | [Issue #476](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/476) |
| Critical exponent of GDN matrices (MF-15), for $`n=6`$ | Proved the conjecture for $`n=6`$: $`\mathrm{CE}_6\le 8`$, so $`\mathrm{CE}_6=8`$ with Colbrook's lower bound | [`mf15-ce6/`](mf15-ce6/) | [PR #487](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/487) |
| Five-square conjecture for permutation-invariant biquadratic forms (PF-09) | Disproved: the form $`9\lVert x\rVert^2\lVert y\rVert^2-(x_1+x_2+x_3)^2(y_1+y_2+y_3)^2`$ is a sum of six squares $`(x^TB_jy)^2`$ but not of five | [`pf09-counterexample/`](pf09-counterexample/) | [PR #517](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/517) |
| PSD rank of the subset-intersection matrices (PF-01), for $`n=8`$ | Proved $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$ for every $`n\ge 8`$. This is tight at $`n=8`$, i.e. $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$ | [`pf01-n8/`](pf01-n8/) | [PR #547](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/547) |
| Spectral support of a four-step restarted cycle (IE-53) | Proved: cycles with three and with four components exist, and the attainable $`\lambda`$ are characterized | [`ie53-restarted-cycles/`](ie53-restarted-cycles/) | |
| Three positive definite factors against every grouped order in dimension two (MI-41) | Answered yes: the word $`CBCBA^2`$ in three explicit positive definite $`2\times2`$ matrices has a larger spectral norm than every grouped product $`X^2Y^2Z^2`$ | [`mi41-counterexample/`](mi41-counterexample/) | |

## Proof of the Fallat–Xing conjecture for −1 < a ≤ 0

The Fallat–Xing conjecture asks how large the spread $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ can be among real
symmetric $`n\times n`$ matrices whose entries all lie in a fixed interval $`[a,1]`$, and predicts that the largest
spread is always achieved by a rank-two matrix whose entries are all either $`a`$ or $`1`$. It is listed as problem SP-08 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA), where it is rated challenging and of interest
to the community.

Let $`\mathcal S_n[a,1]`$ be those matrices, let $`S_{n,k}(a)`$ be the all-ones $`n\times n`$ matrix with its
leading $`k\times k`$ principal block replaced by $`a`$'s, and let
$`Z_{n,k}(a)=n^2+(1-a)\bigl(2nk-(3+a)k^2\bigr)`$.

**Theorem we proved.** Consider any $`-1< a\le 0`$ and $`n\ge 2`$. Let $`k`$ be any block size maximizing
$`Z_{n,k}(a)`$ over $`0\le k\le n`$; these are the integers nearest $`n/(3+a)`$, so there is one such $`k`$, or two
tied ones when $`n/(3+a)`$ is a half-integer, and both then give the same spread. Then:
1. **Maximum spread:** The maximum spread among all matrices in $`\mathcal S_n[a,1]`$ is $`\sqrt{Z_{n,k}(a)}`$.
2. **Maximizers:** A matrix achieves the maximum spread if and only if it is a simultaneous row–column permutation of
   $`S_{n,k}(a)`$. When $`n/(3+a)`$ is a half-integer, the maximizers are the permutations of $`S_{n,k}(a)`$ for both
   values of $`k`$.
3. **Rank 2:** Every maximizer has rank two.

The details are in [`sp08-negative/README.md`](sp08-negative/README.md), and the write-up is
[`sp08-negative/paper/sp08_negative.pdf`](sp08-negative/paper/sp08_negative.pdf).

## Proof of the Fallat–Xing conjecture for 43/50 < a < 1

We prove the conjecture for every real $`a`$ with $`43/50 < a < 1`$ and every order $`n\ge 2`$. Combining this result with our above proof for $`-1 < a \le 0`$ and the literature recorded in [SP-08 entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/eigenvalues-and-inverse-problems/SP-08/README.md) solves the entire SP-08 conjecture.

The details are in [`sp08-tail/README.md`](sp08-tail/README.md).

## Proof of the full Fallat–Xing conjecture, for every −1 ≤ a < 1

We prove the entire conjecture, as one Lean theorem with no hypotheses. In fact, our proof shows a stronger result:
we identify the exact maximum spread and every matrix achieving it, and we show that *every* such matrix has rank two.
The proof combines the two proofs above into one: the main argument of each is extended to the range $`0<a\le 43/50`$
between them, with the small orders checked one by one, and a new argument handles the endpoint $`a=-1`$.

The details are in [`sp08-full/README.md`](sp08-full/README.md).

## Proof of IE-24: RILU conditioning for the Neumann problem on smooth planar domains

We prove the [IE-24](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/2276c87c04c85b6ecf18a35b2acc8a8a99266e57/linear-systems-and-elimination/IE-24/README.md) conjecture on every smooth planar domain. Note that the same proof shows that the two-dimensional case of IE-25 holds. The details are in [`ie24-smooth-domains/README.md`](ie24-smooth-domains/README.md).

## Counterexample to IE-25: perturbed MILU conditioning for Neumann problems in two and three dimensions

We show that the [IE-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/2276c87c04c85b6ecf18a35b2acc8a8a99266e57/linear-systems-and-elimination/IE-25/README.md) conjecture is false: it fails for the unit ball in three dimensions. The details are in [`ie25-3d-counterexample/README.md`](ie25-3d-counterexample/README.md).

## Proof that the critical exponent for 6 × 6 GDN matrices is 8

[MF-15](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/matrix-functions-and-stability/MF-15/README.md)
asks, following Han, Johnson and Paparella, whether the critical exponent $`\mathrm{CE}_n`$ of generalized doubly
nonnegative (GDN) $`n\times n`$ matrices equals $`2(n-2)`$. Here $`\mathrm{CE}_n`$ is the smallest $`c`$ such that $`A^t`$ is entrywise
nonnegative for every such $`A`$ and every real $`t>c`$. We prove $`\mathrm{CE}_6\le 8`$; together with Colbrook's
lower bound, this gives $`\mathrm{CE}_6=8`$, so the answer is yes for $`n=6`$. The details are in
[`mf15-ce6/README.md`](mf15-ce6/README.md).

## Counterexample to PF-09: the five-square conjecture for permutation-invariant biquadratic forms

We show that the [PF-09](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/PF-09/README.md)
conjecture is false: the form $`9\|x\|^2\|y\|^2-(x_1+x_2+x_3)^2(y_1+y_2+y_3)^2`$ is a counterexample. The details are
in [`pf09-counterexample/README.md`](pf09-counterexample/README.md).

## Proof that the PSD rank of the order-eight subset-intersection matrix is 5

We prove that the real PSD rank of the subset-intersection matrix $`M^{(n)}`$ in [PF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/PF-01/README.md)
is at least $`5`$ for every $`n\ge 8`$. Combined with Colbrook's upper bound, this implies
$`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$. The details are in [`pf01-n8/README.md`](pf01-n8/README.md).

## Proof of IE-53: spectral support of a four-step restarted cycle

We answer both parts of the [IE-53](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-53/README.md)
question: cycles $`F(F(v))=\lambda v`$ with components in three and in four eigenspaces exist, and the attainable
$`\lambda`$ are characterized. The details are in [`ie53-restarted-cycles/README.md`](ie53-restarted-cycles/README.md).

## Answer to MI-41: three positive definite factors can beat every grouped order in dimension two

We answer the [MI-41](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-41/README.md)
question: for three explicit positive definite $`2\times2`$ matrices $`A,B,C`$, the word $`CBCBA^2`$ has a larger
spectral norm than each of the six grouped products $`X^2Y^2Z^2`$. The details are in
[`mi41-counterexample/README.md`](mi41-counterexample/README.md).
