# Lean-verified proofs of matrix conjectures

This repository contains proofs of open matrix conjectures, verified in Lean.

| Conjecture | What is proved here | Folder | Proof accepted in [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA) |
|---|---|---|---|
| Fallat–Xing (SP-08), for every $`a\in[-1,1)`$ | Proved the whole conjecture | [`sp08-full/`](sp08-full/) | Combination of [Issue #449](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/449) and [PR #462](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/462) |
| Fallat–Xing (SP-08), for $`-1< a\le 0`$ | Proved the conjecture for $`-1< a\le 0`$ | [`sp08-negative/`](sp08-negative/) | [Issue #449](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/449) |
| Fallat–Xing (SP-08), for $`43/50 < a < 1`$ | Proved the conjecture for $`43/50 < a < 1`$ | [`sp08-tail/`](sp08-tail/) | [PR #462](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/462) |
| RILU conditioning for the Neumann problem on smooth planar domains (IE-24) | Proved the whole conjecture | [`ie24-smooth-domains/`](ie24-smooth-domains/) | [PR #477](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/477) |
| Perturbed MILU conditioning for Neumann problems in two and three dimensions (IE-25) | Disproved: it fails for the unit ball in three dimensions | [`ie25-3d-counterexample/`](ie25-3d-counterexample/) | [PR #477](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/477) |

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
