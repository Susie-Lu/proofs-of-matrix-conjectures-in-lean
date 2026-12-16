# Proof of the Fallat–Xing Conjecture (SP-08) for every a ∈ (−1, 0] and every n ≥ 2

This folder contains a Lean-verified proof of the Fallat–Xing conjecture for $`-1< a\le 0`$. The
conjecture asks how large the spread $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ can be among real symmetric
$`n\times n`$ matrices whose entries all lie in a fixed interval $`[a,1]`$, and predicts that the largest spread is
always achieved by a rank-two matrix whose entries are all either $`a`$ or $`1`$. It is listed as problem SP-08 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA), where it is rated challenging and of interest to
the community.

We prove the conjecture for every $`a\in(-1,0]`$ and every order $`n\ge 2`$. We actually prove a stronger result than the
original conjecture for this range: we identify the exact maximum spread and every matrix achieving it, and we show
that *every* such matrix has rank two.

This is the range that was missing at large order: for $`n\ge 21`$, previous work had reached $`a< 0`$ only in a
vanishingly narrow strip beside $`a=-1`$. By combining our result with the literature (which covers all $`a`$ for
$`n\le 20`$, and $`0< a\le 43/50`$ for $`n\ge 21`$), only the case of $`43/50< a< 1`$ and $`n\ge 21`$ would remain
open for the Fallat–Xing conjecture.

## Main Result

**Setup.** Let $`\mathcal S_n[a,1]`$ be the set of real symmetric $`n\times n`$ matrices whose entries, the diagonal
included, all lie in $`[a,1]`$. Let $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ denote the spread of a matrix $`A`$.
For $`0\le k\le n`$, let $`S_{n,k}(a)`$ be the all-ones $`n\times n`$ matrix with its leading $`k\times k`$ principal
block replaced by $`a`$'s. Let $`Z_{n,k}(a)=n^2+(1-a)\bigl(2nk-(3+a)k^2\bigr)`$ so that
$`s(S_{n,k}(a))=\sqrt{Z_{n,k}(a)}`$.

**Theorem we proved.** Consider any $`-1< a\le 0`$ and $`n\ge 2`$. Let $`k`$ be any block size maximizing
$`Z_{n,k}(a)`$ over $`0\le k\le n`$; these are the integers nearest $`n/(3+a)`$, so there is one such $`k`$, or two
tied ones when $`n/(3+a)`$ is a half-integer, and both then give the same spread. Then:
1. **Maximum spread:** The maximum spread among all matrices in $`\mathcal S_n[a,1]`$ is $`\sqrt{Z_{n,k}(a)}`$.
2. **Maximizers:** A matrix achieves the maximum spread if and only if it is a simultaneous row–column permutation of
   $`S_{n,k}(a)`$. When $`n/(3+a)`$ is a half-integer, the maximizers are the permutations of $`S_{n,k}(a)`$ for both
   values of $`k`$.
3. **Rank 2:** Every maximizer has rank two.

**Notes:**
- The above theorem corresponds to `sp08_negative : ExactNegFrom 2`, in `SP08Proof/Final.lean`.
- It is stronger than the original Fallat–Xing conjecture, as stated in SP-08, for $`-1< a\le 0`$. So we put the original statement as `sp08_negative_fallatXing` in the Lean file, which follows as a corollary of `sp08_negative : ExactNegFrom 2`.
- Our proof of the theorem relies on two results from the literature: Biborski's endpoint theorem (Linear Algebra Appl. 632 (2022), Theorem 5) and the Perron–Moment bound $`s(A)\le 2n/\sqrt{3+a}`$ for $`-1\le a\le(\sqrt{17}-3)/2`$ (N. Sahraneshinsamani, Dec 2026, §4.1; OpenProblemsInNLA # 420). We provide Lean proofs of these two literature results too, in `SP08Proof/Inputs.lean`.

## Files
| File | Contents |
|---|---|
| `SP08Proof/Statement.lean` | Definitions and statements |
| `SP08Proof/Proof.lean` | The proof of the theorem |
| `SP08Proof/Inputs.lean` | Proofs of two results from the literature that our proof uses |
| `SP08Proof/Final.lean` | The final theorems we proved: `sp08_negative` and `sp08_negative_fallatXing` |
| `LEAN_VERIFICATION.md` | Verification details |
| `paper/sp08_negative.pdf` | The written proof |

`LEAN_VERIFICATION.md` contains the pinned toolchain, the comparison of the statement with the SP-08 entry, reproduction log, axiom report, and formalized scope.

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please run:
```bash
./verify.sh
```
Expected output:
```
'sp08_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_negative_fallatXing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches SP-08
| Lean | Meaning |
|---|---|
| `EntryInterval a A` | $`A`$ is in $`\mathcal S_n[a,1]`$: symmetric, with every entry, the diagonal included, in $`[a,1]`$ |
| `spread A` | $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ |
| `candidate n k a` | $`S_{n,k}(a)`$ |
| `candSq n k a` | $`Z_{n,k}(a)`$ |
| `IsBestSize n k a` | $`k`$ gives the largest $`Z_{n,k}(a)`$ among all block sizes $`0\le k\le n`$ |
| `ExactNegFrom N` | The theorem in **Main Result**, for every order $`n\ge\max(N,2)`$ |
| `FallatXingAt n a` | The conjecture exactly as SP-08 states it, at one order $`n`$ and one parameter $`a`$ |

## Provenance
The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.
