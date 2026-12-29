# Proof of the Fallat–Xing Conjecture (SP-08)

This folder contains a Lean-verified proof of the whole Fallat–Xing conjecture, as one theorem with no hypotheses. The
conjecture asks how large the spread $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ can be among real symmetric
$`n\times n`$ matrices whose entries all lie in a fixed interval $`[a,1]`$, and predicts that the largest spread is
always achieved by a rank-two matrix whose entries are all either $`a`$ or $`1`$. It is listed as problem SP-08 in the
well-known GitHub repo [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA), where it is rated
challenging and of interest to the community.

We prove the entire conjecture. In fact, our proof shows a stronger result: we identify the exact maximum spread and every matrix achieving it, and we show that *every* such
matrix has rank two. Our proof is formalized in Lean, and for the two literature results that the proof relies on, we prove them here in Lean too to be self-contained.

## Main Result

**Setup.** Let $`\mathcal S_n[a,1]`$ be the set of real symmetric $`n\times n`$ matrices whose entries, the diagonal
included, all lie in $`[a,1]`$. Let $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ denote the spread of a matrix $`A`$.
For $`0\le k\le n`$, let $`S_{n,k}(a)`$ be the all-ones $`n\times n`$ matrix with its leading $`k\times k`$ principal
block replaced by $`a`$'s. Let $`Z_{n,k}(a)=n^2+(1-a)\bigl(2nk-(3+a)k^2\bigr)`$ so that
$`s(S_{n,k}(a))=\sqrt{Z_{n,k}(a)}`$. We call a size $`k`$ *best* if it maximizes $`Z_{n,k}(a)`$ over the integers
from $`0`$ to $`n`$.

**Theorem we proved.** Let $`-1\le a<1`$ and $`n\ge 2`$. For every best size $`k`$,
```math
\max_{A\in\mathcal S_n[a,1]}s(A)=s(S_{n,k}(a))=\sqrt{Z_{n,k}(a)}.
```
If $`-1<a<1`$, a matrix in $`\mathcal S_n[a,1]`$ attains this maximum if and only if it is a simultaneous row and
column permutation of $`S_{n,j}(a)`$ for some best size $`j`$. If $`a=-1`$, a matrix in $`\mathcal S_n[-1,1]`$ attains
it if and only if it equals $`DPS_{n,j}(-1)P^{\mathsf T}D`$ for a permutation matrix $`P`$, a diagonal matrix $`D`$ with
diagonal entries $`\pm1`$, and a best size $`j`$. Every maximizer has rank two. The best sizes are the integers nearest
to $`n/(3+a)`$, two of them if $`n/(3+a)`$ is a half-integer and one otherwise.

In particular, the Fallat–Xing conjecture holds for every $`n\ge 2`$ and every $`-1\le a<1`$.

**Notes:**
- In Lean, the conjecture is `sp08_full`, and the theorem is `sp08_minus_one` ($`a=-1`$), `sp08_negative`
  ($`-1<a\le 0`$) and `sp08_positive` ($`0<a<1`$); the description of the best sizes is `sp08_best_sizes`. All of
  it is proved in Lean.
- X. Zhan determined the maximum at $`a=-1`$ (SIAM J. Matrix Anal. Appl. 27 (2006)).
- The proof uses two results from the literature, and we prove both in Lean: Biborski's endpoint theorem (Linear
  Algebra Appl. 632 (2022), Theorem 5) and the Perron–Moment bound (N. Sahraneshinsamani, preprint, 2026, §4.1).

## How the proof is put together

The proof splits the range $`-1\le a<1`$ into five parts:

| Range of $`a`$ | How it is proved | Lean |
|---|---|---|
| $`a=-1`$ | Maximum: from the case $`-1<a\le 0`$. Maximizers: by checking their $`3\times 3`$ principal blocks | `SP08Full/MinusOne/` |
| $`-1<a\le 0`$ | Moment argument, for every $`n`$ (as in [`../sp08-negative/`](../sp08-negative/)) | `SP08Full/NegHalf/` |
| $`0<a\le 11/20`$ | Moment argument for $`n\ge 18`$; certificates for each $`n\le 17`$ | `SP08Full/LowerInterval.lean`; `Order*.lean` |
| $`11/20<a\le 43/50`$ | Far argument for $`n\ge 18`$; certificates for each $`n\le 17`$ | `SP08Full/UpperInterval.lean`, `MidTable.lean`; `Order*.lean` |
| $`43/50<a<1`$ | Far argument for $`n\ge 11`$; certificates for each $`n\le 10`$ (as in [`../sp08-tail/`](../sp08-tail/)) | `SP08Full/Tail*.lean` |

**The common start.** Let $`-1<a<1`$. By Biborski's endpoint theorem, every entry of a maximizer is $`a`$ or $`1`$.
Its two extreme eigenvectors $`\mathbf f`$ and $`\mathbf g`$ (for $`\lambda_{\max}`$ and $`\lambda_{\min}`$) decide
which: an entry is $`1`$ when $`f_if_j>g_ig_j`$ and $`a`$ when $`f_if_j<g_ig_j`$. What remains is to show that the
entries equal to $`a`$ form a single principal block of a best size. The table's arguments do this:
- **The moment argument** compares the maximizer with the Perron–Moment bound $`s(A)\le 2n/\sqrt{3+a}`$. The gap
  between this bound and the spread of the best candidate is so small that it controls the other eigenvalues and the
  trace, and this forces a single block.
- **The far argument** writes each sign class of $`\mathbf g`$ as an ordered word and shows, by two spectral tests,
  that every other pattern has a smaller spread than the best candidate. These tests use a table of
  bounds checked in exact rational arithmetic, with one table for each of the two ranges where it is used.
- **Certificates:** each remaining small order is settled on its own, by certificates checked in exact rational
  arithmetic.

**At $`a=-1`$** the maximum comes from comparing with the case $`a>-1`$ at nearby parameters. For the maximizers, an
eigenvalue count rules out eight of the sixteen possible $`3\times 3`$ principal blocks, and the other eight give the
block form of $`S_{n,k}(-1)`$ up to sign changes.

## Files
| File | Contents |
|---|---|
| `SP08Full/Defs.lean` | The definitions and the conjecture as SP-08 states it (`Target`) |
| `SP08Full/Full.lean` | The final theorem `sp08_full` |
| `SP08Full/BestSizes.lean` | The best sizes: `sp08_best_sizes` |
| `SP08Full/TailInputs.lean`, `SP08Full/NegHalf/Inputs.lean` | Biborski's endpoint theorem; the Perron–Moment bound |
| The other files in `SP08Full/` | The proof for each range of $`a`$, as in the table above |
| `LEAN_VERIFICATION.md` | The toolchain, how the statement matches SP-08, and the axiom report |
| `VERIFICATION.log` | The dated output of the verification |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.lean`). Please run:
```bash
./verify.sh
```
Expected output:
```
'sp08_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_minus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_best_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The build takes about 18 minutes on 10 CPU threads and peaks near 32 GB, so allow about 40 GB of memory (see
`VERIFICATION.log`).

## How the statement matches SP-08
| Lean | Meaning |
|---|---|
| `EntryInterval a A` | $`A`$ is in $`\mathcal S_n[a,1]`$: symmetric, with every entry, the diagonal included, in $`[a,1]`$ |
| `spread A` | $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ |
| `candidate n k a` | $`S_{n,k}(a)`$ |
| `candSq n k a` | $`Z_{n,k}(a)`$ |
| `IsBestSize n k a` | $`k`$ gives the largest $`Z_{n,k}(a)`$ among all block sizes $`0\le k\le n`$ |
| `FallatXingAt n a` | The conjecture exactly as SP-08 states it, at one order $`n`$ and one parameter $`a`$ |
| `Target` | `FallatXingAt n a` for every $`n\ge 2`$ and every $`a\in[-1,1)`$ |
| `ExactMinusOneFrom N`, `ExactNegFrom N`, `ExactPosFrom N` | The theorem of **Main Result**, for every order $`n\ge\max(N,2)`$, at $`a=-1`$, on $`-1<a\le 0`$ and on $`0<a<1`$ |

## Provenance
The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3. The Lean proof was then
restructured and shortened with Claude Opus 5.5. It is verified in Lean.
