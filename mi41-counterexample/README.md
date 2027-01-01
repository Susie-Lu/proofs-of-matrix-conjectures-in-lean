# Three positive definite factors can beat every grouped order in dimension two (MI-41)

This folder contains a Lean-verified answer to MI-41 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA). MI-41 asks:

> Do real symmetric or complex Hermitian positive definite $`2\times2`$ matrices $`A_1,A_2,A_3`$, an integer
> $`d\ge2`$, and a word with $`d`$ copies of each exist whose spectral norm exceeds
> $`\max_{\pi\in S_3}\|A_{\pi(1)}^dA_{\pi(2)}^dA_{\pi(3)}^d\|_2`$?

This is open question 2 in §8 of Lavault (*Exact Classification, Unitarily Invariant Norms, Multi-Matrix Breakdown,
and Extremal Ratios for Matrix Product Rearrangements*, Hexagon 2612.05301v1). There, such words are shown to exist in
every dimension $`n\ge3`$. With two factors in dimension two, no word beats the grouped order (Alaifari, Cheng, Pierce,
and Steinerberger for real symmetric factors; Lavault, §4, for complex Hermitian ones).

**The answer is yes.** Throughout, $`\|\cdot\|_2`$ is the spectral norm.

## Main Result

**Theorem.** Let

```math
A=\begin{pmatrix}4&2+2i\\2-2i&4\end{pmatrix},\qquad
B=\begin{pmatrix}25&-4-i\\-4+i&24\end{pmatrix},\qquad
C=\begin{pmatrix}22&-1-i\\-1+i&25\end{pmatrix}.
```

These are Hermitian and positive definite, and the word $`CBCBA^2`$, with two copies of each factor, satisfies

```math
\|CBCBA^2\|_2>\|X^2Y^2Z^2\|_2\qquad\text{for all six orders }\{X,Y,Z\}=\{A,B,C\}.
```

**Proof sketch.**
1. *Positive definite.* Each matrix has a positive $`(1,1)`$ entry and a positive determinant: $`8`$, $`583`$, and
   $`548`$.
2. *All words have the same $`|\det|`$.* The determinant is multiplicative, so every word with two copies of each
   factor has determinant $`\det(A)^2\det(B)^2\det(C)^2`$.
3. *For $`2\times2`$ matrices with the same $`|\det|`$, the spectral norm grows with the Frobenius norm.* The eigenvalues
   $`\lambda_1\ge\lambda_2`$ of $`M^*M`$ have sum $`F=\|M\|_F^2`$ and product $`D^2=|\det M|^2`$. So
   $`\|M\|_2^2=\bigl(F+\sqrt{F^2-4D^2}\bigr)/2`$, which is increasing in $`F`$.
4. *Comparison.* All entries are Gaussian integers, and exact integer arithmetic gives
   $`\|CBCBA^2\|_F^2>\|X^2Y^2Z^2\|_F^2`$ for each of the six grouped products.

The spectral norm of the word exceeds that of the best grouped order ($`A^2C^2B^2`$ and $`B^2C^2A^2`$) by a factor of
about $`1.00028`$.

The Lean proof compares spectral norms directly, without step 3:
- a test vector $`v=(-70,\,-48+53i)`$ shows $`\|CBCBA^2\|_2^2>t`$ for the integer $`t=111438958654820`$;
- for each grouped product $`G`$, the $`2\times2`$ Hermitian matrix $`tI-G^*G`$ is positive semidefinite, so
  $`\|G\|_2^2\le t`$.

## Files
| File | Contents |
|---|---|
| `MI41Proof/Defs.lean` | Definitions and the catalog's question: `specNorm`, `wordProd`, `groupedProd`, `NoWordBeatsGrouping`, `CounterexampleExists` |
| `MI41Proof/Norms.lean` | Bounds for the spectral norm of a $`2\times2`$ complex matrix: an upper bound from a positive semidefiniteness certificate, a lower bound from a test vector, and positive definiteness of $`2\times2`$ Hermitian matrices |
| `MI41Proof/Certificate.lean` | The matrices, the word, the exact products, and the seven norm bounds |
| `MI41Proof/Final.lean` | The final theorems: `mi41_counterexample`, `mi41_answer`, and `mi41_witness` |
| `LEAN_VERIFICATION.md` | The pinned toolchain, the comparison of the statement with the MI-41 entry, the reproduction log, and the axiom report |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please
run:
```bash
./verify.sh
```
Expected output:
```
'mi41_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'mi41_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'mi41_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches MI-41
| Lean | Meaning |
|---|---|
| `A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`, `(A i).PosDef` | Three complex Hermitian positive definite $`2\times2`$ matrices (`PosDef` includes Hermitian) |
| `w : List (Fin 3)`, `∀ i, w.count i = d` | A word with $`d`$ copies of each factor, in any order |
| `wordProd A w` | The product of the word |
| `groupedProd A d π` | The grouped product $`A_{\pi(0)}^dA_{\pi(1)}^dA_{\pi(2)}^d`$ |
| `specNorm M` | The spectral norm: the operator norm of $`M`$ on $`\mathbb C^2`$ with the Euclidean norm (equal to Mathlib's $`\ell^2`$ operator norm) |
| `CounterexampleExists` | The MI-41 question: positive definite factors, some $`d\ge2`$, and a word with $`d`$ copies of each whose spectral norm is larger than that of every grouped product, i.e. exceeds the maximum over the six orders |
| `NoWordBeatsGrouping d` | The opposite answer for one $`d`$: every word is bounded by some grouped product |
| `mi41_counterexample : CounterexampleExists` | The answer to MI-41: **yes** |
| `mi41_answer : ¬ ∀ d, 2 ≤ d → NoWordBeatsGrouping d` | The same answer, stated as a negation |
| `mi41_witness` | The explicit example above: $`A`$, $`B`$, $`C`$, and the word $`CBCBA^2`$ |

## Provenance
The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5, and are
verified in Lean.
