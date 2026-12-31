# A counterexample to the five-square conjecture for permutation-invariant biquadratic forms (PF-09)

This folder contains a Lean-verified answer to PF-09 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA). PF-09 asks:

> Is every real biquadratic form in $`x,y\in\mathbb R^3`$ that is nonnegative everywhere and invariant under
> independent permutations of the $`x`$ and $`y`$ coordinates a sum of at most five squares $`(x^TB_jy)^2`$?

This is Conjecture 4.7 of Xu, Cui, and Qi (*Sum of Squares Decompositions for Structured Biquadratic Forms*,
arXiv:2512.02734). They prove that every such form is a sum of squares $`(x^TB_jy)^2`$, and conjecture that five
squares always suffice.

**The answer is no.** Throughout, $`\|\cdot\|`$ is the Euclidean norm and $`B_j`$ are real $`3\times3`$ matrices.

## Main Result

**Theorem.** The form

```math
f(x,y)=9\,\|x\|^2\|y\|^2-(x_1+x_2+x_3)^2\,(y_1+y_2+y_3)^2,\qquad x,y\in\mathbb R^3,
```

is nonnegative and invariant under independent permutations of the coordinates of $`x`$ and of $`y`$. It is a sum of
six squares $`(x^TB_jy)^2`$, but not of five.

**Proof sketch.** Rotate $`\mathbb R^3`$ so that the first axis points along $`(1,1,1)`$: write $`u=Qx`$ and
$`v=Qy`$, where $`Q`$ is the orthogonal matrix with rows $`(1,1,1)/\sqrt3`$, $`(1,-1,0)/\sqrt2`$, and
$`(1,1,-2)/\sqrt6`$. Then $`\|u\|=\|x\|`$ and $`u_1=(x_1+x_2+x_3)/\sqrt3`$, so

```math
f=9\bigl(\|u\|^2\|v\|^2-u_1^2v_1^2\bigr).
```

Each product $`u_iv_j`$ is a bilinear form $`x^TBy`$, so it is enough to work with the nine products $`u_iv_j`$.

*Six squares suffice.* Expanding $`\|u\|^2\|v\|^2`$ and cancelling $`u_1^2v_1^2`$,

```math
\tfrac19 f=u_1^2v_2^2+u_1^2v_3^2+u_2^2v_1^2+u_3^2v_1^2+(u_2^2+u_3^2)(v_2^2+v_3^2),
```

and the last product is a sum of two squares, $`(u_2v_2+u_3v_3)^2+(u_2v_3-u_3v_2)^2`$. This gives six squares. It also
shows that $`f\ge0`$.

*Five squares do not.* Writing $`f`$ as a sum of $`k`$ squares is the same as writing $`f=z^TGz`$, where $`z`$ is the
vector of the nine products $`u_iv_j`$ and $`G`$ is a positive semidefinite $`9\times9`$ matrix of rank at most
$`k`$. We show that every such $`G`$ has rank at least $`6`$, by comparing coefficients:

1. $`f`$ has no $`u_1^2v_1^2`$ term, so the row of $`G`$ for $`u_1v_1`$ is zero.
2. The four terms $`u_1^2v_2^2,\,u_1^2v_3^2,\,u_2^2v_1^2,\,u_3^2v_1^2`$ force the block of $`G`$ on
   $`u_1v_2,\,u_1v_3,\,u_2v_1,\,u_3v_1`$ to be $`9I_4`$. This block alone has rank $`4`$.
3. The rank of $`G`$ is $`4`$ plus the rank of what remains after this block (its Schur complement, a
   $`4\times4`$ matrix on the products $`u_iv_j`$ with $`i,j\ge2`$). The remaining coefficients of $`f`$, those of
   $`(u_2^2+u_3^2)(v_2^2+v_3^2)`$ and the missing mixed terms, leave no room for a Schur complement of rank at most
   $`1`$. So the rank of $`G`$ is at least $`4+2=6`$.

The Lean proof follows the same three steps. Instead of the matrix $`G`$, it works with the vectors in $`\mathbb R^5`$
formed by the values of five bilinear forms.

## Files
| File | Contents |
|---|---|
| `PF09Proof/Defs.lean` | Definitions and the catalog's statement `FiveSquares` |
| `PF09Proof/SixSquares.lean` | The form $`f`$: its coefficients, nonnegativity, invariance, and the six squares (written in rescaled coordinates, hence the factors $`\sqrt{54}`$, $`\sqrt{162}`$, and $`\sqrt{108}`$) |
| `PF09Proof/NotFive.lean` | $`f`$ is not a sum of five squares |
| `PF09Proof/Final.lean` | The final theorems: `pf09_fiveSquares_false` and `pf09_witness` |
| `LEAN_VERIFICATION.md` | The pinned toolchain, the comparison of the statement with the PF-09 entry, the reproduction log, and the axiom report |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please
run:
```bash
./verify.sh
```
Expected output:
```
'pf09_fiveSquares_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'pf09_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches PF-09
| Lean | Meaning |
|---|---|
| `biquad c x y` | The biquadratic form $`\sum_{i,j,k,l}c_{ijkl}\,x_ix_jy_ky_l`$. Every real biquadratic form can be written this way |
| `Nonneg P` | $`P(x,y)\ge 0`$ for all $`x,y`$ |
| `PermInvariant P` | $`P(x\circ\sigma,\,y\circ\tau)=P(x,y)`$ for all permutations $`\sigma,\tau`$ of the three coordinates, chosen independently |
| `SumOfSquares k P` | $`P`$ is a sum of at most $`k`$ squares $`(x^TB_jy)^2`$ (some $`B_j`$ may be zero) |
| `FiveSquares` | The PF-09 statement: every nonnegative, permutation-invariant biquadratic form is a sum of at most five squares |
| `fWit` | The form $`f`$ above |
| `pf09_fiveSquares_false : ¬ FiveSquares` | The answer to PF-09: **no** |
| `pf09_witness` | $`f`$ is a nonnegative, permutation-invariant biquadratic form that is a sum of six squares, but not of five |

## Provenance
The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3,
and are verified in Lean.
