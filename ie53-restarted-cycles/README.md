# Spectral support of a four-step restarted cycle (IE-53)

This folder contains a Lean-verified answer to IE-53 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA). IE-53 asks:

> For a nonsingular real symmetric $`A`$, set $`F(v)=(I-A)(I-\alpha(v)A)v`$, $`\alpha(v)=v^\top Av/\|Av\|_2^2`$. Can
> $`F(F(v))=\lambda v`$ with $`v\ne0`$, $`\lambda\ne0`$ occur when $`v`$ has components in three or four distinct
> eigenspaces of $`A`$? Characterize the attainable $`\lambda`$ for a given spectrum in those cases.

The question comes from He (*The worst-case root-convergence factor of GMRES(1)*, arXiv:2501.10248, §2.3).

**The answer is yes for both three and four components, and we characterize the attainable $`\lambda`$.**

## Main Result

**Theorem.** Let $`A`$ be nonsingular real symmetric. Call $`F(F(v))=\lambda v`$ with $`v\ne0`$ and $`\lambda\ne0`$ a
**cycle**, and let $`S`$ be the set of eigenvalues of $`A`$ in whose eigenspaces $`v`$ has a component.
1. **Existence.** Cycles with three and with four components occur. For $`A=\mathrm{diag}(1/6,3,6)`$ and $`v=(2,1,1)`$,
   $`F(F(v))=\tfrac{50}{77}v`$. For $`A=\mathrm{diag}(-11,-8,10,13)`$ and $`v=(8,7,4,4/3)`$, $`F(F(v))=\tfrac{729}{14}v`$.
2. **Characterization.** Given a set $`S`$ of eigenvalues of $`A`$ and $`\lambda\ne0`$, a cycle with these $`S`$ and
   $`\lambda`$ exists if and only if there are real $`\alpha,\beta`$ with

   ```math
   (1-a)^2(1-\alpha a)(1-\beta a)=\lambda\quad\text{for all }a\in S,
   ```

   and $`a(1-\alpha a)`$ takes both positive and negative values on $`S`$.
3. **Explicit values.** Every cycle has $`|S|\le4`$ and $`1\notin S`$. Write $`e_1,\dots,e_4`$ for the elementary
   symmetric functions of $`S`$.
   - If $`|S|=3`$, then

     ```math
     \lambda=\frac{(1-e_1+e_2-e_3)^2}{(1-e_1+e_2)^2-(e_1-2)e_3}.
     ```

   - If $`|S|=4`$, then $`2e_2-3e_1-e_3+4=0`$ and $`\lambda=1-e_4/(e_2-2e_1+3)`$.

   Both denominators are nonzero.

So for each set $`S`$ of three or four eigenvalues, at most one $`\lambda`$ is possible, given by these formulas, and
part 2 decides whether it is attained.

**Proof sketch.**
1. *Reduce to the eigenvalues.* Write $`v=\sum_{a\in S}w_a`$ with $`w_a`$ an eigenvector for $`a`$. Then $`F`$
   multiplies each $`w_a`$ by $`(1-a)(1-\alpha(v)a)`$, so $`v`$ is a cycle exactly when the equation in part 2 holds with
   $`\alpha=\alpha(v)`$ and $`\beta=\alpha(F(v))`$.
2. *The sign condition.* Since the $`w_a`$ are orthogonal, $`\alpha(v)`$ is the number $`\alpha`$ with
   $`\sum_a\|w_a\|^2\,a(1-\alpha a)=0`$. Positive weights $`\|w_a\|^2`$ can make this sum zero exactly when
   $`a(1-\alpha a)`$ takes both signs on $`S`$. Conversely, given $`\alpha,\beta`$ as in part 2, eigenvectors with such
   weights give a cycle, and $`\alpha(F(v))=\beta`$ then holds automatically.
3. *Explicit values.* The polynomial $`p(a)=(1-a)^2(1-\alpha a)(1-\beta a)-\lambda`$ has degree at most four, vanishes
   on $`S`$, and $`p(1)=-\lambda\ne0`$. So $`|S|\le4`$ and $`1\notin S`$. If $`|S|=4`$, $`S`$ is exactly the set of
   roots of $`p`$, and Vieta's formulas give $`\lambda`$. If $`|S|=3`$, the three equations $`p(a)=0`$ are linear in
   $`\alpha+\beta`$, $`\alpha\beta`$, and $`\lambda`$, and Cramer's rule gives $`\lambda`$.

## Files
| File | Contents |
|---|---|
| `IE53Proof/Defs.lean` | Definitions and the catalog's statement |
| `IE53Proof/Examples.lean` | The two examples (Theorem, part 1) |
| `IE53Proof/Projection.lean` | Eigenvector components, the balance equation, and the cycle criterion |
| `IE53Proof/Characterization.lean` | The characterization (Theorem, part 2) |
| `IE53Proof/Consequences.lean` | The explicit values (Theorem, part 3): at most four components, and $`\lambda`$ for three and four components |
| `IE53Proof/Final.lean` | The final theorem `ie53_answer` |
| `LEAN_VERIFICATION.md` | Verification details |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please
run:
```bash
./verify.sh
```
Expected output:
```
'ie53_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches IE-53
| Lean | Meaning |
|---|---|
| `alpha A v` | $`\alpha(v)=v^\top Av/\lVert Av\rVert_2^2`$ |
| `F A v` | $`F(v)=(I-A)(I-\alpha(v)A)v`$ |
| `SymmNonsing A` | $`A`$ is nonsingular real symmetric |
| `SupportedOn A v S` | $`v`$ has components in exactly the eigenspaces of the eigenvalues in $`S`$ |
| `CycleExists k` | $`F(F(v))=\lambda v`$ with $`v\ne0`$, $`\lambda\ne0`$ can occur when $`v`$ has components in $`k`$ distinct eigenspaces of $`A`$ |
| `Attainable S lam` | The condition in the Theorem, part 2, on $`S`$ and $`\lambda`$ |
| `Characterization` | The Theorem, part 2, for every $`A`$, $`S`$, and $`\lambda\ne0`$ |
| `AtMostFour` | At most four components, and none at the eigenvalue $`1`$ (Theorem, part 3) |
| `ThreeCondition` | The three-component formula (Theorem, part 3) |
| `FourCondition` | The four-component conditions (Theorem, part 3) |
| `Answer` | The Theorem, parts 1–3: the answer to IE-53 |
| `ie53_answer : Answer` | The final theorem |

## Provenance
The result and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3, and are
verified in Lean.
