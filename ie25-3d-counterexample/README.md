# A counterexample to the three-dimensional PMILU conjecture (IE-25)

This folder contains a Lean-verified counterexample to the three-dimensional case of a conjecture of Lee and Min
(J. Comput. Phys. 433 (2021) 110189). They conjectured that their perturbed MILU (PMILU) preconditioner, with
$`\varepsilon=ch^2`$, gives the condition number $`\kappa_+(M^{-1}A)=O(h^{-1})`$ for the cut-cell Neumann problem on
every bounded connected smooth domain in two and three dimensions. The conjecture is listed as problem
[IE-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-25/README.md) in
the GitHub repo OpenProblemsInNLA, where it is rated challenging and of interest to the community.

We show that it fails on the unit ball in $`\mathbb R^3`$, for every $`c>0`$: the condition number grows at least like
$`h^{-11/10}`$. The two-dimensional case holds; see [`../ie24-smooth-domains/`](../ie24-smooth-domains/).

## Main Result

**Setup.** Let $`\Omega`$ be the open unit ball in $`\mathbb R^3`$. For grid width $`h>0`$, retain the points
$`p\in\mathbb Z^3`$ whose closed cube $`hp+[-h/2,h/2]^3`$ meets $`\Omega`$, ordered lexicographically. Let $`w_{pq}`$
be the area of the shared face inside $`\Omega`$ divided by $`h^2`$, let $`A`$ be the Purvis–Burkhalter Neumann matrix
($`A_{pp}=\sum_qw_{pq}`$, $`A_{pq}=-w_{pq}`$) and $`L`$ its strictly lower part. Let the pivots be given by the PMILU
recurrence with parameter $`\varepsilon`$ (first pivot unperturbed), and let $`M=(L+E)E^{-1}(E+L^T)`$. Write
$`A[x]=x^TAx`$ and $`M[x]=x^TMx`$.

**Theorem we proved.** For every $`c>0`$ there are $`C,h_0>0`$ such that for every real $`0< h< h_0`$, with the PMILU
pivots for $`\varepsilon=ch^2`$, there are vectors $`x`$ and $`y`$, with $`y`$ $`M`$-orthogonal to $`\ker A`$,
$`M[x]>0`$, and $`A[y]>0`$, such that

```math
C\,M[x]\,A[y]\ \le\ h^{11/10}\,A[x]\,M[y].
```

When the pivots are positive, this says that the Rayleigh quotient $`A[x]/M[x]`$ is at least $`C\,h^{-11/10}`$ times
$`A[y]/M[y]`$. So $`\kappa_+(M^{-1}A)\ge C\,h^{-11/10}`$.

In particular, the IE-25 conjecture fails for the ball: since $`h\,\kappa_+(M^{-1}A)\ge C\,h^{-1/10}\to\infty`$ as
$`h\to0`$, there are no $`c,K,h_0>0`$ such that for all $`0< h< h_0`$ the pivots are positive and
$`\kappa_+(M^{-1}A)\le K/h`$.

**Notes:**
- In Lean, the theorem is `ball_growth`, and the refutation of the conjecture in the catalog's form is
  `conj_ball_false`.
- Two standard facts are not in Lean: that the unit ball is a smooth domain, and that Lean's quadratic-form statement
  of the conjecture is the same as $`\kappa_+(M^{-1}A)\le K/h`$ for positive pivots (see
  [`LEAN_VERIFICATION.md`](LEAN_VERIFICATION.md)).

## How the proof is put together

To show $`\kappa_+(M^{-1}A)\ge C\,h^{-11/10}`$, we find a vector $`y`$ on which $`M`$ and $`A`$ agree, and a vector
$`x`$ on which $`M`$ is much smaller than $`A`$.

- **The vector $`y`$.** It is built from the first column of $`A`$. It is $`M`$-orthogonal to $`\ker A`$ and has
  $`M[y]=A[y]`$, so the small end of the spectrum is at most $`1`$.
- **The vector $`x`$.** It is concentrated in a thin layer of the ball near the points where the boundary is tangent
  to the direction $`(1,1,1)`$, and it oscillates along that layer. For this $`x`$, $`M[x]\le C^{-1}h^{11/10}A[x]`$, so
  the large end of the spectrum is at least $`C\,h^{-11/10}`$.
- **Why $`M[x]`$ is so small.** The proof splits $`M[x]`$ into five costs and bounds each by a constant times
  $`h^{11/10}A[x]`$. All scales are powers of $`t=h^{1/20}`$. Most of the work goes into the cost that depends on the
  pivots near the tangency points. It needs bounds on the pivots there, on both the inflow and the outflow side of
  the layer.

| Part of the proof | Corresponding modules |
|---|---|
| Definitions and the split into costs | `Defs`, `Parts` |
| Positive pivots and the vector $`y`$ | `Graph`, `Pivots3`, `Quadratic3`, `Kernel` |
| Bounds on the mass, edge, and drift costs | `TrialCosts`, `Edge`, `ResRow`, `DriftCost`, `Carrier` |
| Geometry of the ball near the tangency points | `FaceGeom`, `Cap`, `CapCount`, `FullCube`, `Cone`, `Flux`, `Margin`, `Faces` |
| Bounds on the pivots, inflow and outflow sides | `SurCost`, `BackExp`, `Transfer`, `Damping`, `Cutoff`, `LossBounds`, `Stencil`, `Incoming`, `MassLoss`, `Inflow`, `Outflow` |
| Applying the cost bounds to the ball | `Collect`, `TrialJoin` |
| The amplitude of $`x`$ | `AmpExp`, `AmpGeom`, `AmpStep`, `AmpCut`, `AmpMul`, `AmpTrial` |
| Counting lattice points in the layer | `CountLower`, `CountBase`, `CountUpper` |
| The main theorems | `Growth`, `Refute` |

## Files
| File | Contents |
|---|---|
| `IE25ThreeD/Defs.lean` | The definitions and the statement of the conjecture for the ball |
| `IE25ThreeD/Growth.lean` | The main theorem, `ball_growth` |
| `IE25ThreeD/Refute.lean` | The refutation of the conjecture, `conj_ball_false` |
| Other files in `IE25ThreeD/` | The rest of the proof (see the table above) |
| `IE25ThreeD/Axioms.lean` | Prints the axioms the two theorems use |
| `verify.sh` and the Lake files | Build the proof and print the axioms |
| `LEAN_VERIFICATION.md` | How the Lean statement matches IE-25, and the evidence the catalog asks for |
| `VERIFICATION.log` | The dated output of `./verify.sh` |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`).
Please run:
```bash
./verify.sh
```
Expected output:
```
'NLA.Statements.IE25ThreeD.ball_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.IE25ThreeD.conj_ball_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```
From a fresh copy the build took about 2 minutes on 20 cores, with no warnings (see `VERIFICATION.log`).

## Provenance
The proof was obtained through interaction between the author and GPT-6.3, and is verified in Lean.
