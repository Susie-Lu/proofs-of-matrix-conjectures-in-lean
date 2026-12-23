# Proof of the RILU conjecture (IE-24) and the two-dimensional PMILU conjecture (IE-25) on every smooth planar domain

This folder contains a Lean-verified proof that two incomplete-factorization preconditioners give the optimal
condition number $`O(h^{-1})`$ for the cut-cell Neumann problem on every bounded connected smooth planar domain. The
relaxed ILU (RILU) preconditioner with $`r=ch^2`$ (Park et al., J. Comput. Phys. 356 (2018)) and the perturbed MILU
(PMILU) preconditioner with $`\varepsilon=ch^2`$ (Lee and Min, J. Comput. Phys. 433 (2021) 110189) were conjectured
to have this property. They are listed as problems
[IE-24](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-24/README.md) and
[IE-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-25/README.md)
in the GitHub repo OpenProblemsInNLA, where both are rated challenging and of interest to the community.

We prove both conjectures in two dimensions. In fact, our proof shows a stronger result: the bounds hold for **every**
fixed $`c>0`$, with the two ends of the spectrum bounded separately. The three-dimensional case of IE-25 is false; see
[`../ie25-3d-counterexample/`](../ie25-3d-counterexample/).

## Main Result

**Setup.** Let $`\Omega\subset\mathbb R^2`$ be a bounded connected domain with smooth boundary. For grid width $`h>0`$,
retain the points $`p\in\mathbb Z^2`$ whose closed control cell $`hp+[-h/2,h/2]^2`$ meets $`\Omega`$, ordered
lexicographically. Let $`w_{pq}`$ be the length of the shared face inside $`\Omega`$ divided by $`h`$, let $`A`$ be the
Purvis–Burkhalter Neumann matrix ($`A_{pp}=\sum_qw_{pq}`$, $`A_{pq}=-w_{pq}`$) and $`L`$ its strictly lower part. Let
the pivots $`e_p`$ be given by the RILU recurrence with parameter $`r`$, or by the PMILU recurrence with parameter
$`\varepsilon`$ (first pivot unperturbed), and let $`M=(L+E)E^{-1}(E+L^T)`$.

**Theorem we proved.** For every bounded connected smooth $`\Omega\subset\mathbb R^2`$ there is a constant $`P>0`$
such that for every $`c>0`$ there are $`U,H>0`$ with the following property. For every real $`0< h< H`$, RILU with
$`r=ch^2`$ and PMILU with $`\varepsilon=ch^2`$ have positive pivots, and

```math
h\,x^TAx\le U\,x^TMx\quad\text{for all }x,\qquad
x^TMx\le(1+cP)\,x^TAx\quad\text{for all }x\text{ with }x^TM\mathbf 1=0.
```

Hence $`\lambda_{\max}(M^{-1}A)\le U/h`$ and $`\lambda_{\min,+}(M^{-1}A)\ge(1+cP)^{-1}`$, so
$`\kappa_+(M^{-1}A)\le U(1+cP)/h`$.

In particular, the IE-24 conjecture and the two-dimensional IE-25 conjecture hold for every choice of $`c_\Omega`$,
with $`K_\Omega=U(1+c_\Omega P)`$ and $`h_\Omega=H`$; for example $`c_\Omega=1`$, which is the value Lee and Min
recommend in practice.

**Notes:**
- In Lean, the theorem is `bounds_for_parameter`, and the conjecture in the catalog's form is `planar_bounds`, the
  case $`c=1`$.
- Lean proves the two inequalities above. The step from them to the eigenvalue bounds is standard and is not in Lean
  (see [`LEAN_VERIFICATION.md`](LEAN_VERIFICATION.md)).

## How the proof is put together

- **The pivots stay positive.** Along the elimination order, each pivot $`e_p`$ stays at least the total weight
  $`\sum_{q>p}w_{pq}`$ of the links from $`p`$ to later points.
- **An identity for $`x^TMx`$.** It writes $`x^TMx`$ as a sum of local terms, one per row, plus a remainder. Both
  inequalities are proved from it. A comparison of the two schemes lets one argument cover both RILU and PMILU.
- **The bound $`x^TMx\le(1+cP)\,x^TAx`$** (the small end of the spectrum) is a discrete Poincaré inequality: on the
  cut-cell grid, the variation of $`x`$ is controlled by its energy $`x^TAx`$. It is proved directly on the grid, by
  adding up differences along grid lines.
- **The bound $`h\,x^TAx\le U\,x^TMx`$** (the large end) is proved piece by piece. Near each boundary point, the
  boundary either runs at an angle to both grid directions or runs nearly parallel to one of them. Each case has its
  own estimate, and finitely many pieces cover the domain.

| Part of the proof | Corresponding modules |
|---|---|
| Definitions | `Defs`, `GridOrder`, `Cells`, `Parts` |
| Positive pivots and the identity for $`x^TMx`$ | `Pivots`, `Quadratic`, `Lower`, `Comparison` |
| Geometry of a smooth boundary on the grid | `Cone`, `Slice`, `Grid`, `Inward` |
| The small end: discrete Poincaré inequality | `Lines`, `Interior`, `Collar`, `Account`, `PaidLinks`, `PaidPaths`, `Graph`, `Sharp` |
| The large end: splitting into local pieces | `Core`, `Run`, `Mass`, `Barrier`, `Cutoff`, `Localize`, `SignPatch` |
| The large end: boundary at an angle | `Two`, `Diagonal`, `Injection` |
| The large end: boundary nearly parallel to a grid line | `Transport`, `Point`, `Stencil`, `Rows`, `SumLayer`, `Grazing`, `Classify` |
| The main theorems | `Complete` |

## Files
| File | Contents |
|---|---|
| `IE24Planar/Defs.lean` | The definitions and the statement of the conjectures |
| `IE24Planar/Complete.lean` | The main theorems, `bounds_for_parameter` and `planar_bounds` |
| Other files in `IE24Planar/` | The rest of the proof (see the table above) |
| `IE24Planar/Axioms.lean` | Prints the axioms the two theorems use |
| `verify.sh` and the Lake files | Build the proof and print the axioms |
| `LEAN_VERIFICATION.md` | How the Lean statement matches IE-24 and IE-25, and the evidence the catalog asks for |
| `VERIFICATION.log` | The dated output of `./verify.sh` |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`).
Please run:
```bash
./verify.sh
```
Expected output:
```
'NLA.Statements.IE24Planar.bounds_for_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.IE24Planar.planar_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```
From a fresh copy the build took about 3 minutes on 20 cores, with no warnings (see `VERIFICATION.log`).

## Provenance
The proof was obtained through interaction between the author and GPT-6.3, and is verified in Lean.
