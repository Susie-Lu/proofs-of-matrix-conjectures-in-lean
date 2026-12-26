# Proof that the critical exponent for 6 × 6 GDN matrices is 8 (MF-15, order six)

This folder contains a Lean-verified proof that $`\mathrm{CE}_6\le 8`$. Together with Colbrook's lower bound
$`\mathrm{CE}_n\ge 2n-4`$, this gives $`\mathrm{CE}_6=8`$ and settles the order-six case of Han–Johnson–Paparella's
Question 4.7. The problem is listed as MF-15 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA).

A real $`n\times n`$ matrix $`A`$ is **generalized doubly nonnegative** (GDN) if it is entrywise nonnegative and
diagonalizable with only nonnegative real eigenvalues. The MF-15 entry writes $`\mathcal G_n`$ for the GDN matrices of
order $`n`$. For $`A=S\,\mathrm{diag}(\lambda_1,\dots,\lambda_n)\,S^{-1}`$
and real $`t>0`$, the conventional power is $`A^t=S\,\mathrm{diag}(\lambda_1^t,\dots,\lambda_n^t)\,S^{-1}`$, with
$`0^t=0`$. The **critical exponent** $`\mathrm{CE}_n`$ is the infimum of the $`c\ge 0`$ such that $`A^t`$ is entrywise
nonnegative for every GDN matrix $`A`$ of order $`n`$ and every real $`t>c`$. Han, Johnson, and Paparella asked whether
$`\mathrm{CE}_n=2(n-2)`$ for every $`n\ge 3`$.

Before this work:
- **Orders three to five** were settled:
  - $`\mathrm{CE}_3=2`$ (Han–Johnson–Paparella);
  - $`\mathrm{CE}_4=4`$ (Colbrook's lower bound with the published upper bound);
  - $`\mathrm{CE}_5=6`$ (Ye, recorded in the MF-15 entry in December 2026).
- **Order six:**
  - the reducible case has sharp exponent 7 (Ye);
  - for the full class, the best upper bound was $`\mathrm{CE}_6\le 12`$ (Han–Johnson–Paparella, Theorem 3.3);
  - Colbrook's lower bound gave $`\mathrm{CE}_6\ge 8`$.

## Main Result

**Theorem we proved.** Every real $`6\times 6`$ GDN matrix $`A`$ has $`A^t`$ entrywise nonnegative for every real
$`t>8`$. That is, $`\mathrm{CE}_6\le 8`$.

**Corollary.** By combining with Colbrook's Theorem 1, we obtain $`\mathrm{CE}_6=8`$.

## Files
| File | Contents |
|---|---|
| `MF15Proof/Defs.lean` | Definitions and statements |
| `MF15Proof/Spectrum.lean` … `MF15Proof/Conclusion.lean` | The proof: these are the modules imported in sequence |
| `MF15Proof/StatementFacts.lean` | Facts about the definitions: the power does not depend on the diagonalization, and admissible thresholds bound `CE` |
| `MF15Proof/Final.lean` | The final theorems we proved: `mf15_ce6_le_eight` and `mf15_CE6_le_eight` |
| `LEAN_VERIFICATION.md` | Verification details |

`LEAN_VERIFICATION.md` contains the pinned toolchain, the comparison of the statement with the MF-15 entry, the
reproduction log, the axiom report, and the formalized scope.

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please
run:
```bash
./verify.sh
```
Expected output:
```
'mf15_ce6_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'mf15_CE6_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches MF-15
The definitions are in `MF15Proof/Defs.lean` (namespace `NLA.Statements.MF15`). In Lean, `lam` is
$`\lambda=(\lambda_1,\dots,\lambda_n)`$.

| Lean | Meaning |
|---|---|
| `IsNonnegDiagonalization A S lam` | $`(S,\lambda)`$ is a *nonnegative diagonalization* of $`A`$: $`A=S\,\mathrm{diag}(\lambda_1,\dots,\lambda_n)\,S^{-1}`$ with $`S`$ real and invertible and every $`\lambda_i\ge 0`$. The $`\lambda_i`$ are then the eigenvalues of $`A`$ |
| `IsGDN A` | $`A\in\mathcal G_n`$: $`A`$ is entrywise nonnegative and has a nonnegative diagonalization, that is, it is diagonalizable with only nonnegative real eigenvalues. Requiring $`S`$ to be real loses nothing: a real matrix with real eigenvalues that is diagonalizable over $`\mathbb{C}`$ is also diagonalizable over $`\mathbb{R}`$ |
| `powAlong S lam t` | The catalog's conventional power $`A^t=S\,\mathrm{diag}(\lambda_1^t,\dots,\lambda_n^t)\,S^{-1}`$. It uses Lean's real power `Real.rpow`, which agrees with the usual $`\lambda^t`$ for all $`\lambda\ge0`$ and $`t>0`$ (including $`0^t=0`$) |
| `PowNonneg A t` | $`A^t`$ is entrywise nonnegative. The definition asks this for every nonnegative diagonalization of $`A`$, but $`A^t`$ is the same for all of them (`powAlong_indep`), so checking one is enough (`powNonneg_iff_exists`; both in `StatementFacts.lean`) |
| `Admissible n c` | $`c\ge 0`$, and $`A^t`$ is entrywise nonnegative for every $`A\in\mathcal G_n`$ and every real $`t>c`$. Such $`c`$ are called *admissible*; they form the set in the catalog's definition of $`\mathrm{CE}_n`$ |
| `CE n` | $`\mathrm{CE}_n`$, the infimum of that set, written with Lean's `sInf`. Since `sInf` of an empty set is $`0`$, note that the set is nonempty for $`n=6`$ (by the Main Result) and bounded below by $`0`$, so this is the true infimum |
| `mf15_ce6_le_eight : Admissible 6 8` | The **Main Result**: every real $`6\times 6`$ GDN matrix $`A`$ has $`A^t`$ entrywise nonnegative for every real $`t>8`$ |
| `mf15_CE6_le_eight : CE 6 ≤ 8` | $`\mathrm{CE}_6\le 8`$, which follows from the Main Result by `ce_le_of_admissible` |

## Provenance
The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.
