# Proof that the PSD rank of the order-eight subset-intersection matrix is 5 (PF-01, n = 8)

This folder contains a Lean-verified proof that the real PSD rank of the subset-intersection matrix $`M^{(n)}`$ is at
least $`5`$ for every $`n\ge 8`$. Together with Colbrook's upper bound, this gives
$`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$. The problem is listed as PF-01 in the well-known GitHub repo
[OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA).

For $`n\ge 5`$, let $`\mathcal I_n`$ and $`\mathcal J_n`$ be the subsets of $`\{1,\ldots,n\}`$ of sizes
$`\lfloor n/2\rfloor`$ and $`\lceil n/2\rceil`$. The matrix $`M^{(n)}`$ has rows indexed by $`\mathcal I_n`$, columns
indexed by $`\mathcal J_n`$, and entries $`M^{(n)}_{I,J}=|I\cap J|`$. A **real PSD factorization of size $`k`$**
assigns a real symmetric positive semidefinite $`k\times k`$ matrix $`A_I`$ to each row and $`B_J`$ to each column,
with $`M^{(n)}_{I,J}=\mathop{\mathrm{tr}}\nolimits(A_IB_J)`$ for all $`I,J`$. The **real PSD rank**
$`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})`$ is the least such $`k`$. Fawzi, Gouveia, Parrilo, Robinson,
and Thomas asked for its exact value (*Positive semidefinite rank*, Math. Program. 153 (2015), Problem 9.2).

Before this work:
- **Known values:** The rank is $`4`$ for $`n=5,6`$, and at least $`4`$ for every $`n\ge 5`$ (Colbrook).
- **Upper bound:** The rank is at most $`5`$ for $`n=7,8`$ and at most $`6`$ for $`n=9,10`$ (Colbrook).
- **Lower bound:** For $`n=7,8,9,10`$, the best lower bound was $`4`$. (Holden proved strong restrictions on any
  size-four factorization at $`n=8,9`$, and Zer0codestuff raised the lower bound for larger $`n`$.)

## Main Result

**Theorem.** For every $`n\ge 8`$, the matrix $`M^{(n)}`$ has no real PSD factorization of size four.
Hence, $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$ for every $`n\ge 8`$.

**Corollary.** Combined with Colbrook's upper bound, this implies:
- $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$
- Each of $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(9)})`$ and $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(10)})`$ is either $`5`$ or $`6`$.

## Files
| File | Contents |
|---|---|
| `PF01Proof/Defs.lean` | The definitions and the statements |
| `PF01Proof/Final.lean` | The final theorems: `pf01_fiveFrom_eight` (no size-four factorization for $`n\ge 8`$) and `pf01_psdRank_ge_five` (rank is at least $`5`$ for $`n\ge 8`$) |
| `PF01Proof/StatementFacts.lean` | Why having no size-four factorization implies rank at least $`5`$ |
| `PF01Proof/Witness.lean` | A sanity check that the Lean definition of a factorization is not accidentally too strict |
| The other files in `PF01Proof/` | The proof that no size-four factorization exists |
| `LEAN_VERIFICATION.md` | Verification details |

## How to check the Lean proof
We use Lean 4.34.1 (`lean-toolchain`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`). Please
run:
```bash
./verify.sh
```
Expected output:
```
'pf01_fiveFrom_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'pf01_psdRank_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.PF01.Witness.hasPSD_five_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How the statement matches PF-01
In Lean, `Fin n` stands for $`\{1,\ldots,n\}`$.

| Lean | Meaning |
|---|---|
| `RowIdx n`, `ColIdx n` | $`\mathcal I_n`$ and $`\mathcal J_n`$: the subsets of $`\{1,\ldots,n\}`$ of sizes $`\lfloor n/2\rfloor`$ (`n / 2`) and $`\lceil n/2\rceil`$ (`n - n / 2`) |
| `M n I J` | $`M^{(n)}_{I,J}=\lvert I\cap J\rvert`$ |
| `HasPSDFactorization X k` | $`X`$ has a real PSD factorization of size $`k`$ |
| `psdRank X` | $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(X)`$: the least such $`k`$ |
| `FiveFrom N` | For every $`n\ge N`$, $`M^{(n)}`$ has no real PSD factorization of size four |
| `pf01_fiveFrom_eight : FiveFrom 8` | The theorem above |
| `pf01_psdRank_ge_five` | $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$ for every $`n\ge 8`$. It follows from the theorem, since a smaller factorization can be padded with zeros to size four |
| `Witness.hasPSD_five_four` | $`M^{(5)}`$ has a real PSD factorization of size four (the sanity check in `Witness.lean`) |

## Provenance
The proof was obtained through interaction between the author and GPT-6.2, GPT-6.3, and Claude Opus 5.5, and is
verified in Lean.
