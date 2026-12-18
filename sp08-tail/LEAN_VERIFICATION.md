# Lean verification evidence

Below is the Lean verification evidence for the four requirements in [CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification). The claim is a **Lean proof of SP-08 for $`a\in(43/50,1)`$ and every order $`n\ge 2`$**.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

No other dependency is used (e.g., no LeanCert, external certificate checker, or component outside Mathlib).

## Declarations and their comparison with the entry

### The target theorems

```lean
theorem sp08_tail : ExactRightFrom 2
theorem sp08_tail_fallatXing :
    ∀ a : ℝ, 43/50 < a → a < 1 → ∀ n : ℕ, 2 ≤ n → FallatXingAt n a
```

Both are in `SP08Tail/Final.lean`. Both do not take any hypothesis.

`sp08_tail_fallatXing` is the entry's own form. `FallatXingAt` states the conjecture as the entry states it:
there is a symmetric $`B`$ with every entry in $`\{a,1\}`$, $`\mathrm{rank}\,B=2`$, and $`s(A)\le s(B)`$ for every
$`A\in\mathcal S_n[a,1]`$.

```lean
def FallatXingAt (n : ℕ) (a : ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ (∀ i j, B i j = a ∨ B i j = 1) ∧ B.rank = 2 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ spread B
```

`sp08_tail` is stronger than this on the same parameter range. Consider any $`a`$ with $`43/50< a< 1`$, any
$`n\ge\max(N,2)`$, and any best block size $`k`$. Then `ExactRightFrom N` gives:
1. the candidate's spread is exactly $`\sqrt{\texttt{candSq}\,n\,k\,a}`$
2. every $`A\in\mathcal S_n[a,1]`$ has spread at most that
3. equality holds if and only if $`A`$ is a simultaneous row–column permutation of a best-size candidate
4. equality implies $`\mathrm{rank}\,A=2`$

The entry only asks for a rank-two maximizer, and records that it "does not assert that every maximizer has rank
two", so the equality characterization and the rank statement go beyond the conjecture.

The detailed correspondence with the entry — `EntryInterval`, `spread`, `candidate`, `candSq`, `IsBestSize` — is the table in
[README § How the statement matches SP-08](README.md#how-the-statement-matches-sp-08).

### The one input

The argument is `exactRightFrom_two_of_inputs : PublishedInputs → CitedInputs → ExactRightFrom N_reached` in
`SP08Tail/Assembly.lean`, with `N_reached = 2` and `CitedInputs = True`. The input is discharged by
`publishedInputsRight_verified : PublishedInputs` in `SP08Tail/Inputs.lean`, which provides a proof of it. The input is:

- **Biborski's endpoint theorem:** a matrix maximizing the spread over $`\mathcal S_n[a,b]`$ has every entry at an
  endpoint of the interval, so on $`43/50< a< 1`$ every maximizer has all entries in $`\{a,1\}`$
  (Linear Algebra Appl. 632 (2022), Theorem 5). We prove it here ourselves, for every $`a< 1`$.

## Reproduction and verification log

```bash
cd sp08-tail && ./verify.sh      # lake exe cache get && lake build && lake env lean SP08Tail/Final.lean
```

`VERIFICATION.log` records the output when I ran `./verify.sh`. It peaked at 20.7 GB, so allow about
24 GB of memory. Also, the `-DElab.async=false` that `lakefile.toml` passes to the library is what keeps it there.

## Transitive axiom report

`SP08Tail/Final.lean` ends with `#print axioms` for both target theorems:

```
'sp08_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_tail_fallatXing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard foundational axioms, so nothing relies on `sorryAx`, unproved custom axioms,
or native execution. Each rational certificate is checked by the kernel: `norm_num` on explicit integers and
rationals, and `decide` at 411 points, 325 of them `decide +kernel`.

## Scope

**Proved:** SP-08 for every real $`a`$ with $`43/50< a< 1`$ and every order $`n\ge 2`$.

The SP-08 entry records the remaining range as $`n\ge 21`$ with $`43/50< a< 1`$, so this covers that range.
For $`2\le n\le 20`$ on this interval the conjecture was already known from Calkin et al. and from
López-Alfonso's small-order preprint; our proof covers those orders as well, but they are not new.

## Review and provenance

The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.
