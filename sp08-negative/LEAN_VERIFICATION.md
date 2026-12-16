# Lean verification evidence

Below is the Lean verification evidence for the four requirements in [CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification). The claim is a **Lean proof of SP-08 for $`a\in(-1,0]`$ and every order $`n\ge 2`$**. The problem's status is unchanged at *Partially resolved*.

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
theorem sp08_negative : ExactNegFrom 2
theorem sp08_negative_fallatXing :
    ∀ a : ℝ, -1 < a → a ≤ 0 → ∀ n : ℕ, 2 ≤ n → FallatXingAt n a
```

Both are in `SP08Proof/Final.lean`. Both do not take any hypothesis.

`sp08_negative_fallatXing` is the entry's own form. `FallatXingAt` states the conjecture as the entry states it:
there is a symmetric $`B`$ with every entry in $`\{a,1\}`$, $`\operatorname{rank}B=2`$, and $`s(A)\le s(B)`$ for every
$`A\in\mathcal S_n[a,1]`$.

```lean
def FallatXingAt (n : ℕ) (a : ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ (∀ i j, B i j = a ∨ B i j = 1) ∧ B.rank = 2 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ spread B
```

`sp08_negative` is stronger than this on the same parameter range. Consider any $`a`$ with $`-1< a\le 0`$, any
$`n\ge\max(N,2)`$, and any best block size $`k`$. Then `ExactNegFrom N` gives:
1. the candidate's spread is exactly $`\sqrt{\texttt{candSq}\,n\,k\,a}`$
2. every $`A\in\mathcal S_n[a,1]`$ has spread at most that
3. equality holds if and only if $`A`$ is a simultaneous row–column permutation of a best-size candidate
4. equality implies $`\operatorname{rank}A=2`$

The entry only asks for a rank-two maximizer, and records that it "does not assert that every maximizer has rank
two", so the equality characterization and the rank statement go beyond the conjecture.

The detailed correspondence with the entry — `EntryInterval`, `spread`, `candidate`, `candSq`, `IsBestSize` — is the table in
[README § How the statement matches SP-08](README.md#how-the-statement-matches-sp-08).

### The two inputs

The argument is `exactNegFrom_two_of_inputs : PublishedInputs → CitedInputs → ExactNegFrom N_reached` in
`SP08Proof/Proof.lean`, with `N_reached = 2` and `CitedInputs = True`. Both inputs are discharged by
`publishedInputs_verified : PublishedInputs` in `SP08Proof/Inputs.lean`, which provides proofs for them. The inputs are:

- **The Perron–Moment bound:** $`s(A)\le 2n/\sqrt{3+a}`$ for $`-1\le a\le(\sqrt{17}-3)/2`$ and every $`n\ge 2`$. The
  statement is due to N. Sahraneshinsamani (preprint, December 2026, §4.1; OpenProblemsInNLA # 420), and we prove it
  here ourselves.
- **Biborski's endpoint theorem:** on $`-1< a\le 0`$, every maximizer has all entries in $`\{a,1\}`$
  (Linear Algebra Appl. 632 (2022), Theorem 5).

## Reproduction and verification log

```bash
cd sp08-negative && ./verify.sh      # lake exe cache get && lake build && lake env lean SP08Proof/Final.lean
```

`VERIFICATION.log` records the output when I ran `./verify.sh`.

## Transitive axiom report

`SP08Proof/Final.lean` ends with `#print axioms` for both target theorems:

```
'sp08_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_negative_fallatXing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard foundational axioms, so nothing relies on `sorryAx`, unproved custom axioms,
or native execution. Each rational certificate is checked by the kernel: `norm_num` on explicit integers and
rationals, with `decide` at five points.

## Scope

**Proved:** SP-08 for every real $`a`$ with $`-1< a\le 0`$ and every order $`n\ge 2`$.

## Review and provenance

The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.
