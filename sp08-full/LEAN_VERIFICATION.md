# Lean verification evidence

This file gives the Lean verification evidence, in the format of the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a Lean proof of the full SP-08 conjecture, as one theorem with no hypotheses.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.lean`) |
| All dependencies | pinned in `lake-manifest.json` |

No other dependency is used (e.g., no LeanCert, external certificate checker, or component outside Mathlib).

## Declarations and their comparison with the entry

### The target theorem

```lean
theorem sp08_full : NLA.Statements.SP08.Target
```

It is in `SP08Full/Full.lean` and takes no hypothesis. `Target` is the conjecture as the entry states it, over its
whole range:

```lean
def Target : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, a ∈ Set.Ico (-1 : ℝ) 1 → FallatXingAt n a

def FallatXingAt (n : ℕ) (a : ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ (∀ i j, B i j = a ∨ B i j = 1) ∧ B.rank = 2 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ spread B
```

`FallatXingAt` says: there is a symmetric $`B`$ with every entry in $`\{a,1\}`$, $`\mathrm{rank}\,B=2`$, and
$`s(A)\le s(B)`$ for every $`A\in\mathcal S_n[a,1]`$. `Target`, `FallatXingAt`, `EntryInterval` and `spread` are
character for character the definitions in
[`../sp08-negative/SP08Proof/Statement.lean`](../sp08-negative/SP08Proof/Statement.lean).

### The stronger statements

```lean
theorem sp08_minus_one : ExactMinusOneFrom 2   -- a = -1       (SP08Full/Full.lean)
theorem sp08_negative : ExactNegFrom 2         -- -1 < a ≤ 0   (SP08Full/NegHalf/Final.lean)
theorem sp08_positive : ExactPosFrom 2         -- 0 < a < 1    (SP08Full/Full.lean)
```

Together they state the theorem in [README § Main Result](README.md#main-result). For every $`n\ge 2`$ and every best
size $`k`$:
1. the maximum spread over $`\mathcal S_n[a,1]`$ is $`s(S_{n,k}(a))=\sqrt{Z_{n,k}(a)}`$;
2. for $`-1<a<1`$, a matrix attains it if and only if it is a simultaneous row and column permutation of a
   best-size candidate; at $`a=-1`$, if and only if it is obtained from such a permutation by changing the signs of
   some rows and of the same columns;
3. every maximizer has rank two.

The entry only asks for one rank-two maximizer, and notes that it "does not assert that every maximizer has rank
two", so parts 2 and 3 go beyond the conjecture. The full correspondence with the entry is in
[README § How the statement matches SP-08](README.md#how-the-statement-matches-sp-08).

### The best sizes

```lean
theorem sp08_best_sizes (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a) (ha1 : a < 1) : …   -- (SP08Full/BestSizes.lean)
```

It proves the last sentence of the theorem in [README § Main Result](README.md#main-result): $`k`$ is a best size
exactly when $`k\le n`$ and $`\lvert k-n/(3+a)\rvert\le 1/2`$; the best sizes are $`m`$ and $`m+1`$ when
$`n/(3+a)=m+1/2`$ for an integer $`m`$, and there is exactly one best size otherwise.

### The two inputs from the literature

The proof uses two published results, and proves both in Lean:
- **Biborski's endpoint theorem** (Linear Algebra Appl. 632 (2022), Theorem 5): a matrix maximizing the spread over
  $`\mathcal S_n[a,b]`$ has every entry at an endpoint of the interval. Proved for every $`a<1`$ as
  `biborski_general` in `SP08Full/TailInputs.lean`.
- **The Perron–Moment bound** (N. Sahraneshinsamani, preprint, 2026, §4.1): $`s(A)\le 2n/\sqrt{3+a}`$ for
  $`A\in\mathcal S_n[a,1]`$ and $`-1\le a\le(\sqrt{17}-3)/2`$. Proved as `perronMomentBound` in
  `SP08Full/NegHalf/Inputs.lean`.

In Lean, the proof for $`0<a<1`$ takes these two results as a hypothesis `PublishedInputs`, and
`midInputs_verified : PublishedInputs` (in `SP08Full/Full.lean`) proves it. So `sp08_full` assumes nothing.

## Reproduction and verification log

```bash
cd sp08-full && ./verify.sh      # lake exe cache get && lake build && lake env lean SP08Full/Full.lean
```

`VERIFICATION.log` records the output when I ran `./verify.sh` from a fresh copy. It took about 18 minutes on 10
CPU threads and peaked at 31.8 GB, so allow about 40 GB of memory. The option `-DElab.async=false` in `lakefile.lean` keeps
the memory at that level.

## Transitive axiom report

`SP08Full/Full.lean` ends with `#print axioms` for the target theorem, the three stronger ones and
`sp08_best_sizes`:

```
'sp08_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_minus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'sp08_best_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard foundational axioms, so nothing relies on `sorryAx`, unproved custom axioms, or native
execution. No file in `SP08Full/` contains `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`,
`extern` or `opaque` outside comments. The rational certificates are checked by the kernel.

## Scope

**Proved:** The full Fallat-Xing Conjecture (SP-08), in one theorem with no hypotheses, together with the
exact maximum spread and every maximizer, all of rank two.

**Relation to the earlier proofs in this repository:** the proofs in `../sp08-negative/` ($`-1<a\le 0`$) and
`../sp08-tail/` ($`43/50<a<1`$) are included here in reorganized form, so that the steps the ranges share appear once.
Their statement definitions and certificate data are unchanged. The range $`0<a\le 43/50`$ and the endpoint $`a=-1`$
are new here.

## Review and provenance

The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3; the Lean proof was then
restructured and shortened with Claude Opus 5.5. It is verified in Lean.
