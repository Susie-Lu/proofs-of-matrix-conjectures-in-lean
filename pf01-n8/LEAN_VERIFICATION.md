# Lean verification evidence

Below is the Lean verification evidence for the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a **Lean proof that the real PSD rank of $`M^{(n)}`$ is at least $`5`$ for every $`n\ge 8`$**. Combined
with Colbrook's upper bound (cited, not formalized), this implies $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `pf01-n8`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entry

### The target theorems

```lean
theorem pf01_fiveFrom_eight : NLA.Statements.PF01.FiveFrom 8
theorem pf01_psdRank_ge_five (n : ℕ) (hn : 8 ≤ n) :
    5 ≤ NLA.Statements.PF01.psdRank (NLA.Statements.PF01.M n)
```

Both are in `PF01Proof/Final.lean`. The first is the README's Theorem: for every $`n\ge 8`$, the matrix $`M^{(n)}`$
has no real PSD factorization of size four. The second says $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$
for every $`n\ge 8`$. It follows from the first, since a smaller factorization can be padded with zeros to size four.
The definitions are in `PF01Proof/Defs.lean`:

```lean
abbrev RowIdx (n : ℕ) : Type := {I : Finset (Fin n) // I.card = n / 2}
abbrev ColIdx (n : ℕ) : Type := {J : Finset (Fin n) // J.card = n - n / 2}
def M (n : ℕ) (I : RowIdx n) (J : ColIdx n) : ℝ := ((I.1 ∩ J.1).card : ℝ)
def HasPSDFactorization {ι κ : Type} (X : ι → κ → ℝ) (k : ℕ) : Prop :=
  ∃ (A : ι → Matrix (Fin k) (Fin k) ℝ) (B : κ → Matrix (Fin k) (Fin k) ℝ),
    (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, X i j = (A i * B j).trace
noncomputable def psdRank {ι κ : Type} (X : ι → κ → ℝ) : ℕ := sInf {k : ℕ | HasPSDFactorization X k}
def FiveFrom (N : ℕ) : Prop := ∀ n : ℕ, N ≤ n → ¬ HasPSDFactorization (M n) 4
```

The README's table ([How the statement matches PF-01](README.md#how-the-statement-matches-pf-01)) compares each
definition with the problem statement. As a sanity check, `PF01Proof/Witness.lean` gives a size-four factorization of
$`M^{(5)}`$: it shows that the Lean definitions are not accidentally too strict that no factorization exists.

## Reproduction and verification log

```bash
cd pf01-n8 && ./verify.sh      # lake exe cache get && lake build && lake env lean PF01Proof/Final.lean
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 30 December 2026, with no errors or
warnings.

## Transitive axiom report

`PF01Proof/Final.lean` ends with `#print axioms` for the two theorems and the witness:

```
'pf01_fiveFrom_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'pf01_psdRank_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.PF01.Witness.hasPSD_five_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, `native_decide`, or custom axiom.

## Scope

**Proved:** $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$ for every $`n\ge 8`$.

**Cited, not formalized:** Colbrook's upper bound $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})\le 5`$.

**Not covered:** the exact rank for $`n=7`$ (it is $`4`$ or $`5`$) and for $`n\ge 9`$ (at $`n=9,10`$, it is $`5`$ or
$`6`$). So PF-01 stays *Partially resolved*.

## Provenance

The proof was obtained through interaction between the author and GPT-6.2, GPT-6.3, and Claude Opus 5.5, and is
verified in Lean.
