# Lean verification evidence

Below is the Lean verification evidence for the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a **Lean proof of $`\mathrm{CE}_6\le 8`$**. With Colbrook's lower bound, which is cited and not
formalized, this gives $`\mathrm{CE}_6=8`$. MF-15 asks about every order $`n`$, so its status stays *Partially
resolved*.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `mf15-ce6`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used (its own dependencies are pinned with it); there is no external certificate checker.

## Declarations and their comparison with the entry

### The target theorems

```lean
theorem mf15_ce6_le_eight : NLA.Statements.MF15.Admissible 6 8
theorem mf15_CE6_le_eight : NLA.Statements.MF15.CE 6 ≤ 8
```

Both are in `MF15Proof/Final.lean` and take no hypotheses. The second follows from the first by
`ce_le_of_admissible` in `MF15Proof/StatementFacts.lean`. `Admissible` is defined in `MF15Proof/Defs.lean`:

```lean
def Admissible (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, IsGDN A → ∀ t : ℝ, c < t → PowNonneg A t
```

The correspondence of each definition with the entry is the table in
[README § How the statement matches MF-15](README.md#how-the-statement-matches-mf-15).

## Reproduction and verification log

```bash
cd mf15-ce6 && ./verify.sh      # lake exe cache get && lake build && lake env lean MF15Proof/Final.lean
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 25 December 2026: 8,997 build jobs
and no errors. It took about 7 minutes, with a peak of about 7 GB of memory.

## Transitive axiom report

`MF15Proof/Final.lean` ends with `#print axioms` for the two theorems:

```
'mf15_ce6_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'mf15_CE6_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, `native_decide`, or custom axiom.

## Scope

**Proved:** $`\mathrm{CE}_6\le 8`$ for real $`6\times 6`$ GDN matrices.

**Cited, not formalized:** Colbrook's lower bound $`\mathrm{CE}_6\ge 8`$.

**Not covered:** orders $`n\ge 7`$, which remain open in MF-15.

## Provenance

The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.
