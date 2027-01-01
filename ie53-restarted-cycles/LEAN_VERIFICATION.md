# Lean verification evidence

Below is the Lean verification evidence for the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a **Lean proof that answers both parts of IE-53**. Cycles $`F(F(v))=\lambda v`$ with $`v\ne0`$ and
$`\lambda\ne0`$ occur with components in three and in four eigenspaces. For every set $`S`$ of eigenvalues and every
$`\lambda\ne0`$, a cycle with support exactly $`S`$ exists if and only if there are real $`\alpha,\beta`$ with
$`(1-a)^2(1-\alpha a)(1-\beta a)=\lambda`$ on $`S`$ and $`a(1-\alpha a)`$ takes both signs on $`S`$. For three and
for four components, $`\lambda`$ is given explicitly by the eigenvalues.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `ie53-restarted-cycles`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entry

### The target theorem

```lean
theorem ie53_answer : NLA.Statements.IE53.Answer
```

It is in `IE53Proof/Final.lean` and takes no hypotheses. The definitions are in `IE53Proof/Defs.lean`:

```lean
noncomputable def alpha {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  (v ⬝ᵥ (A *ᵥ v)) / ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
noncomputable def F {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (1 - A) *ᵥ ((1 - alpha A v • A) *ᵥ v)
def SymmNonsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ IsUnit A.det
def SupportedOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) : Prop :=
  ∃ w : ℝ → Fin n → ℝ, (∀ μ ∈ S, w μ ≠ 0 ∧ A *ᵥ w μ = μ • w μ) ∧ v = ∑ μ ∈ S, w μ
def CycleExists (k : ℕ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A ∧ v ≠ 0 ∧ lam ≠ 0 ∧ S.card = k ∧ SupportedOn A v S ∧ F A (F A v) = lam • v
def Attainable (S : Finset ℝ) (lam : ℝ) : Prop :=
  ∃ α β : ℝ, (∀ a ∈ S, (1 - a) ^ 2 * (1 - α * a) * (1 - β * a) = lam) ∧
    (∃ a ∈ S, 0 < a * (1 - α * a)) ∧ (∃ b ∈ S, b * (1 - α * b) < 0)
def Characterization : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), SymmNonsing A →
    ∀ S : Finset ℝ, (∀ μ ∈ S, ∃ w : Fin n → ℝ, w ≠ 0 ∧ A *ᵥ w = μ • w) →
      ∀ lam : ℝ, lam ≠ 0 →
        ((∃ v : Fin n → ℝ, v ≠ 0 ∧ SupportedOn A v S ∧ F A (F A v) = lam • v) ↔ Attainable S lam)
def AtMostFour : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card ≤ 4 ∧ (1 : ℝ) ∉ S
def ThreeCondition : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card = 3 →
      (1 - S.val.esymm 1 + S.val.esymm 2) ^ 2 - (S.val.esymm 1 - 2) * S.val.esymm 3 ≠ 0 ∧
      lam = (1 - S.val.esymm 1 + S.val.esymm 2 - S.val.esymm 3) ^ 2 /
        ((1 - S.val.esymm 1 + S.val.esymm 2) ^ 2 - (S.val.esymm 1 - 2) * S.val.esymm 3)
def FourCondition : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (S : Finset ℝ) (lam : ℝ),
    SymmNonsing A → v ≠ 0 → lam ≠ 0 → SupportedOn A v S → F A (F A v) = lam • v → S.card = 4 →
      2 * S.val.esymm 2 - 3 * S.val.esymm 1 - S.val.esymm 3 + 4 = 0 ∧
      S.val.esymm 2 - 2 * S.val.esymm 1 + 3 ≠ 0 ∧
      lam = 1 - S.val.esymm 4 / (S.val.esymm 2 - 2 * S.val.esymm 1 + 3)
def Answer : Prop :=
  CycleExists 3 ∧ CycleExists 4 ∧ Characterization ∧ AtMostFour ∧ ThreeCondition ∧ FourCondition
```

The README's table ([How the statement matches IE-53](README.md#how-the-statement-matches-ie-53)) compares each
definition with the problem statement.

## Reproduction and verification log

```bash
cd ie53-restarted-cycles && ./verify.sh      # lake exe cache get && lake build && lake env lean IE53Proof/Final.lean
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 31 December 2026, with no errors or
warnings.

## Transitive axiom report

`IE53Proof/Final.lean` ends with `#print axioms` for the theorem:

```
'ie53_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, `native_decide`, or custom axiom.

## Scope

**Proved:** both parts of IE-53. Cycles with three and with four components exist, `Characterization` gives the exact
condition for every set of eigenvalues, and `AtMostFour`, `ThreeCondition`, and `FourCondition` give at most four
components, none at the eigenvalue $`1`$, and the single possible $`\lambda`$ for three and for four components.

## Provenance

The result and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3, and are
verified in Lean.
