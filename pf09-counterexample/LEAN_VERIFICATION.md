# Lean verification evidence

Below is the Lean verification evidence for the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a **Lean proof that the answer to PF-09 is no**. The explicit form
$`f(x,y)=9\|x\|^2\|y\|^2-(x_1+x_2+x_3)^2(y_1+y_2+y_3)^2`$ on $`\mathbb R^3\times\mathbb R^3`$ is nonnegative and
invariant under independent permutations of the coordinates of $`x`$ and of $`y`$, and it is not a sum of five squares
$`(x^TB_jy)^2`$.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `pf09-counterexample`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entry

### The target theorems

```lean
theorem pf09_fiveSquares_false : ¬ NLA.Statements.PF09.FiveSquares
theorem pf09_witness :
    (∀ x y, biquad cWit x y = fWit x y) ∧ Nonneg fWit ∧ PermInvariant fWit ∧
      SumOfSquares 6 fWit ∧ ¬ SumOfSquares 5 fWit
```

Both are in `PF09Proof/Final.lean` and take no hypotheses. The first answers PF-09. The second provides the
counterexample. The definitions are in `PF09Proof/Defs.lean`, except `cWit`, which is in `PF09Proof/SixSquares.lean`:

```lean
def biquad (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * x i * x j * y k * y l
def Nonneg (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop := ∀ x y, 0 ≤ P x y
def PermInvariant (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → ℝ), P (x ∘ σ) (y ∘ τ) = P x y
def SumOfSquares (k : ℕ) (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ B : Fin k → Matrix (Fin 3) (Fin 3) ℝ, ∀ x y, P x y = ∑ j, (x ⬝ᵥ (B j *ᵥ y)) ^ 2
def FiveSquares : Prop :=
  ∀ c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
    Nonneg (biquad c) → PermInvariant (biquad c) → SumOfSquares 5 (biquad c)
def fWit (x y : Fin 3 → ℝ) : ℝ :=
  9 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) - (∑ i, x i) ^ 2 * (∑ j, y j) ^ 2
def cWit : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k l => 9 * (if i = j then 1 else 0) * (if k = l then 1 else 0) - 1
```

The README's table ([How the statement matches PF-09](README.md#how-the-statement-matches-pf-09)) compares each
definition with the conjecture statement.

## Reproduction and verification log

```bash
cd pf09-counterexample && ./verify.sh      # lake exe cache get && lake build && lake env lean PF09Proof/Final.lean
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 30 December 2026, with no errors or
warnings.

## Transitive axiom report

`PF09Proof/Final.lean` ends with `#print axioms` for the two theorems:

```
'pf09_fiveSquares_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'pf09_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, `native_decide`, or custom axiom.

## Scope

**Proved:** the answer to PF-09 is no. The form $`f`$ is a nonnegative biquadratic form, invariant under independent
permutations of the $`x`$ and $`y`$ coordinates, that is a sum of six squares $`(x^TB_jy)^2`$ and not of five.

## Provenance

The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3,
and are verified in Lean.
