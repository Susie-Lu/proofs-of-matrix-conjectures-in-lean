# Lean verification evidence

Below is the Lean verification evidence for the four requirements in
[CONTRIBUTING.md § Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).
The claim is a **Lean proof that the answer to MI-41 is yes**. The word $`CBCBA^2`$ in the positive definite matrices
$`A=\begin{pmatrix}4&2+2i\\2-2i&4\end{pmatrix}`$, $`B=\begin{pmatrix}25&-4-i\\-4+i&24\end{pmatrix}`$, and
$`C=\begin{pmatrix}22&-1-i\\-1+i&25\end{pmatrix}`$ has a larger spectral norm than each of the six grouped products
$`X^2Y^2Z^2`$.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `mi41-counterexample`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entry

### The target theorems

```lean
theorem mi41_counterexample : NLA.Statements.MI41.CounterexampleExists
theorem mi41_answer : ¬ ∀ d : ℕ, 2 ≤ d → NLA.Statements.MI41.NoWordBeatsGrouping d
theorem mi41_witness :
    (∀ i, (AA i).PosDef) ∧ (∀ i, wcert.count i = 2) ∧
      ∀ π : Equiv.Perm (Fin 3), specNorm (groupedProd AA 2 π) < specNorm (wordProd AA wcert)
```

All three are in `MI41Proof/Final.lean` and take no hypotheses.
- The first answers MI-41.
- The second states the same answer as the negation of the opposite claim.
- The third is the explicit example.

The definitions are in `MI41Proof/Defs.lean`. `AA` (the factors `A₀ = A`, `A₁ = B`, `A₂ = C`) and `wcert` (the word
`[2, 1, 2, 1, 0, 0]`, i.e. $`CBCBA^2`$) are in `MI41Proof/Certificate.lean`.

```lean
noncomputable def specNorm (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
def wordProd (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map A).prod
def groupedProd (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (d : ℕ) (π : Equiv.Perm (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  A (π 0) ^ d * A (π 1) ^ d * A (π 2) ^ d
def NoWordBeatsGrouping (d : ℕ) : Prop :=
  ∀ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (A i).PosDef) →
    ∀ w : List (Fin 3), (∀ i, w.count i = d) →
      ∃ π : Equiv.Perm (Fin 3), specNorm (wordProd A w) ≤ specNorm (groupedProd A d π)
def CounterexampleExists : Prop :=
  ∃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (d : ℕ) (w : List (Fin 3)),
    2 ≤ d ∧ (∀ i, (A i).PosDef) ∧ (∀ i, w.count i = d) ∧
      ∀ π : Equiv.Perm (Fin 3), specNorm (groupedProd A d π) < specNorm (wordProd A w)
```

- **`PosDef`** is Mathlib's `Matrix.PosDef` (Hermitian and positive definite), under the order `ComplexOrder`, in
  which `0 < z` means that `z` is a positive real.
- **`specNorm`** is the operator norm of the matrix acting on $`\mathbb C^2`$ with the Euclidean norm, i.e. the
  spectral norm. It equals Mathlib's $`\ell^2`$ operator norm on matrices by definition.

The README's table ([How the statement matches MI-41](README.md#how-the-statement-matches-mi-41)) compares each
definition with the entry.

## Reproduction and verification log

```bash
cd mi41-counterexample && ./verify.sh      # lake exe cache get && lake build && lake env lean MI41Proof/Final.lean
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 31 December 2026, with no errors or
warnings.

## Transitive axiom report

`MI41Proof/Final.lean` ends with `#print axioms` for the three theorems:

```
'mi41_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'mi41_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'mi41_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, `native_decide`, or custom axiom.

## Scope

**Proved:** the answer to MI-41 is yes. For the positive definite matrices $`A`$, $`B`$, $`C`$ above, the word
$`CBCBA^2`$, with two copies of each, has a larger spectral norm than each of the six grouped products
$`X^2Y^2Z^2`$, $`\{X,Y,Z\}=\{A,B,C\}`$.

## Provenance

The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5, and are
verified in Lean.
