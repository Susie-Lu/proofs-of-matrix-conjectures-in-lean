# Lean verification evidence

This file gives the evidence that the catalog's
[Lean verification rules](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification)
ask for, for the Lean counterexample to the three-dimensional case of IE-25 in this folder.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `ie25-3d-counterexample`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entry

### The theorem, for every c > 0, and its corollary

```lean
theorem ball_growth : GrowthFrom 0                                  -- IE25ThreeD/Growth.lean
theorem conj_ball_false : ¬ NLA.Statements.IE25ThreeD.ConjBall      -- IE25ThreeD/Refute.lean
```

Both are in namespace `NLA.Statements.IE25ThreeD`. The three definitions that carry the meaning are in
`IE25ThreeD/Defs.lean`:

```lean
def KappaLe (h K : ℝ) (e : Pt h → ℝ) : Prop :=
  ∀ x y : Pt h → ℝ, (∀ z : Pt h → ℝ, A h *ᵥ z = 0 → z ⬝ᵥ (M h e *ᵥ y) = 0) →
    h * (x ⬝ᵥ (A h *ᵥ x)) * (y ⬝ᵥ (M h e *ᵥ y)) ≤ K * (x ⬝ᵥ (M h e *ᵥ x)) * (y ⬝ᵥ (A h *ᵥ y))

def ConjBall : Prop :=
  ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ e : Pt h → ℝ, IsPMILU h (c * h ^ 2) e → (∀ p, 0 < e p) ∧ KappaLe h K e

def GrowthFrom (N : ℕ) : Prop :=
  ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ e : Pt h → ℝ, IsPMILU h (c * h ^ 2) e →
      ∃ x y : Pt h → ℝ, (∀ z : Pt h → ℝ, A h *ᵥ z = 0 → z ⬝ᵥ (M h e *ᵥ y) = 0) ∧
        0 < x ⬝ᵥ (M h e *ᵥ x) ∧ 0 < y ⬝ᵥ (A h *ᵥ y) ∧
        C * (x ⬝ᵥ (M h e *ᵥ x)) * (y ⬝ᵥ (A h *ᵥ y)) ≤
          h ^ ((1 : ℝ) + (10 - (N : ℝ)) / 100) * (x ⬝ᵥ (A h *ᵥ x)) * (y ⬝ᵥ (M h e *ᵥ y))
```

`GrowthFrom N` has the exponent 1 + (10 − N)/100; only N = 0, the exponent 11/10, is claimed.

### How the Lean statement matches IE-25 (d = 3)

The [entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/2276c87c04c85b6ecf18a35b2acc8a8a99266e57/linear-systems-and-elimination/IE-25/README.md)
(at `2276c87c`) asks, for d ∈ {2, 3} and every bounded connected smooth Ω ⊂ ℝ^d: there are c_Ω, K_Ω, h_Ω > 0 such that
ε = c_Ω h² gives positive pivots and κ₊(M⁻¹A) ≤ K_Ω/h for 0 < h < h_Ω. A single smooth domain on which this fails
refutes it.

- **Domain.** `Ball` is the open unit ball {x² + y² + z² < 1} in ℝ³. It is a bounded connected domain with smooth
  boundary; this standard fact is not formalized.
- **Grid, weights, and order.** Grid points are indexed by p ∈ ℤ³, so the point is hp, and it is kept when its closed
  cube hp + [−h/2, h/2]³ meets the ball (`mem_retained_iff`). The weights `wX`, `wY`, `wZ`, and `w` are the area of
  the shared face inside the ball divided by h², as in the entry. The order `Before` is lexicographic, first
  coordinate first. The entry doesn't fix the order of the coordinates, but the ball is symmetric under permuting the
  axes, so every choice gives the same matrices up to relabeling the points.
- **Recurrence.** `IsPMILU` is the entry's recurrence term by term, and `A`, `L`, and `M` are as in the entry.
  `exists_isPMILU` proves that it has a solution for every parameter; the refutation uses this.
- **Conclusion.** With positive pivots, the Rayleigh quotient R(v) = A[v]/M[v] has maximum λ_max and, over the v ≠ 0
  that are M-orthogonal to ker A, minimum λ_min,+. So κ₊ ≤ K/h exactly when R(x) ≤ (K/h)·R(y) for all such x and y,
  which is `KappaLe` after clearing the positive denominators. This last step is standard and is not formalized. So
  `ConjBall` is the entry's conjecture for d = 3 and Ω the ball, with the same quantifiers.
- **Refutation.** `GrowthFrom 0` gives, for every c, vectors with C·M[x]·A[y] ≤ h^{11/10}·A[x]·M[y], with M[x] and
  A[y] positive. If `ConjBall` held with constants c, K, h₀, take h so small that K·h^{1/10} ≤ C/2. Then `KappaLe`
  gives C·M[x]·A[y] ≤ (C/2)·M[x]·A[y], a contradiction. `growth_refutes` (in `Refute.lean`) proves this, and
  `conj_ball_false` applies it to `ball_growth`.

## Reproduction and verification log

```bash
cd ie25-3d-counterexample && ./verify.sh
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 23 December 2026, with no errors or
warnings.

## Transitive axiom report

`IE25ThreeD/Axioms.lean` prints:

```
'NLA.Statements.IE25ThreeD.ball_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.IE25ThreeD.conj_ball_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry`, `native_decide`, or custom axiom.

## Provenance

The proof was obtained through interaction between the author and GPT-6.3, and is verified in Lean.
