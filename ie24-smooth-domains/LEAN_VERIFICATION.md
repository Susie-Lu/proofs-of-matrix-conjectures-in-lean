# Lean verification evidence

This file gives the evidence that the catalog's
[Lean verification rules](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification)
ask for, for the Lean proof of IE-24 and of the two-dimensional case of IE-25 in this folder.

## Proof source, toolchain, and pinned dependencies

| | |
|---|---|
| Source | https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean (folder `ie24-smooth-domains`) |
| Lean | 4.34.1 (`lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml`) |
| All dependencies | pinned in `lake-manifest.json` |

Only Mathlib is used.

## Declarations and their comparison with the entries

### The theorem, for every c > 0

```lean
theorem bounds_for_parameter {Ω : Set (ℝ × ℝ)} (ho : SmoothDomain Ω) :
    ∃ P > (0 : ℝ), ∀ c : ℝ, 0 < c → ∃ U > (0 : ℝ), ∃ H > (0 : ℝ),
      ∀ h : ℝ, 0 < h → h < H → ∀ e, EitherPivot h Ω (c*h^2) e →
        (∀ p, 0 < e p) ∧
        (∀ x, h * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ U * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
        (∀ x, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1:ℝ))) = 0 →
          x ⬝ᵥ (M h Ω e *ᵥ x) ≤ (1+c*P) * (x ⬝ᵥ (A h Ω *ᵥ x)))
```

It is in `IE24Planar/Complete.lean`, namespace `NLA.Statements.IE24Planar`. `EitherPivot h Ω r e` is
`IsRILU h Ω r e ∨ IsPMILU h Ω r e`, so the theorem covers RILU with r = c h² and PMILU with ε = c h².

### The conjectures in the catalog's form (corollary)

```lean
theorem planar_bounds : KappaFrom 0
```

It is in `IE24Planar/Complete.lean`. It is `bounds_for_parameter` at c = 1, with K = max(U, 1 + P). `SmoothDomain` and
`KappaFrom` are defined in `IE24Planar/Defs.lean`:

```lean
def SmoothDomain (Ω : Set (ℝ × ℝ)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∃ ρ : ℝ × ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n ρ) ∧ Ω = {z | ρ z < 0} ∧
      ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0

def KappaFrom (N : ℕ) : Prop :=
  ∀ Ω : Set (ℝ × ℝ), SmoothDomain Ω →
    (∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
        ∀ e : Pt h Ω → ℝ, IsRILU h Ω (c * h ^ 2) e →
          (∀ p, 0 < e p) ∧
          (∀ x : Pt h Ω → ℝ, h ^ ((1 : ℝ) + (N : ℝ) / 12) * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤
            K * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
          (∀ x : Pt h Ω → ℝ, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1 : ℝ))) = 0 →
            h ^ ((N : ℝ) / 12) * (x ⬝ᵥ (M h Ω e *ᵥ x)) ≤ K * (x ⬝ᵥ (A h Ω *ᵥ x)))) ∧
    (the same for IsPMILU, with its own constants)
```

`KappaFrom N` weakens both inequalities by a factor h^{N/12}; only N = 0, the catalog's form, is claimed.

### How the Lean statement matches IE-24 and IE-25 (d = 2)

The entries ([IE-24](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/2276c87c04c85b6ecf18a35b2acc8a8a99266e57/linear-systems-and-elimination/IE-24/README.md),
[IE-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/2276c87c04c85b6ecf18a35b2acc8a8a99266e57/linear-systems-and-elimination/IE-25/README.md),
at `2276c87c`) ask: for a bounded connected smooth Ω, there are c_Ω, K_Ω, h_Ω > 0 such that with r = c_Ω h² (resp.
ε = c_Ω h²), for all 0 < h < h_Ω, the pivots are positive and κ₊(M⁻¹A) ≤ K_Ω/h.

- **Quantifiers.** `KappaFrom 0` follows the entries' order: for every Ω, some c, K, h₀ for each recurrence, then
  every real h ∈ (0, h₀) and every pivot vector satisfying the recurrence.
- **Domains.** `SmoothDomain Ω` asks for a bounded connected Ω = {ρ < 0}, with ρ C^∞ and its derivative nonzero where
  ρ = 0. These are exactly the bounded connected domains with C^∞ boundary. This standard fact is not formalized.
- **Grid, weights, and order.** Grid points are indexed by p ∈ ℤ², so the point is hp, and it is kept when its closed
  cell hp + [−h/2, h/2]² meets Ω (`GridOrder.mem_retained_iff`). The weights `wE`, `wN`, and `w` are the length of the
  shared face inside Ω divided by h, as in the entries. The order `Before` is lexicographic, first coordinate first.
  The entries don't say which coordinate comes first, but swapping the axes turns one choice into the other and keeps
  the domain smooth.
- **Recurrences.** `IsRILU` and `IsPMILU` are the entries' recurrences term by term, and `A`, `L`, and `M` are as in
  the entries. Both recurrences have a solution for every parameter (`GridOrder.exists_isRILU`,
  `GridOrder.exists_isPMILU`), so neither half of the theorem is vacuous.
- **Conclusion.** Lean proves positive pivots and two inequalities between quadratic forms. With M positive definite,
  h·xᵀAx ≤ K·xᵀMx gives λ_max(M⁻¹A) ≤ K/h, and xᵀMx ≤ K·xᵀAx on xᵀM𝟏 = 0 gives ker A = span 𝟏 and λ_min,+(M⁻¹A) ≥ 1/K,
  so κ₊ ≤ K²/h. This last step is standard and is not formalized.

## Reproduction and verification log

```bash
cd ie24-smooth-domains && ./verify.sh
```

`VERIFICATION.log` records a successful run of `./verify.sh` from a fresh copy on 23 December 2026, with no errors or
warnings.

## Transitive axiom report

`IE24Planar/Axioms.lean` prints:

```
'NLA.Statements.IE24Planar.bounds_for_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.Statements.IE24Planar.planar_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry`, `native_decide`, or custom axiom.

## Provenance

The proof was obtained through interaction between the author and GPT-6.3, and is verified in Lean.
