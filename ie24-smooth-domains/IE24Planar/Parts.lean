import IE24Planar.Cells
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open Matrix Finset
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e : Pt h Ω → ℝ}

/-- The pivots satisfy RILU or PMILU with the same parameter. -/
def EitherPivot (h : ℝ) (Ω : Set (ℝ × ℝ)) (r : ℝ) (e : Pt h Ω → ℝ) :=
  IsRILU h Ω r e ∨ IsPMILU h Ω r e

/-- For every smooth domain the face graph satisfies GraphOK on all sufficiently fine meshes. -/
def ConnectedPart := ∀ Ω, SmoothDomain Ω → ∃ H > (0:ℝ), ∀ h, 0 < h → h < H → GraphOK h Ω

/-- Either recurrence gives positive pivots on a connected graph with a full branch. -/
def PositivePart := ∀ {Ω h r} {e : Pt h Ω → ℝ}, 0 < h → GraphOK h Ω → 0 < r →
  EitherPivot h Ω r e → ∀ p, 0 < e p

/-- At equal parameters in (0,1), the PMILU form dominates the RILU form. -/
def ComparisonPart := ∀ {Ω h r} {e f : Pt h Ω → ℝ}, 0 < h → GraphOK h Ω → 0 < r → r < 1 →
  IsRILU h Ω r e → IsPMILU h Ω r f → ∀ x, x ⬝ᵥ (M h Ω e *ᵥ x) ≤ x ⬝ᵥ (M h Ω f *ᵥ x)

/-- Weighted Poincaré inequality at one mesh, allowing a factor h^(N/12). -/
def PoincareAt (N : ℕ) (h : ℝ) (Ω : Set (ℝ × ℝ)) (P : ℝ) :=
  ∀ x : Pt h Ω → ℝ, ∃ b : ℝ,
    h ^ ((N:ℝ)/12) * h^2 * (∑ p, a h Ω p * (x p-b)^2) ≤ P * (x ⬝ᵥ (A h Ω *ᵥ x))

/-- Uniform weighted Poincaré inequality on sufficiently fine meshes. -/
def PoincarePart (N : ℕ) := ∀ Ω, SmoothDomain Ω → ∃ P > (0:ℝ), ∃ H > (0:ℝ),
  ∀ h, 0 < h → h < H → PoincareAt N h Ω P

/-- The shifted comparison M ≤ (1+cP)A on the M-orthogonal complement, with factor h^(N/12) on M. -/
def LowerPart (N : ℕ) := ∀ {Ω h c P} {e : Pt h Ω → ℝ},
  0 < h → h < 1 → GraphOK h Ω → 0 < c → PoincareAt N h Ω P →
  EitherPivot h Ω (c*h^2) e → ∀ x, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1:ℝ))) = 0 →
    h ^ ((N:ℝ)/12) * (x ⬝ᵥ (M h Ω e *ᵥ x)) ≤ (1+c*P) * (x ⬝ᵥ (A h Ω *ᵥ x))

/-- RILU controls h^(1+N/12) times the Neumann form for each fixed positive c. -/
def UpperPart (N : ℕ) := ∀ Ω, SmoothDomain Ω → ∀ c : ℝ, 0 < c →
  ∃ U > (0:ℝ), ∃ H > (0:ℝ), ∀ h, 0 < h → h < H → GraphOK h Ω → c*h^2 < 1 →
  ∀ e, IsRILU h Ω (c*h^2) e → ∀ x,
    h ^ ((1:ℝ)+(N:ℝ)/12) * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ U * (x ⬝ᵥ (M h Ω e *ᵥ x))

end NLA.Statements.IE24Planar
end
