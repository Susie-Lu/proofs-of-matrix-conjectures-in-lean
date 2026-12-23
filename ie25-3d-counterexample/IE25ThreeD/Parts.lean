import IE25ThreeD.Defs
/-! # Directed energies, scales, trial functions and estimates for the ball -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Matrix Finset Filter
open scoped Classical Topology
variable {h : ℝ}

/-- Weight directed from the earlier to the later vertex. -/
def forward (p q : Pt h) := if Before p q then w h p.val q.val else 0

/-- Sum of outgoing face weights. -/
def outMass (p : Pt h) := ∑ q, forward p q

/-- Excess of the pivot over outgoing mass. -/
def surplusK (e : Pt h → ℝ) (p : Pt h) := e p - outMass p

/-- Fraction of the pivot left after subtracting outgoing mass. -/
def normZ (e : Pt h → ℝ) (p : Pt h) := surplusK e p / e p

/-- Perturbation of the diagonal, zero at the first vertex. -/
def inj (r : ℝ) (p : Pt h) := if ∀ q, ¬ Before q p then 0 else r * a h p

/-- Weighted squared differences on outgoing edges. -/
def edgeEnergy (x : Pt h → ℝ) (p : Pt h) := ∑ q, forward p q * (x p - x q)^2

/-- Weighted sum of successor values. -/
def neighborSum (x : Pt h → ℝ) (p : Pt h) := ∑ q, forward p q * x q

/-- Weighted outgoing differences, source minus successor. -/
def drift (x : Pt h → ℝ) (p : Pt h) := outMass p * x p - neighborSum x p

/-- Neumann quadratic form. -/
def qa (x : Pt h → ℝ) := x ⬝ᵥ (A h *ᵥ x)

/-- Preconditioner quadratic form. -/
def qm (e x : Pt h → ℝ) := x ⬝ᵥ (M h e *ᵥ x)

/-- Positivity, upper bounds and transport of the pivot surplus. -/
def PivotPart := ∀ {h r : ℝ}, 0 < h → h < 1/2 → 0 < r → ∀ {e : Pt h → ℝ},
  IsPMILU h r e → ∀ p, 0 < e p ∧ outMass p ≤ e p ∧ e p ≤ (1+r)*a h p ∧
    surplusK e p = inj r p + ∑ q, forward q p * normZ e q ∧
    0 ≤ normZ e p ∧ normZ e p ≤ 1

/-- Row identities for the two energies and conservation of injected mass. -/
def EnergyPart := ∀ {h r : ℝ}, 0 < h → h < 1/2 → 0 < r → ∀ {e : Pt h → ℝ},
  IsPMILU h r e →
  M h e *ᵥ (fun _ => 1) = inj r ∧ (∑ p, surplusK e p ^ 2 / e p) = ∑ p : Pt h, inj r p ∧
  ∀ x, qa x = ∑ p, edgeEnergy x p ∧
    qm e x = (∑ p, normZ e p * edgeEnergy x p) + (∑ p, drift x p ^ 2 / e p) +
      ∑ p, inj r p * x p ^ 2

/-- Definiteness in the energy comparison and a unit quotient on the positive subspace. -/
def WitnessPart := ∀ {h r : ℝ}, 0 < h → h < 1/2 → 0 < r → ∀ {e : Pt h → ℝ},
  IsPMILU h r e → (∀ x, 0 ≤ qm e x ∧ (qm e x = 0 → qa x = 0)) ∧
    ∃ y, (∀ z, A h *ᵥ z = 0 → z ⬝ᵥ (M h e *ᵥ y) = 0) ∧ 0 < qa y ∧ qa y = qm e y

/-- Common scale t with h = t²⁰ for positive mesh width. -/
def root20 (h : ℝ) := h ^ ((1:ℝ)/20)

/-- Longitudinal scale t². -/
def δ (h : ℝ) := root20 h ^ 2

/-- Amplitude variation scale t¹². -/
def lam (h : ℝ) := root20 h ^ 12

/-- Phase scale t⁷. -/
def theta (h : ℝ) := root20 h ^ 7

/-- Transverse width t⁵. -/
def width (h : ℝ) := root20 h ^ 5

/-- Penetration depth t⁸. -/
def ell (h : ℝ) := root20 h ^ 8

/-- Thickness t¹⁶ of the boundary strip. -/
def strip (h : ℝ) := root20 h ^ 16

/-- Effective number of cells in the trial region. -/
def volW (h : ℝ) := δ h * width h * ell h / h^3

/-- Unnormalized coordinate along the sum of the three forward directions. -/
def layer (p : Pt h) := ((p.val.1:ℝ)+p.val.2.1+p.val.2.2)*h

/-- Unit coordinate along the forward diagonal. -/
def u (p : Pt h) := ((p.val.1:ℝ) + p.val.2.1 + p.val.2.2)*h / Real.sqrt 3

/-- Normal coordinate along the unit vector proportional to (−2,1,1). -/
def xi (p : Pt h) := (-2*(p.val.1:ℝ) + p.val.2.1 + p.val.2.2)*h / Real.sqrt 6

/-- Tangential coordinate in the direction (0,1,−1). -/
def v (p : Pt h) := ((p.val.2.1:ℝ) - p.val.2.2)*h / Real.sqrt 2

/-- Normal coordinate of the spherical boundary over the tangent plane. -/
def chart (p : Pt h) := Real.sqrt (1-u p^2-v p^2)

/-- Signed distance to the chart along the normal coordinate. -/
def depth (p : Pt h) := chart p - xi p

/-- Spherical cap of normal thickness Dδ². -/
def cap (D : ℝ) (p : Pt h) := 1-D*δ h^2 ≤ xi p

/-- Enlarged support including sources of edges entering the trial support. -/
def window (p : Pt h) := cap 20 p ∧ 3*δ h/4 ≤ u p ∧ u p ≤ 9*δ h/4 ∧ |v p| ≤ 2*width h

/-- A cube entirely inside the open ball. -/
def full (p : Pt h) := cell h p.val ⊆ Ball

/-- Region of uniform positive amplitude. -/
def innerBox (p : Pt h) := 7*δ h/5 ≤ u p ∧ u p ≤ 8*δ h/5 ∧ |v p| ≤ width h/3 ∧
    ell h ≤ depth p ∧ depth p ≤ 2*ell h

/-- Exponential envelope at the positive part of the depth. -/
def env (p : Pt h) := Real.exp (-(max (depth p) 0) / (100 * ell h))

/-- Piecewise linear longitudinal cutoff on [2,3]. -/
def tent (x : ℝ) := max 0 (min (x-2) (3-x))

/-- Squared positive part of the transverse parabola. -/
def bump (x : ℝ) := (max 0 (1-x^2))^2

/-- Derivative of the clipped polynomial. -/
def slopeB (x : ℝ) := -4*x*max 0 (1-x^2)

/-- Layer measured in units of δ. -/
def axial (p : Pt h) := layer p / δ h

/-- Transverse coordinate measured in units of the trial width. -/
def sideV (p : Pt h) := v p / width h

/-- Exponent from the parabolic approximation of the boundary. -/
def exponentW (p : Pt h) := (xi p-1+layer p^2/6)/(2*axial p*ell h)

/-- Exponential weight truncated at the cap of thickness 10δ². -/
def waveAmp (p : Pt h) := if cap 10 p then Real.exp (exponentW p) else 0

/-- Real amplitude common to the two components. -/
def amp (p : Pt h) := tent (axial p) * bump (sideV p) * waveAmp p

/-- Cosine component of the trial vector. -/
def trialC (p : Pt h) := amp p * Real.cos (theta h * v p / h)

/-- Sine component of the trial vector. -/
def trialS (p : Pt h) := amp p * Real.sin (theta h * v p / h)

/-- Combined Neumann energy. -/
def trialA (h : ℝ) := qa (trialC (h:=h)) + qa (trialS (h:=h))

/-- Combined row edge energy. -/
def bothQ (p : Pt h) := edgeEnergy trialC p + edgeEnergy trialS p

/-- Sum of squared outgoing differences of the two components. -/
def bothG (p : Pt h) := drift trialC p ^ 2 + drift trialS p ^ 2

/-- Injection cost of the trial pair. -/
def massCost (r h : ℝ) := ∑ p : Pt h, inj r p * (trialC p ^ 2 + trialS p ^ 2)

/-- Squared drift cost on a set of rows. -/
def driftCost (e : Pt h → ℝ) (P : Pt h → Prop) :=
  ∑ p ∈ univ.filter P, bothG p / e p

/-- Surplus contribution on a set of rows. -/
def surCost (e : Pt h → ℝ) (P : Pt h → Prop) :=
  ∑ p ∈ univ.filter P, normZ e p * bothQ p

/-- Dominance of the first forward face and relative balance of the other two in a cap. -/
def FacesPart := ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  ∀ p : Pt h, cap D p → 0 < outMass p ∧ wY h p.val ≤ wX h p.val ∧
    wZ h p.val ≤ wX h p.val ∧ |wY h p.val - wZ h p.val| ≤ K*outMass p*|v p|

/-- Local bound on the sum of squared surpluses divided by pivots. -/
def LossPart := ∀ D c : ℝ, 0 < D → 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  ∀ e, IsPMILU h (c*h^2) e →
    (∑ p ∈ univ.filter (fun p : Pt h => cap D p ∧ |v p| ≤ 2*width h),
      surplusK e p ^ 2 / e p) ≤ K / h * δ h^3 * width h

/-- Normalized surplus is of order at most hδ on the inflow side. -/
def InflowPart := ∀ D c : ℝ, 0 < D → 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  ∀ e, IsPMILU h (c*h^2) e → ∀ p, cap D p → u p ≤ -δ h/4 → normZ e p ≤ K*h*δ h

/-- The same hδ estimate in the window beyond the strip. -/
def OutflowPart := ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  ∀ e, IsPMILU h (c*h^2) e → ∀ p, window p → strip h ≤ depth p → normZ e p ≤ K*h*δ h

/-- Envelope, inner lower bound, edge variation, drift cancellation and support. -/
def AmplitudePart := ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ p : Pt h,
  |amp p| ≤ K * env p ∧ (innerBox p → 1/K ≤ amp p) ∧
  (∀ q, 0 < forward p q → |amp p - amp q| ≤ K*lam h*env p) ∧
  (full p → |drift amp p + theta h ^ 2 / 2 * amp p| ≤ K*(h/δ h)*env p) ∧
  (¬window p → amp p = 0 ∧ ∀ q, 0 < forward p q → amp q = 0)

/-- Cardinality of a set of retained points as a real number. -/
def countW (P : Pt h → Prop) : ℝ := (univ.filter P).card

/-- Upper counts for the window, cut cells and strip, and a lower count for the inner box. -/
def CountsPart := ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  (∑ p ∈ univ.filter (window (h:=h)), env p ^ 2) ≤ K * volW h ∧
  countW (fun p : Pt h => window p ∧ ¬full p) ≤ K*δ h*width h/h^2 ∧
  countW (fun p : Pt h => window p ∧ depth p < strip h) ≤ K*δ h*width h*strip h/h^3 ∧
  volW h/K ≤ countW (innerBox (h:=h))

/-- Lower bound for combined energy and upper bound for each row. -/
def EdgePart := ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
  theta h ^ 2 * volW h / K ≤ trialA h ∧ ∀ p : Pt h, bothQ p ≤ K*outMass p*theta h^2*env p^2

/-- Eventual cost relative to combined Neumann energy with a prescribed power of t. -/
def BoundCost (c : ℝ) (j : ℕ) (f : ∀ h : ℝ, (Pt h → ℝ) → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ e, IsPMILU h (c*h^2) e →
    f h e ≤ K * root20 h ^ j * trialA h

/-- Full and cut drift costs each have relative order at most t²². -/
def ResidualPart := ∀ c : ℝ, 0 < c →
  BoundCost c 22 (fun _ e => driftCost e full) ∧
  BoundCost c 22 (fun _ e => driftCost e (fun p => ¬full p))

/-- Injection cost has relative order at most t²⁶. -/
def MassPart := ∀ c : ℝ, 0 < c → BoundCost c 26 (fun h _ => massCost (c*h^2) h)

/-- Deep and strip surplus costs each have relative order at most t²². -/
def SurplusPart := ∀ c : ℝ, 0 < c →
  BoundCost c 22 (fun h e => surCost e (fun p => strip h ≤ depth p)) ∧
  BoundCost c 22 (fun h e => surCost e (fun p => ¬strip h ≤ depth p))

end NLA.Statements.IE25ThreeD
end
