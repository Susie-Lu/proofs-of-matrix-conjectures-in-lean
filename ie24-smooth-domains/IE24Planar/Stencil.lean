import IE24Planar.Two
import IE24Planar.Point
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Stencil
open Layer
variable {b : Bool}

/-- Total forward fraction on the integer grid. -/
def forwardSum (Ω : Set (ℝ × ℝ)) (h : ℝ) (b : Bool) (p : Grid) := axialWeight Ω h b p + crossWeight Ω h b p

/-- Weight min(1,8s) for transverse differences. -/
def diffWeight (Ω : Set (ℝ × ℝ)) (h : ℝ) (b : Bool) (p : Grid) := min 1 (8*forwardSum Ω h b p)

/-- First difference along the transverse step. -/
def layerDiff (b : Bool) (X : Grid → ℝ) (p : Grid) := X (p+layerStep b)-X p

/-- Drift of the zero extension divided by the forward mass, zero when the mass vanishes. -/
def forcing (x : Pt h Ω → ℝ) (b : Bool) (p : Grid) :=
  (axialWeight Ω h b p * (extendGrid x p-extendGrid x (p+axialStep b)) +
    crossWeight Ω h b p * (extendGrid x p-extendGrid x (p+crossStep b))) / forwardSum Ω h b p

/-- Weighted square of the transverse difference. -/
def diffEnergy (x : Pt h Ω → ℝ) (b : Bool) (p : Grid) := diffWeight Ω h b p * layerDiff b (extendGrid x) p ^ 2

/-- Transverse flux evaluated at the next difference and local forcing on full pairs, zero
elsewhere. -/
def layerFlux (x : Pt h Ω → ℝ) (b : Bool) (p : Grid) :=
  if axialWeight Ω h b p = 1 ∧ crossWeight Ω h b p = 1 then flux (layerDiff b (extendGrid x) (p+crossStep b)) (forcing x b p)
  else 0

/-- Face conditions for transport, including a full transverse neighbor and a lower bound on its
next-layer weight. -/
structure TransportGeometry (Ω : Set (ℝ × ℝ)) (h : ℝ) (b : Bool) (p : Grid) : Prop where
  hu : 0 < axialWeight Ω h b p
  hv : 0 ≤ crossWeight Ω h b p
  hv' : crossWeight Ω h b p ≤ 1
  hf : 0 < crossWeight Ω h b p → axialWeight Ω h b p = 1
  ht : axialWeight Ω h b (p+layerStep b) = 1 ∧ crossWeight Ω h b (p+layerStep b) = 1
  hb : 2*(crossWeight Ω h b p/forwardSum Ω h b p) ≤ diffWeight Ω h b (p+crossStep b)

/-- Transport geometry together with the degree bound a ≤ 6s. -/
def GoodStencil (b : Bool) (p : Pt h Ω) := TransportGeometry Ω h b p.val ∧ a h Ω p ≤ 6*outMass p

/-- One transverse difference and its flux are bounded by shifted terms plus forty times the
normalized drift energy. -/
lemma transport (x : Pt h Ω → ℝ) (p : Grid) (g : TransportGeometry Ω h b p) :
    diffEnergy x b p + layerFlux x b p ≤ diffEnergy x b (p+crossStep b) + layerFlux x b (p+layerStep b) + 40*(forwardSum Ω h b p*forcing x b p^2) := by
  let X := extendGrid x
  have hs := add_pos_of_pos_of_nonneg g.hu g.hv
  have ht : p+layerStep b+crossStep b = p+axialStep b := by unfold layerStep; abel
  have hy : p+crossStep b+layerStep b = p+axialStep b := by unfold layerStep; abel
  have hw : X (p+layerStep b) = (X (p+axialStep b)+X (p+layerStep b+axialStep b))/2+forcing x b (p+layerStep b) := by
    unfold forcing forwardSum
    rw [g.ht.1,g.ht.2,ht]
    unfold X
    ring
  have hd : layerDiff b X p = crossWeight Ω h b p / forwardSum Ω h b p * layerDiff b X (p+crossStep b) +
      layerDiff b X (p+layerStep b+crossStep b)/2 + forcing x b (p+layerStep b) - forcing x b p := by
    unfold layerDiff
    rw [hy,ht,show p+axialStep b+layerStep b = p+layerStep b+axialStep b by abel]
    exact difference _ _ _ _ _ _ _ _ (reconstruct hs _ _ _) hw
  have hpt := point g.hu g.hv g.hv' g.hf g.hb (min_le_left _ _) (layerDiff b X (p+crossStep b))
    (layerDiff b X (p+layerStep b+crossStep b)) (forcing x b p) (forcing x b (p+layerStep b))
  unfold diffEnergy layerFlux
  rw [ite_eq_left g.ht,show extendGrid x = X by rfl,hd]
  exact hpt

/-- Weighted transverse squares are nonnegative. -/
lemma diffEnergy_nonneg (hh : 0 < h) (x : Pt h Ω → ℝ) (b : Bool) (p : Grid) : 0 ≤ diffEnergy x b p := by
  obtain ⟨i,j,rfl⟩ := xy_repr b p
  unfold diffEnergy diffWeight forwardSum
  rw [axialWeight_xy,crossWeight_xy]
  exact mul_nonneg (le_min one_pos.le (mul_nonneg (by norm_num)
    (add_nonneg (face_nn hh _ _ _) (face_nn hh _ _ _)))) (sq_nonneg _)

/-- The flux on a full or partial pair is nonnegative. -/
lemma layerFlux_nonneg (x : Pt h Ω → ℝ) (b : Bool) (p : Grid) : 0 ≤ layerFlux x b p := by
  unfold layerFlux
  split
  · apply flux_nn
  · exact le_rfl

/-- Both transport quantities vanish off the retained grid. -/
lemma outside (ho : SmoothDomain Ω) (hh : 0 < h) (x : Pt h Ω → ℝ) (b : Bool)
    (p : Grid) (hp : p ∉ retained h Ω) : diffEnergy x b p = 0 ∧ layerFlux x b p = 0 := by
  obtain ⟨i,j,rfl⟩ := xy_repr b p
  have hu : face Ω b h i j = 0 := le_antisymm
    (not_lt.mp fun h1 => hp (face_mem ho hh h1).1) (face_nn hh _ _ _)
  have hv : face Ω (!b) h j i = 0 := by
    have he' : xy (!b) j i = xy b i j := by cases b <;> rfl
    exact le_antisymm (not_lt.mp fun h1 => hp (he' ▸ (face_mem ho hh h1).1)) (face_nn hh _ _ _)
  simp [diffEnergy,layerFlux,diffWeight,forwardSum,axialWeight_xy,crossWeight_xy,hu,hv]
end Stencil
end NLA.Statements.IE24Planar
end
