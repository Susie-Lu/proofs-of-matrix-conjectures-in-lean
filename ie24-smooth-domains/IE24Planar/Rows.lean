import IE24Planar.Stencil
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Stencil
variable {b : Bool} {z : ℝ × ℝ} {δ : ℝ}

/-- Six times squared drift over pivot, bounding normalized drift energy on a good stencil. -/
def driftCost (e x : Pt h Ω → ℝ) (p : Pt h Ω) := 6*(drift x p^2 / e p)

/-- At a good tail the transport error is at most 40G and outgoing energy is at most G plus the
shifted square. -/
lemma transport_and_energy (g : Run h Ω r e) (x : Pt h Ω → ℝ) (p : Pt h Ω) (hg : GoodStencil b p) :
    diffEnergy x b p.val + layerFlux x b p.val ≤ diffEnergy x b (p.val+crossStep b) + layerFlux x b (p.val+layerStep b) + 40*driftCost e x p ∧
    edgeEnergy x p ≤ driftCost e x p + diffEnergy x b (p.val+crossStep b) := by
  have hs : 0 < forwardSum Ω h b p.val := add_pos_of_pos_of_nonneg hg.1.hu hg.1.hv
  have he : e p ≤ 6*forwardSum Ω h b p.val := by
    have ha := (g.pivot_le_degree p).trans hg.2
    rw [outMass_eq g.domain g.mesh b] at ha
    exact ha
  have hd : drift x p = axialWeight Ω h b p.val * (x p-extendGrid x (p.val+axialStep b)) +
      crossWeight Ω h b p.val * (x p-extendGrid x (p.val+crossStep b)) := by
    have hn := forward_sum g.domain g.mesh b p (extendGrid x)
    simp only [extend_eq] at hn
    rw [drift,neighborSum,hn,outMass_eq g.domain g.mesh b]; ring
  have hη : forcing x b p.val = drift x p / forwardSum Ω h b p.val := by rw [hd,forcing,extend_eq]
  have hG : drift x p^2 / forwardSum Ω h b p.val ≤ driftCost e x p := by
    rw [driftCost,← mul_div_assoc,div_le_div_iff₀ hs (g.pivot_positive p)]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (drift x p))]
  constructor
  · apply (transport x p.val hg.1).trans
    gcongr
    rw [hη, show forwardSum Ω h b p.val * (drift x p / forwardSum Ω h b p.val)^2 =
      drift x p ^ 2 / forwardSum Ω h b p.val by field_simp]
    exact hG
  have hb : axialWeight Ω h b p.val * crossWeight Ω h b p.val / forwardSum Ω h b p.val ≤ diffWeight Ω h b (p.val+crossStep b) := by
    apply le_trans _ hg.1.hb
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs.le
    rcases hg.1.hv.eq_or_lt with h|h
    · rw [← h]; simp
    rw [hg.1.hf h]; linarith
  have hq := forward_sum g.domain g.mesh b p (fun q => (x p-extendGrid x q)^2)
  simp only [extend_eq] at hq
  rw [edgeEnergy,hq,diffEnergy,layerDiff,show p.val+crossStep b+layerStep b=p.val+axialStep b by unfold layerStep; abel]
  apply le_trans (Layer.variance_bound hs hb _ _ _)
  apply add_le_add_left
  rw [hd] at hG
  exact hG

/-- Two mesh widths beyond the support radius the transverse square and flux both vanish. -/
lemma distant (hh : 0 < h) {x : Pt h Ω → ℝ} (hx : SupportedAt z δ x)
    (p : Grid) (hp : δ+2*h ≤ dist (posn h p) z) (b : Bool) :
    diffEnergy x b p = 0 ∧ layerFlux x b p = 0 := by
  have hz (q : Grid) (hq : dist (posn h q) (posn h p) ≤ 2*h) : extendGrid x q = 0 := by
    unfold extendGrid
    split
    next hm =>
      by_contra hn
      have ht := hx ⟨q,hm⟩ hn
      simp only at ht
      linarith [dist_triangle (posn h p) (posn h q) z,dist_comm (posn h p) (posn h q)]
    next => rfl
  have hz0 := hz p (by rw [dist_self]; positivity)
  have ht := hz (p+layerStep b) (by
    cases b <;> simp [layerStep,axialStep,crossStep,xy,posn,Prod.dist_eq,Real.dist_eq,abs_le] <;>
      constructor <;> constructor <;> linarith)
  have he := hz (p+axialStep b) (by
    cases b <;> simp [axialStep,xy,posn,Prod.dist_eq,Real.dist_eq,abs_le] <;>
      repeat' first | constructor | linarith)
  have hn := hz (p+crossStep b) (by
    cases b <;> simp [crossStep,xy,posn,Prod.dist_eq,Real.dist_eq,abs_le] <;>
      repeat' first | constructor | linarith)
  simp [diffEnergy,layerDiff,layerFlux,forcing,show p+crossStep b+layerStep b=p+axialStep b by unfold layerStep; abel,hz0,he,hn,ht,Layer.flux]
end Stencil

end NLA.Statements.IE24Planar
end
