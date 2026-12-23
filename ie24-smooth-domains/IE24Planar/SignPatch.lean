import IE24Planar.Localize
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric
variable {z : ℝ × ℝ} {δ R c : ℝ}

/-- The sum of squared drifts divided by pivots is at most M. -/
lemma Run.mean_energy (g : Run h Ω r e) (x : Pt h Ω → ℝ) :
    ∑ p, drift x p ^ 2 / e p ≤ x ⬝ᵥ (M h Ω e *ᵥ x) := by
  apply le_trans _ (energy_le g.mesh g.graph g.pos (.inl g.scheme) x)
  refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (g.pivot_positive p).le
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (g.outMass_le_pivot p)) (g.Q_nn x p))

/-- Nonpositive imbalance on the support gives hA bounded by the augmented energy. -/
lemma Run.inflow_estimate (g : Run h Ω r e) (x : Pt h Ω → ℝ)
    (hs : ∀ p, x p ≠ 0 → imbalance p ≤ 0) :
    h*(x ⬝ᵥ (A h Ω *ᵥ x)) ≤ total e x := by
  have hneg : ∑ p, (a h Ω p - 2*outMass p)*x p ^ 2 ≤ 0 := by
    refine sum_nonpos fun p _ => ?_
    by_cases hp : x p = 0
    · simp [hp]
    exact mul_nonpos_of_nonpos_of_nonneg (hs p hp) (sq_nonneg _)
  rw [imbalance_identity] at hneg
  have hi (p) : h*2*(x p*drift x p) ≤ drift x p ^ 2/e p+h^2*(a h Ω p*x p^2) := by
    have hl : h*2*(x p*drift x p) - h^2*(e p*x p^2) ≤ drift x p ^ 2/e p := by
      rw [le_div_iff₀ (g.pivot_positive p)]
      linarith only [sq_nonneg (drift x p-h*e p*x p)]
    linarith only [hl,mul_le_mul_of_nonneg_right (g.pivot_le_degree p) (sq_nonneg (h*x p))]
  have ht := sum_le_sum (s := univ) fun p _ => hi p
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ht
  unfold total mass
  linarith only [ht,g.mean_energy x,mul_nonpos_of_nonneg_of_nonpos g.mesh.le hneg]

/-- A ball with nonpositive imbalance admits the local estimate with constant one. -/
lemma inflow_patch (hR : 0 < R) (hd : ∀ h, 0 < h → h < R → ∀ p : Pt h Ω,
    dist (posn h p.val) z < R → imbalance p ≤ 0) : PatchBound Ω c z := by
  refine ⟨R,hR,1,one_pos,R,hR,?_⟩
  intro h hh hs e g y hy
  rw [one_mul]
  exact g.inflow_estimate y (fun p hp => hd h hh hs p (hy p hp))

/-- A tail at least h beyond the support ball contributes no outgoing energy. -/
lemma tail_zero (hh : 0 < h) {x : Pt h Ω → ℝ} (hy : SupportedAt z δ x)
    (p : Pt h Ω) (hp : δ+h ≤ dist (posn h p.val) z) : edgeEnergy x p = 0 := by
  have h0 : x p = 0 := by by_contra hn; linarith [hy p hn]
  refine sum_eq_zero fun q _ => ?_
  rcases (forward_nonneg hh p q).eq_or_lt with hz|hw
  · rw [← hz,zero_mul]
  have h1 : x q = 0 := by
    by_contra hn
    linarith [hy q hn,forward_dist hh hw,dist_triangle (posn h p.val) (posn h q.val) z]
  simp [h0,h1]

/-- Nonnegative imbalance and injection at least one sixth of outgoing mass imply the local
estimate. -/
lemma outflow_patch (hc : 0 < c) (hR : 0 < R) (hd : ∀ h, 0 < h → h < R → ∀ p : Pt h Ω,
    dist (posn h p.val) z < R → 0 ≤ imbalance p ∧ outMass p ≤ 6*injected p) :
    PatchBound Ω c z := by
  let γ := c*barrierRadius c (R/4)/96
  have hγ : 0 < γ := by unfold γ barrierRadius; positivity
  refine ⟨R/4,by positivity,1/γ,by positivity,min (R/4) (barrierRadius c (R/4)/2),
    by unfold barrierRadius; positivity,?_⟩
  intro h hh ht e g x hx
  rw [lt_min_iff] at ht
  have h1 (p : Pt h Ω) : γ*h*edgeEnergy x p ≤ rowEnergy e x p := by
    by_cases hp : R/4+h ≤ dist (posn h p.val) z
    · rw [tail_zero hh hx p hp,mul_zero]; exact g.row_nn _ _
    have hb := barrier c (R/4) hc (by positivity) g ht.2 p (by
      intro q hq
      exact hd h hh (by linarith [ht.1]) q (by
        linarith [ht.1,dist_triangle (posn h q.val) (posn h p.val) z]))
    apply (mul_le_mul_of_nonneg_right hb (g.Q_nn x p)).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (g.pivot_positive p).le
  rw [A_energy,one_div,inv_mul_eq_div,le_div_iff₀ hγ,mul_comm _ γ,← mul_assoc,mul_sum]
  exact (sum_le_sum (fun p _ => h1 p)).trans
    ((energy_le hh g.graph g.pos (.inl g.scheme) x).trans (g.M_le x))
end NLA.Statements.IE24Planar
end
