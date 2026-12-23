import IE24Planar.Core
import IE24Planar.Comparison
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric

/-- Hypotheses for the RILU estimates on a smooth domain with a connected, branching grid and 0 < r
< 1. -/
structure Run (h : ℝ) (Ω : Set (ℝ × ℝ)) (r : ℝ) (e : Pt h Ω → ℝ) : Prop where
  domain : SmoothDomain Ω
  mesh : 0 < h
  graph : GraphOK h Ω
  pos : 0 < r
  small : r < 1
  scheme : IsRILU h Ω r e

/-- Sum of squares weighted by the cell degrees. -/
def mass (x : Pt h Ω → ℝ) := ∑ p, a h Ω p * x p ^ 2

/-- Symmetric face fraction between retained points. -/
def weight (p q : Pt h Ω) := w h Ω p.val q.val

/-- Undirected weights are nonnegative on a positive mesh. -/
lemma weight_nn (hh : 0 < h) (p q : Pt h Ω) : 0 ≤ weight p q := by
  rw [weight,← forward_add_reverse]
  exact add_nonneg (forward_nonneg hh _ _) (forward_nonneg hh _ _)

/-- Summing squared jumps over both orientations gives twice the Neumann energy. -/
lemma double_energy (x : Pt h Ω → ℝ) :
    ∑ p, ∑ q, weight p q * (x p-x q)^2 = 2 * (x ⬝ᵥ (A h Ω *ᵥ x)) := by
  simp only [weight,← forward_add_reverse,add_mul,sum_add_distrib,A_energy,edgeEnergy,two_mul]
  rw [sum_comm (f := fun p q => forward q p * (x p-x q)^2)]
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sub_sq_comm]

/-- Summing the weighted squares at opposite endpoints recovers the degree mass. -/
lemma collect_mass (x : Pt h Ω → ℝ) : ∑ p, ∑ q, weight p q * x q^2 = mass x := by
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul,a]
  congr 1
  exact sum_congr rfl fun p _ => w_symm _ _

/-- Two distinct outgoing edges have combined weight at most the outgoing mass. -/
lemma branch_lower (hh : 0 < h) {p q z : Pt h Ω} (hne : p ≠ z) :
    forward q p + forward q z ≤ outMass q := by
  rw [← sum_pair hne (f := forward q)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => forward_nonneg hh _ _)

/-- A core cell has a unit incoming edge from a predecessor with outgoing mass at least two. -/
lemma core_branch (ho : SmoothDomain Ω) (hh : 0 < h) (p : Pt h Ω) (hp : Reach 0 p) :
    ∃ q, forward q p = 1 ∧ 2 ≤ outMass q := by
  let i := p.val.1
  let j := p.val.2
  rw [Reach] at hp
  have h1 : face Ω false h (i-1) j = 1 := by
    rw [left_face]
    apply full_frac hh
    intro t ht
    apply hp
    change dist (xy false (i*h-h/2) t) (xy false (i*h) (j*h)) < 4*h
    rw [xy_dist,max_lt_iff,abs_lt,abs_lt]
    obtain ⟨_,_⟩ := Set.mem_Icc.mp ht
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  have h2 : face Ω true h j (i-1) = 1 := by
    apply full_frac hh
    intro t ht
    apply hp
    change dist (xy true (j*h+h/2) t) (xy true (j*h) (i*h)) < 4*h
    rw [xy_dist,max_lt_iff,abs_lt,abs_lt]
    obtain ⟨ht1,ht2⟩ := Set.mem_Icc.mp ht
    push_cast at ht1 ht2
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  let q : Pt h Ω := ⟨_,(face_mem ho hh (one_pos.trans_eq h1.symm)).1⟩
  let z : Pt h Ω := ⟨_,(face_mem ho hh (one_pos.trans_eq h2.symm)).2⟩
  have hq : forward q p = 1 := (face_forward (b := false) (i := i-1) (j := j)
    rfl (by rw [sub_add_cancel]; rfl)).trans h1
  have hz : forward q z = 1 := (face_forward (b := true) (i := j) (j := i-1) rfl rfl).trans h2
  have hne : p ≠ z := by
    intro he
    have ht : i = i-1 := congrArg (fun u : Pt h Ω => u.val.1) he
    omega
  exact ⟨q,hq,by linarith [branch_lower (q := q) hh hne]⟩

namespace Run
variable (g : Run h Ω r e)
include g

/-- Each RILU pivot is strictly positive. -/
lemma pivot_positive (p) : 0 < e p := pivot_pos g.mesh g.graph g.pos (.inl g.scheme) p

/-- Each RILU pivot covers the outgoing mass. -/
lemma outMass_le_pivot (p) : outMass p ≤ e p := surplus g.mesh g.pos (.inl g.scheme) p

/-- The RILU pivot is at most the weighted degree when r < 1. -/
lemma pivot_le_degree (p) : e p ≤ a h Ω p := by
  rw [rilu_eq g.mesh g.scheme p]
  apply sub_le_self
  refine sum_nonneg fun q _ => mul_nonneg (div_nonneg (forward_nonneg g.mesh q p) (g.pivot_positive q).le) ?_
  linarith [forward_nonneg g.mesh q p,mul_le_mul_of_nonneg_right g.small.le (sub_nonneg.mpr (forward_le_outMass g.mesh q p))]

/-- The RILU diagonal residual is nonnegative. -/
lemma residual_nonneg (p) : 0 ≤ residual e p := by
  rw [rilu_residual g.mesh g.pivot_positive g.scheme]
  exact sum_nonneg fun q _ => div_nonneg (mul_nonneg g.pos.le
    (mul_nonneg (forward_nonneg g.mesh q p) (sub_nonneg.mpr (forward_le_outMass g.mesh q p)))) (g.pivot_positive q).le

/-- The RILU quadratic form is nonnegative. -/
lemma M_nn (x : Pt h Ω → ℝ) : 0 ≤ x ⬝ᵥ (M h Ω e *ᵥ x) := by
  rw [M_energy]
  exact sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (g.pivot_positive p).le

/-- Each outgoing edge energy is nonnegative. -/
lemma Q_nn (x : Pt h Ω → ℝ) (p) : 0 ≤ edgeEnergy x p :=
  sum_nonneg fun q _ => mul_nonneg (forward_nonneg g.mesh p q) (sq_nonneg _)

/-- Each surplus and drift contribution to the RILU form is nonnegative. -/
lemma row_nn (x : Pt h Ω → ℝ) (p) : 0 ≤ rowEnergy e x p :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (g.outMass_le_pivot p)) (g.Q_nn x p)) (sq_nonneg _))
    (g.pivot_positive p).le

/-- The residual diagonal form is bounded by the RILU form. -/
lemma residual_le (x : Pt h Ω → ℝ) :
    ∑ p, residual e p * x p ^ 2 ≤ x ⬝ᵥ (M h Ω e *ᵥ x) := by
  rw [energy_eq g.pivot_positive]
  exact le_add_of_nonneg_left (sum_nonneg fun p _ => g.row_nn x p)

/-- At a core point the RILU residual is at least r/4. -/
lemma core_residual (p : Pt h Ω) (hp : Reach 0 p) : r/4 ≤ residual e p := by
  obtain ⟨q,hq,hs⟩ := core_branch g.domain g.mesh p hp
  rw [rilu_residual g.mesh g.pivot_positive g.scheme]
  apply le_trans _ (single_le_sum (f := fun q => r*(forward q p*(outMass q-forward q p))/e q)
    (fun q _ => div_nonneg (mul_nonneg g.pos.le (mul_nonneg (forward_nonneg g.mesh q p)
      (sub_nonneg.mpr (forward_le_outMass g.mesh q p)))) (g.pivot_positive q).le) (mem_univ q))
  rw [hq,le_div_iff₀ (g.pivot_positive q)]
  linarith [mul_le_mul_of_nonneg_left ((g.pivot_le_degree q).trans (degree_bound g.domain g.mesh q)) g.pos.le,
    mul_le_mul_of_nonneg_left hs g.pos.le]
end Run
end NLA.Statements.IE24Planar
end
