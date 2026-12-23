import IE24Planar.Interior
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology
variable {b : Bool} {X Y R σ E : ℝ} {F : ℤ × ℤ → ℝ}

/-- Every point of the closure admits a signed inward cone, including points in interior balls. -/
lemma collar_chart (ho : SmoothDomain Ω) {z : ℝ × ℝ} (hz : z ∈ closure Ω) :
    ∃ b σ X Y R, z = xy b X Y ∧ (σ = (-1:ℝ) ∨ σ = 1) ∧ 0 < R ∧ InCone Ω b σ X Y R := by
  by_cases hm : z ∈ Ω
  · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (domain_open ho) z hm
    refine ⟨false,1,z.1,z.2,r,rfl,.inr rfl,hr,?_⟩
    intro x y u v _ _ hu hv _ _
    apply hb
    change dist (xy false u v) (xy false z.1 z.2) < r
    rw [xy_dist]; exact max_lt hu hv
  exact inward_cone ho hz hm

/-- Translating half a box radius inward puts a ball of radius R/8 inside the domain. -/
lemma cone_ball (hz : xy b X Y ∈ closure Ω) (hs : σ = -1 ∨ σ = 1) (hr : 0 < R)
    (hc : InCone Ω b σ X Y R) : ball (xy b (X+σ*R/2) Y) (R/8) ⊆ Ω := by
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz (R/32) (by positivity)
  obtain ⟨x,y,rfl⟩ := xy_repr b w
  intro p hp
  obtain ⟨u,v,rfl⟩ := xy_repr b p
  rw [dist_comm,xy_dist,max_lt_iff,abs_lt,abs_lt] at hd
  rw [mem_ball,xy_dist,max_lt_iff,abs_lt,abs_lt] at hp
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hd
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hp
  apply hc x y u v _ _ _ _ hw
  · rw [show 2*|v-y| = |2*(v-y)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],abs_le]
    rcases hs with rfl|rfl <;> constructor <;> linarith
  all_goals rw [abs_lt]; rcases hs with rfl|rfl <;> constructor <;> linarith

/-- The axial leg to the translated inner ball has length at most R and crosses only inward faces in
the box. -/
lemma axial_bounds (hh : 0 < h) (hs : σ = -1 ∨ σ = 1)
    {i k : ℤ} (hi : |i*h-X| < R/16) (hk : |k*h-(X+σ*R/2)| < R/16) :
    |i*h-k*h| ≤ R ∧ ∀ l ∈ betweenI i k, |l*h+h/2-X| < R ∧ h/2 ≤ σ*(l*h+h/2-i*h) := by
  rw [abs_lt] at hi hk
  obtain ⟨_,_⟩ := hi
  obtain ⟨_,_⟩ := hk
  constructor
  · rw [abs_le]
    rcases hs with rfl|rfl <;> constructor <;> linarith
  intro l hl
  rw [abs_lt]
  rcases between_bounds hh hl with ⟨_,_⟩|⟨_,_⟩ <;> rcases hs with rfl|rfl <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

end NLA.Statements.IE24Planar
end
