import IE24Planar.Rows
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Stencil

/-- Summing a nonnegative weighted array supported on retained points can only decrease under a
translated restriction. -/
lemma shift (v : Grid) (F : Grid → ℝ) (hf : ∀ p, p ∉ retained h Ω → F p = 0)
    (w : Grid → ℝ) (hw : ∀ p : Pt h Ω, 0 ≤ w p.val * F p.val) :
    ∑ p : Pt h Ω, w (p.val+v) * F (p.val+v) ≤ ∑ p : Pt h Ω, w p.val * F p.val := by
  let S := univ.filter (fun p : Pt h Ω => p.val+v ∈ retained h Ω)
  let f (p : ↥S) : Pt h Ω := ⟨p.val.val+v,(mem_filter.mp p.property).2⟩
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (by
    intro p _ hn
    rw [hf _ (by simpa [S] using hn),mul_zero]),← sum_attach]
  apply sum_le_sum_of_injOn f _ (subset_univ _)
  · intro p _; exact le_rfl
  · exact fun p _ _ => hw p
  · intro p _ q _ he
    exact Subtype.ext (Subtype.ext (add_right_cancel (show p.val.val+v=q.val.val+v from
      congrArg Subtype.val he)))

/-- Affine layer weight B+h(i+j), invariant under transverse steps. -/
def level (B h : ℝ) (p : Grid) := B + p.1*h + p.2*h

/-- A bounded domain admits a fixed B with layer weights between h and 2B on every mesh finer than
one. -/
lemma levels (ho : SmoothDomain Ω) :
    ∃ B > (0:ℝ), ∀ h : ℝ, 0 < h → h < 1 → ∀ p : Pt h Ω,
      h ≤ level B h p.val ∧ level B h p.val ≤ 2*B := by
  obtain ⟨R,hR⟩ := ho.1.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨z,hz⟩ := ho.2.1.1
  have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hz))
  refine ⟨2*R+3,by positivity,?_⟩
  intro h hh hs p
  obtain ⟨u,hu,hm⟩ := (mem_retained_iff ho.1 hh p.val).mp p.property
  have hd : dist (posn h p.val) 0 ≤ R+1 := by
    linarith [cell_dist hu,Metric.mem_closedBall.mp (hR hm),dist_triangle (posn h p.val) u 0]
  simp only [Prod.dist_eq,posn,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_le_iff,abs_le] at hd
  unfold level
  constructor <;> linarith

variable {b : Bool}

/-- Summing the transport inequality with affine weights yields h ΣD ≤ 80B ΣG. -/
lemma sum_step (g : Run h Ω r e) (x : Pt h Ω → ℝ) {B : ℝ}
    (hb : ∀ p : Pt h Ω, h ≤ level B h p.val ∧ level B h p.val ≤ 2*B)
    (hd : ∀ p : Pt h Ω, diffEnergy x b p.val + layerFlux x b p.val ≤
      diffEnergy x b (p.val+crossStep b) + layerFlux x b (p.val+layerStep b) + 40*driftCost e x p) :
    h * ∑ p : Pt h Ω, diffEnergy x b p.val ≤ 80*B * ∑ p, driftCost e x p := by
  let w := level B h
  have wp (p : Pt h Ω) : 0 ≤ w p.val := g.mesh.le.trans (hb p).1
  have hT (p : Grid) : w (p+layerStep b) = w p := by
    cases b <;> simp [w,level,layerStep,axialStep,crossStep,xy] <;> ring
  have hN (p : Grid) : w (p+crossStep b)-h = w p := by
    cases b <;> simp [w,level,crossStep,xy] <;> ring
  have h1 := shift (h := h) (Ω := Ω) (layerStep b) (layerFlux x b) (fun p hp =>
    (outside g.domain g.mesh x b p hp).2) w (fun p => mul_nonneg (wp p) (layerFlux_nonneg _ _ _))
  have h2 := shift (h := h) (Ω := Ω) (crossStep b) (diffEnergy x b) (fun p hp =>
    (outside g.domain g.mesh x b p hp).1) (fun q => w q-h)
    (fun p => mul_nonneg (sub_nonneg.mpr (hb p).1) (diffEnergy_nonneg g.mesh _ _ _))
  simp only [hT] at h1
  simp only [hN,sub_mul,sum_sub_distrib,← mul_sum] at h2
  have hi (p : Pt h Ω) :
      w p.val * (diffEnergy x b p.val + layerFlux x b p.val) ≤
        w p.val * (diffEnergy x b (p.val+crossStep b)+layerFlux x b (p.val+layerStep b)) + 80*B*driftCost e x p := by
    apply (mul_le_mul_of_nonneg_left (hd p) (wp p)).trans
    rw [mul_add,← mul_assoc]
    have hG : 0 ≤ driftCost e x p := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (g.pivot_positive p).le)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by unfold w; linarith [(hb p).2]) hG)
  have ht := sum_le_sum (s := univ) fun p _ => hi p
  simp only [mul_add,sum_add_distrib,← mul_sum] at ht
  linarith only [ht,h1,h2]

/-- The transport geometry throughout a ball gives a local estimate with constant 6(1+80B). -/
theorem grazing_patch (ho : SmoothDomain Ω) {z : ℝ × ℝ} {R c : ℝ} (hR : 0 < R)
    (hg : ∀ h, 0 < h → h < R → ∀ p : Pt h Ω,
      dist (posn h p.val) z < R → GoodStencil b p) : PatchBound Ω c z := by
  obtain ⟨B,hB,hb⟩ := levels ho
  refine ⟨R/4,by positivity,(1+80*B)*6,by positivity,min 1 (R/4),by positivity,?_⟩
  intro h hh hs e g x hx
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hs
  have hG (p) : 0 ≤ driftCost e x p := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (g.pivot_positive p).le)
  have hi (p : Pt h Ω) :
      diffEnergy x b p.val + layerFlux x b p.val ≤ diffEnergy x b (p.val+crossStep b) + layerFlux x b (p.val+layerStep b) + 40*driftCost e x p ∧
      edgeEnergy x p ≤ driftCost e x p + diffEnergy x b (p.val+crossStep b) := by
    by_cases hp : dist (posn h p.val) z < R
    · exact transport_and_energy g x p (hg h hh (by linarith) p hp)
    obtain ⟨h1,h2⟩ := distant hh hx p.val (by linarith) b
    rw [h1,h2,zero_add,tail_zero hh hx p (by linarith)]
    exact ⟨add_nonneg (add_nonneg (diffEnergy_nonneg hh _ _ _) (layerFlux_nonneg _ _ _))
      (mul_nonneg (by norm_num) (hG p)),add_nonneg (hG p) (diffEnergy_nonneg hh _ _ _)⟩
  have hd := sum_step g x (hb h hh hl) (fun p => (hi p).1)
  have ht := shift (h := h) (Ω := Ω) (crossStep b) (diffEnergy x b)
    (fun p hp => (outside ho hh x b p hp).1) (fun _ => 1)
    (fun p => by rw [one_mul]; exact diffEnergy_nonneg hh _ _ _)
  simp only [one_mul] at ht
  have hq := sum_le_sum (s := univ) fun p _ => (hi p).2
  rw [sum_add_distrib] at hq
  rw [A_energy,mul_assoc (1+80*B)]
  apply le_trans (b := (1+80*B) * ∑ p, driftCost e x p)
  · linarith only [hd,mul_le_mul_of_nonneg_left (hq.trans (add_le_add le_rfl ht)) hh.le,
      mul_le_mul_of_nonneg_right hl.le (sum_nonneg (s := univ) fun p _ => hG p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold driftCost
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((g.mean_energy x).trans (g.M_le x)) (by norm_num)
end Stencil
end NLA.Statements.IE24Planar
end
