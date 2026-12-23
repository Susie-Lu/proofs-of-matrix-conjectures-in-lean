import IE25ThreeD.LossBounds
import IE25ThreeD.Pivots3
import IE25ThreeD.Stencil
/-! # Local surplus-square bound on the grazing cap -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset Filter
open scoped Classical Topology
variable {h D K : ℝ}

/-- Relative face balance gives nonpositive drift of the adapted cutoff. -/
lemma cap_drift (hh : 0 < h) (hs : h < 1/10000) (hD : 0 < D) (hK : 0 < K)
    (hb : 6*(K+1)*(10*(D+1+1)*δ h) ≤ 1)
    (hf : ∀ p : Pt h, cap (D+1) p → 0 < outMass p ∧ wY h p.val ≤ wX h p.val ∧
      wZ h p.val ≤ wX h p.val ∧ |wY h p.val - wZ h p.val| ≤ K*outMass p*|v p|)
    (p : Pt h) (hp : 0 < reach D (6*(K+1)) p) :
    deltaW (reach D (6*(K+1))) p ≤ 0 := by
  obtain ⟨hd,hl,hw,hw',_,_⟩ := small_powers hh hs
  have hB : 0 < 6*(K+1) := by positivity
  have hu (hc : cap (D+1) p) : |6*(K+1)*layer p| ≤ 1 := by
    rw [abs_mul,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left
      (cap_box hh hs (by linarith : 0 < D+1) (hw.trans hw') p hc).1 hB.le).trans hb
  obtain ⟨hc,hv⟩ := reach_support hd hl p hu hp
  obtain ⟨hsp,hy,hz,hv'⟩ := hf p hc
  apply reach_drift (forward_nonneg hh) p D _ hl (delta_layer (forward_nonneg hh) p (fun _ hw => (coord_step hh hw).1))
  · rw [delta_xi hh]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
      (by positivity)
  · rw [delta_v hh,abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    have hr : 1 ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_self (by positivity) hr).trans
    have hm := hv'.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    apply (mul_le_mul_of_nonneg_right hm hh.le).trans
    have hb' : K*5 ≤ 6*(K+1) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ outMass p*h*width h)]

/-- The localized squared surplus divided by pivot sums to at most a constant times δ³ times width divided
by h. -/
theorem cap_loss (hf : FacesPart) : LossPart := by
  intro D c hD hc
  obtain ⟨K,hK,hface⟩ := hf (D+1) (by positivity)
  let B := 6*(K+1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2*injConst (D+1) c + 110*16*216*((1+c)*6),by unfold injConst; positivity,?_⟩
  filter_upwards [hface,cap_small D,cutoff_small B (D+1)] with h hface' hs' hb'
  obtain ⟨hh,hs,_⟩ := hs'
  obtain ⟨hw,hb⟩ := hb'
  obtain ⟨hd,hl,_,hw',_,_⟩ := small_powers hh hs
  intro e he
  have hr : 0 < c*h^2 := by positivity
  have hp := pivot_bounds hh (by linarith) hr he
  have hstep (p q : Pt h) (hwq : 0 < forward p q) :
      |reach D B q - reach D B p| ≤ 2*h/width h := by
    obtain ⟨hu,hx,hv⟩ := coord_step hh hwq
    exact reach_step hh hl hw' hB.le hw D p q hu hx hv
  have hm := localized_loss pivot_bounds (forward_nonneg hh) hh (by linarith) hr he (reach D B)
    hstep (cap_drift hh hs hD hK hb hface')
  apply (sub_loss hh hs hB hb hD (fun p => (hp p).1)).trans
  apply hm.trans
  have ht := inj_estimate hh hs hB hb hD hc (degree_le hh)
  have herr := error_estimate hh hs hc (fun p => (hp p).2.2.1) (degree_le hh)
  exact (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) herr).trans_eq (by ring)

end NLA.Statements.IE25ThreeD
end
