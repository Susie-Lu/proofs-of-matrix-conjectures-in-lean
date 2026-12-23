import IE25ThreeD.Damping
import IE25ThreeD.Incoming
import IE25ThreeD.MassLoss
/-! # A linear ramp corrected by the fourth power of escape from the cap -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset
open scoped Classical Topology
variable {h c D : ℝ}

/-- Signed displacement beyond the cap in units of δ². -/
def escape (D : ℝ) (p : Pt h) := (1-xi p)/δ h^2 - D

/-- Affine layer bound with a reserve for one predecessor step. -/
def ramp (D c : ℝ) (p : Pt h) := (30+2*c)*h*(layer p+(10*(D+2)+1)*δ h)

/-- Each step back reduces the ramp by (30+2c)h². -/
lemma ramp_prev (D c : ℝ) (hh : 0 < h) {p q : Pt h} (hq : 0 < forward q p) :
    ramp D c q = ramp D c p - (30+2*c)*h^2 := by
  have hu := (coord_step hh hq).1
  unfold ramp
  rw [show layer q = layer p-h by linarith]
  ring

/-- Escape changes by at most t¹⁶ on each incoming edge. -/
lemma escape_step (D : ℝ) (hh : 0 < h) {p q : Pt h} (hq : 0 < forward q p) :
    |escape D q-escape D p| ≤ root20 h^16 := by
  have he : escape D q-escape D p = (xi p-xi q)/δ h^2 := by unfold escape; ring
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hd : 0 < δ h := by unfold δ; positivity
  rw [he,abs_div,abs_of_pos (by positivity : 0 < δ h^2),div_le_iff₀ (by positivity)]
  exact (coord_step hh hq).2.1.trans_eq (by rw [δ,← pow_mul,← pow_add]; exact (root_eq hh).symm)

/-- Incoming escape drift is at most 48t¹⁴ times the outgoing mass excess. -/
lemma escape_drift (D : ℝ) (hh : 0 < h) {p : Pt h} {A : ℝ}
    (hd : incoming p + δ h*A/16 ≤ outMass p) (hu : -deltaIn xi p ≤ 3*A*h) :
    deltaIn (escape D) p ≤ 48*(outMass p-incoming p)*root20 h^14 := by
  have he : deltaIn (escape D) p = -deltaIn xi p/δ h^2 := by
    unfold deltaIn escape
    rw [← sum_neg_distrib,sum_div]
    apply sum_congr rfl
    intros; ring
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hd0 : 0 < δ h := by unfold δ; positivity
  rw [he,div_le_iff₀ (by positivity)]
  apply hu.trans
  have h1 : δ h*A/16 ≤ outMass p-incoming p := by linarith
  calc
    _ = 48*(δ h*A/16)*root20 h^14*δ h^2 := by
      conv_lhs => rw [← root_eq hh]
      unfold δ
      ring
    _ ≤ _ := by gcongr

/-- In the enlarged inflow cap normalized surplus lies below the corrected ramp. -/
lemma inflow_barrier (hD : 0 < D) (hc : 0 < c) (hh : 0 < h) (hs : h < 1/10000)
    (hd : (D+1)*δ h^2 ≤ 1/10000) (hh' : 12*h ≤ δ h) (hu : root20 h ≤ 1/4)
    {e : Pt h → ℝ} (he : IsPMILU h (c*h^2) e) (p : Pt h) (hcap : cap (D+1) p)
    (hin : u p ≤ -δ h/4) : normZ e p ≤ ramp D c p + fourth (escape D p) := by
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hd0 : 0 < δ h := by linarith
  have hp := pivot_bounds hh (by linarith) (by positivity : 0 < c*h^2) he
  obtain ⟨_,_,hw,hw',_,_⟩ := small_powers hh hs
  induction p using (measure rank).wf.induction with
  | h p ih =>
    obtain ⟨A,hA,hmargin,hxi⟩ := inflow_margin hh hs hd hh' p hcap hin
    have hi : incoming p ≤ outMass p := by linarith [mul_nonneg hd0.le hA]
    have hr : (30+2*c)*h^2 ≤ ramp D c p := by
      have hl := (abs_le.mp (cap_box hh hs (by positivity : 0 < D+1) (hw.trans hw') p hcap).1).1
      unfold ramp
      rw [sq,← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    apply damp_step e (escape D) (ramp D c) hc (fun q => forward_nonneg hh q p)
      (hp p).1 (hp p).2.1 (hp p).2.2.2.1 (degree_split p) hi hr (fun _ => ramp_prev D c hh)
      (fun _ => escape_step D hh) (escape_drift D hh hmargin hxi) ht.le hu (root_eq hh)
    intro q hq
    by_cases hq' : cap (D+1) q
    · apply ih q (rank_lt (before_of_forward_pos hq)) hq'
      apply le_trans _ hin
      change layer q / Real.sqrt 3 ≤ layer p / Real.sqrt 3
      exact div_le_div_of_nonneg_right (by linarith [(coord_step hh hq).1]) (by positivity)
    · have hv : 1 ≤ escape D q := by
        unfold cap at hq'
        unfold escape
        have hf : D+1 ≤ (1-xi q)/δ h^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hz : 1 ≤ fourth (escape D q) := one_le_pow₀ (hv.trans (le_max_left _ _))
      rw [ramp_prev D c hh hq]
      exact (hp q).2.2.2.2.2.trans (hz.trans (le_add_of_nonneg_left (sub_nonneg.mpr hr)))

/-- On the original inflow cap the correction vanishes and normalized surplus is bounded by a constant
times hδ. -/
theorem inflow_bound : InflowPart := by
  intro D c hD hc
  refine ⟨(30+2*c)*(10*(D+2)+1),by positivity,?_⟩
  filter_upwards [cap_small (D+1), root_small.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with h hs hu
  obtain ⟨hh,hs',hd⟩ := hs
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hd0 : 0 < δ h := by unfold δ; positivity
  have hh' : 12*h ≤ δ h := by
    have h4 : root20 h^20 ≤ root20 h^4 :=
      pow_le_pow_of_le_one ht.le (by linarith) (by decide)
    rw [root_eq hh] at h4
    unfold δ
    have ha : 12*root20 h^2 ≤ 1 := by linarith [pow_le_pow_left₀ ht.le hu 2]
    linarith only [h4,mul_le_mul_of_nonneg_right ha (sq_nonneg (root20 h))]
  intro e he p hp hin
  have hp' : cap (D+1) p := by
    unfold cap at *
    nlinarith
  have hm := inflow_barrier hD hc hh hs' hd hh' hu he p hp' hin
  have hz : escape D p ≤ 0 := by
    unfold escape
    apply sub_nonpos.mpr
    rw [div_le_iff₀ (by positivity)]
    unfold cap at hp
    linarith
  have hl : layer p ≤ 0 := by
    change layer p / Real.sqrt 3 ≤ -δ h/4 at hin
    rw [div_le_iff₀ (by positivity)] at hin
    exact hin.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [fourth,max_eq_right hz] at hm
  apply hm.trans
  unfold ramp
  linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (30+2*c)*h) hl]

end NLA.Statements.IE25ThreeD
end
