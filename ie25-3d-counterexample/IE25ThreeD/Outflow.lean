import IE25ThreeD.BackExp
import IE25ThreeD.Cone
import IE25ThreeD.Inflow
/-! # Interior control by backward comparison -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset
open scoped Classical Topology
variable {h K c : ℝ}

/-- Full cells have incoming and outgoing mass three and zero incoming transverse drifts. -/
lemma full_rows (hh : 0 < h) (p : Pt h) (hp : full p) :
    outMass p = 3 ∧ incoming p = 3 ∧ deltaIn xi p = 0 ∧ deltaIn v p = 0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := six_full hh p hp
  have hv : deltaIn v p = preX p*0 + preY p * (-(h/Real.sqrt 2)) + preZ p * (h/Real.sqrt 2) := by
    apply incoming_sum hh p (fun r => v r-v p)
    · intro r hr
      rw [← neg_sub,(step_X (eq_sub_iff_add_eq.mp hr).symm).2.2,neg_zero]
    · intro r hr
      rw [← neg_sub,(step_Y (eq_sub_iff_add_eq.mp hr).symm).2.2]
    · intro r hr
      rw [← neg_sub,(step_Z (eq_sub_iff_add_eq.mp hr).symm).2.2,neg_neg]
  rw [out_eq hh,wX_frac,wY_frac,wZ_frac,incoming_eq hh,deltaIn_xi hh,hv]
  unfold preX preY preZ
  rw [h1,h2,h3,h4,h5,h6]
  norm_num

/-- At a full cell the incoming sum of the wall is at most incoming mass times its local value. -/
lemma wall_control (hh : 0 < h) (ht : 0 < root20 h) (hu : root20 h ≤ 1/10000)
    (p q : Pt h) (hq : full q) :
    (∑ r, forward r q * wall p r) ≤ (∑ r, forward r q) * wall p q := by
  have hf := full_rows hh q hq
  exact wall_mean ht hu (root_eq hh) p q (fun r => forward_nonneg hh r q)
    (fun _ => coord_step hh) hf.2.2.1 hf.2.2.2

/-- From the stopping layer through the reference layer, normalized surplus is bounded by the ramp and
wall. -/
lemma outflow_barrier (hh : 0 < h) (hs : h < 1/10000) (hd : 21*δ h^2 ≤ 1/10000)
    (hh' : 12*h ≤ δ h) (hb : 40*h ≤ strip h) (hb' : strip h ≤ δ h^2)
    (hu : root20 h ≤ 1/10000) (hc : 0 < c) (hK : 0 < K)
    {e : Pt h → ℝ} (he : IsPMILU h (c*h^2) e)
    (hin : ∀ q : Pt h, cap 21 q → u q ≤ -δ h/4 → normZ e q ≤ K*h*δ h)
    {p : Pt h} (hp : window p) (hp' : strip h ≤ depth p) (q : Pt h)
    (hl : -δ h/2-h ≤ layer q) (hl' : layer q ≤ layer p) :
    normZ e q ≤ backRamp K c q + wall p q := by
  have hd0 : 0 < δ h := by linarith
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hpiv := pivot_bounds hh (by linarith) (by positivity : 0 < c*h^2) he
  induction q using (measure rank).wf.induction with
  | h q ih =>
    have hbr : K*h*δ h ≤ backRamp K c q := le_add_of_nonneg_right
      (mul_nonneg (by positivity) (by linarith))
    have hbr' : 0 ≤ backRamp K c q := le_trans (by positivity) hbr
    by_cases hi : insideTube p q
    · obtain ⟨hq,hfull⟩ := tube_full hh hs hd hh' hb hb' hp hp' hl hl' hi
      by_cases hstop : layer q ≤ -δ h/2
      · have htq : u q ≤ -δ h/4 := by
          change layer q/Real.sqrt 3 ≤ _
          rw [div_le_iff₀ (by positivity)]
          have hr : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
          nlinarith
        exact (hin q hq htq).trans (hbr.trans (le_add_of_nonneg_right (wall_nonneg p q)))
      have hfr := full_rows hh q hfull
      apply back_step hh hc (hpiv q).1 (hpiv q).2.1 (hpiv q).2.2.2.1
        (hfr.2.1.trans hfr.1.symm) (degree_split q) (fun _ => forward_nonneg hh _ _)
        (fun _ hw => (coord_step hh hw).1) (wall_control hh ht hu p q hfull) hbr'
      intro r hr
      have ht' := (coord_step hh hr).1
      exact ih r (rank_lt (before_of_forward_pos hr)) (by linarith) (by linarith)
    · unfold insideTube tube at hi
      push Not at hi
      apply (hpiv q).2.2.2.2.2.trans
      apply le_add_of_nonneg_of_le hbr'
      apply wall_large p q ht
      exact or_iff_not_imp_left.mpr fun h => hi (le_of_not_gt h)

/-- The strip lies between 40h and δ² and the longitudinal scale exceeds 12h. -/
lemma outflow_scales (hh : 0 < h) (hu : root20 h ≤ 1/10000) :
    12*h ≤ δ h ∧ 40*h ≤ strip h ∧ strip h ≤ δ h^2 := by
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have ht1 : root20 h ≤ 1 := by linarith
  have hm : 40*h ≤ root20 h^16 := by
    have ha : root20 h^20 ≤ root20 h^17 :=
      pow_le_pow_of_le_one ht.le ht1 (by decide)
    rw [root_eq hh] at ha
    linarith only [ha,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ root20 h^16),
      show 0 ≤ root20 h^16 by positivity]
  have hb : strip h ≤ δ h^2 := by
    rw [strip,δ,← pow_mul]
    exact pow_le_pow_of_le_one ht.le ht1 (by decide)
  have hc : root20 h^16 ≤ δ h := pow_le_pow_of_le_one ht.le ht1 (by decide)
  exact ⟨by linarith,hm,hb⟩

/-- Inflow control implies normalized surplus of order at most hδ in the deep window. -/
theorem outflow_bound (hi : InflowPart) : OutflowPart := by
  intro c hc
  obtain ⟨K,hK,hk⟩ := hi 21 c (by norm_num) hc
  have hex : 0 < expConst := by unfold expConst; positivity
  refine ⟨K+12*c+4*expConst,by positivity,?_⟩
  filter_upwards [hk,cap_small 21,root_small.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000))] with h hk' hs' hu
  obtain ⟨hh,hs,hd⟩ := hs'
  intro e he p hp hp'
  obtain ⟨hh',hb,hb'⟩ := outflow_scales hh hu
  have hd0 : 0 < δ h := by linarith
  obtain ⟨hl,hl'⟩ := window_bounds hp hd0
  have hm := outflow_barrier hh hs hd hh' hb hb' hu hc hK he (hk' e he) hp hp' p
    (by linarith) le_rfl
  apply hm.trans
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  unfold backRamp
  linarith only [wall_small p ht (root_eq hh),mul_le_mul_of_nonneg_left hl'
    (show 0 ≤ c*h by positivity)]

end NLA.Statements.IE25ThreeD
end
