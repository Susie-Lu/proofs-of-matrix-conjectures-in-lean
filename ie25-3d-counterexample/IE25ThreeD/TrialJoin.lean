import IE25ThreeD.Carrier
import IE25ThreeD.Collect
/-! # Phase increments and residual estimates on the ball -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset Real
open scoped Classical Topology
variable {h : ℝ}

/-- Every positive edge changes the phase by at most θ. -/
lemma phase_diff (hh : 0 < h) (p q : Pt h) (hw : 0 < forward p q) :
    |phase p-phase q| ≤ theta h := by
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have ht0 : 0 < theta h := by unfold theta; positivity
  rw [phase,phase,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hh,abs_of_pos ht0,div_le_iff₀ hh,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (coord_step hh hw).2.2 ht0.le

/-- The positive x step preserves phase. -/
lemma phase_X {p q : Pt h} (hq : q.val = p.val+(1,0,0)) :
    phase q = phase p := by
  rw [phase,phase,sub_eq_zero.mp (step_X hq).2.2]

/-- The positive y step adds θ/√2 to the phase. -/
lemma phase_Y (hh : 0 < h) {p q : Pt h} (hq : q.val = p.val+(0,1,0)) :
    phase q-phase p = theta h/Real.sqrt 2 := by
  rw [phase,phase,← sub_div,← mul_sub,(step_Y hq).2.2]
  field_simp

/-- The positive z step subtracts θ/√2 from the phase. -/
lemma phase_Z (hh : 0 < h) {p q : Pt h} (hq : q.val = p.val+(0,0,1)) :
    phase q-phase p = -(theta h/Real.sqrt 2) := by
  rw [phase,phase,← sub_div,← mul_sub,(step_Z hq).2.2]
  field_simp

/-- Each inner window cube has a unit-weight y step with phase change θ/√2. -/
lemma edge_geometry : EdgeGeometry := by
  filter_upwards [cap_small 21,root_small.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000))] with h hs hu
  obtain ⟨hh,hs,hd⟩ := hs
  refine ⟨phase_diff hh,?_⟩
  intro p hp hw
  obtain ⟨hh',hb,hb'⟩ := outflow_scales hh hu
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hl : strip h ≤ ell h := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  have hd' := hl.trans hp.2.2.2.1
  have htube : insideTube p p := by
    simp [insideTube,tube,strip]
    positivity
  have hq := (tube_full hh hs hd hh' hb hb' hw hd'
    (by linarith [(window_bounds hw (by linarith)).1]) le_rfl htube).2
  have h1 : wY h p.val = 1 := by rw [wY_frac]; exact (six_full hh p hq).2.1
  obtain ⟨q,hqq,_⟩ := plusY hh p ((p.val.1:ℝ)*h) ((p.val.2.2:ℝ)*h)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (hq (show ((p.val.1:ℝ)*h,(p.val.2.1:ℝ)*h+h/2,(p.val.2.2:ℝ)*h) ∈ cell h p.val from
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩⟩))
  exact ⟨q,(W_Y hqq).trans h1,phase_Y hh hqq⟩

/-- Amplitude and counts imply the paired energy bounds on the ball. -/
theorem ball_edge_bound (ha : AmplitudePart) (hc : CountsPart) : EdgePart :=
  edge_of_bounds trial_basics edge_geometry ha hc

/-- The symmetric and antisymmetric drift formulas hold for both trigonometric carriers. -/
lemma carrier_rows : CarrierRows := by
  intro h hh p
  let r := theta h/Real.sqrt 2
  have hd (g : ℝ → ℝ) : drift (fun q => g (phase q)) p =
      wX h p.val*0 + wY h p.val*(g (phase p)-g (phase p+r)) +
      wZ h p.val*(g (phase p)-g (phase p-r)) := by
    rw [drift_as_sum]
    apply forward_sum hh p (fun q => g (phase p)-g (phase q))
    · intro q hq
      rw [phase_X hq,sub_self]
    · intro q hq
      rw [show phase q = phase p+r by unfold r; linarith [phase_Y hh hq]]
    · intro q hq
      rw [show phase q = phase p-r by unfold r; linarith [phase_Z hh hq]]
  refine ⟨⟨sin (phase p),abs_sin_le_one _,?_⟩,⟨-cos (phase p),by rw [abs_neg]; exact abs_cos_le_one _,?_⟩,?_,?_⟩
  · rw [hd cos,cos_add,cos_sub]; unfold r; ring
  · rw [hd sin,sin_add,sin_sub]; unfold r; ring
  · rw [out_eq hh,abs_of_nonneg (by unfold wY wZ; positivity)]
    linarith [show 0 ≤ wX h p.val by unfold wX; positivity]
  · intro hfull
    rw [wY_frac,wZ_frac]
    exact ⟨(full_rows hh p hfull).1,(six_full hh p hfull).2.1,(six_full hh p hfull).2.2.1⟩

/-- The face, amplitude, count and edge estimates imply the relative drift bounds. -/
theorem ball_drift_bound (hf : FacesPart) (ha : AmplitudePart) (hc : CountsPart) (he : EdgePart) :
    ResidualPart :=
  residual_of_local trial_basics pivot_bounds (local_residual trial_basics edge_geometry carrier_rows hf ha) hc he

end NLA.Statements.IE25ThreeD
end

