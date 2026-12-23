import IE25ThreeD.TrialJoin
import IE25ThreeD.AmpTrial
import IE25ThreeD.CountLower
import IE25ThreeD.CountUpper
/-! # The five costs and the superlinear growth of the condition number -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Matrix Finset Filter
open scoped Classical Topology
variable {h : ℝ}

/-- The retained grid satisfies the radial, transverse moment and step estimates. -/
lemma amp_grid : AmpGrid := by
  filter_upwards [basic_small,root_small.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000))] with h hs ht
  obtain ⟨hh,hs⟩ := hs
  refine ⟨⟨hh,ht,root_eq hh⟩,?_⟩
  intro p
  refine ⟨?_,?_,forward_nonneg hh p,fun q => coord_step hh⟩
  · rw [RadialOK,radial_rot]
    exact radial_upper hh hs p
  intro hp
  obtain ⟨hx,hy,hz,_⟩ := six_full hh p hp
  refine ⟨(full_rows hh p hp).1,?_,?_⟩
  · rw [forward_sum hh p (fun q => xi q-xi p) (-2*h/Real.sqrt 6)
      (h/Real.sqrt 6) (h/Real.sqrt 6) (fun _ hq => (step_X hq).2.1)
      (fun _ hq => (step_Y hq).2.1) (fun _ hq => (step_Z hq).2.1),
      wX_frac,wY_frac,wZ_frac,hx,hy,hz]
    ring
  · rw [forward_sum hh p (fun q => v q-v p) 0
      (h/Real.sqrt 2) (-(h/Real.sqrt 2)) (fun _ hq => (step_X hq).2.2)
      (fun _ hq => (step_Y hq).2.2) (fun _ hq => (step_Z hq).2.2),
      wX_frac,wY_frac,wZ_frac,hx,hy,hz]
    ring

/-- The trial amplitude has controlled support, variation, inner size and drift. -/
theorem trial_amplitude : AmplitudePart := amp_of_grid amp_grid

/-- All four lattice counts hold with common constant 1000000 + 180000 exp(1). -/
theorem trial_counts : CountsPart := by
  let K := 1000000 + 180000*Real.exp 1
  have hK : 1000000 ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)
  have hK' : 180000*Real.exp 1 ≤ K := le_add_of_nonneg_left (by norm_num)
  refine ⟨K,by linarith,?_⟩
  filter_upwards [basic_small,amp_grid] with h hs hg
  obtain ⟨hh,hb⟩ := hs
  have s := hg.1
  have hd := s.delta_pos
  have hw := s.width_pos
  have he := s.ell_pos
  have ht : 0 < strip h := pow_pos s.root_pos _
  have hv : 0 ≤ volW h := by unfold volW; positivity
  refine ⟨(env_sum s hb).trans (mul_le_mul_of_nonneg_right hK' hv),
    (cut_card s hb).trans ?_,(strip_card s hb).trans ?_,le_trans (div_le_div_of_nonneg_left hv (by norm_num) hK) (lower_count s)⟩
  · gcongr; linarith
  · gcongr; linarith

/-- The paired preconditioner energy is the sum of two surplus costs, two drift costs and injection. -/
lemma trial_split (en : EnergyPart) {r : ℝ} (hh : 0 < h) (hs : h < 1/2)
    (hr : 0 < r) {e : Pt h → ℝ} (he : IsPMILU h r e) :
    qm e trialC + qm e trialS =
      surCost e (fun p => strip h ≤ depth p) + surCost e (fun p => ¬strip h ≤ depth p) +
      (driftCost e full + driftCost e (fun p => ¬full p)) + massCost r h := by
  have en' := (en hh hs hr he).2.2
  rw [(en' trialC).2, (en' trialS).2]
  unfold surCost driftCost
  rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  simp only [massCost, bothQ, bothG, mul_add, add_div, sum_add_distrib]
  ring

/-- A positive combined denominator and a bound on the sum yield a single admissible component with that
bound. -/
lemma choose_component {a b m n R : ℝ} (mp : 0 ≤ m) (np : 0 ≤ n)
    (mz : m = 0 → a = 0) (nz : n = 0 → b = 0) (hp : 0 < a+b)
    (hle : m+n ≤ R*(a+b)) : (0 < m ∧ m ≤ R*a) ∨ (0 < n ∧ n ≤ R*b) := by
  rcases mp.eq_or_lt with hm|hm
  · rw [← hm, mz hm.symm] at hle
    exact Or.inr ⟨np.lt_of_ne (fun hn => by linarith [mz hm.symm, nz hn.symm]), by linarith⟩
  rcases np.eq_or_lt with hn|hn
  · rw [← hn, nz hn.symm] at hle
    exact Or.inl ⟨hm, by linarith⟩
  by_cases hma : m ≤ R*a
  · exact Or.inl ⟨hm,hma⟩
  · exact Or.inr ⟨hn,by linarith⟩

/-- The five relative cost bounds and the unit witness give the lower growth exponent 11/10. -/
theorem growth_of_parts (en : EnergyPart) (wi : WitnessPart) (ed : EdgePart)
    (re : ResidualPart) (ma : MassPart) (su : SurplusPart) : GrowthFrom 0 := by
  intro c hc
  obtain ⟨J,hJ,hj⟩ := ed
  obtain ⟨⟨B,hB,hb⟩,⟨D,hD,hd⟩⟩ := re c hc
  obtain ⟨F,hF,hf⟩ := ma c hc
  obtain ⟨⟨G,hG,hg⟩,⟨H,hH,hh'⟩⟩ := su c hc
  let K := G+H+(B+D)+F
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  obtain ⟨h₀, hp, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hj.and (hb.and (hd.and (hf.and (hg.and hh')))))
  refine ⟨min h₀ (1/2), lt_min hp (by norm_num), ?_⟩
  intro h hh hs e he
  obtain ⟨h0,h1⟩ := lt_min_iff.mp hs
  obtain ⟨hed,hb',hd',hf',hg',hh''⟩ := ht (show h ∈ Set.Ioo 0 h₀ from ⟨hh,h0⟩)
  have hr : 0 < c*h^2 := by positivity
  have ht0 : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have ht1 : root20 h ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  have ha : 0 < trialA h := lt_of_lt_of_le (by
    unfold theta volW δ width ell
    positivity) hed.1
  have hfm : massCost (c*h^2) h ≤ F * root20 h ^ 22 * trialA h := by
    refine (hf' e he).trans ?_
    apply mul_le_mul_of_nonneg_right _ ha.le
    apply mul_le_mul_of_nonneg_left _ hF.le
    exact pow_le_pow_of_le_one ht0.le ht1 (show (22:ℕ) ≤ 26 by decide)
  have hu : qm e trialC + qm e trialS ≤ K * root20 h ^ 22 * trialA h := by
    rw [trial_split en hh h1 hr he]
    refine (add_le_add (add_le_add (add_le_add (hg' e he) (hh'' e he))
      (add_le_add (hb' e he) (hd' e he))) hfm).trans_eq ?_
    unfold K
    ring
  obtain ⟨hpos,y,hy,hy0,hym⟩ := wi hh h1 hr he
  have hex : ∃ x, 0 < qm e x ∧ qm e x ≤ K * root20 h ^ 22 * qa x := by
    rcases choose_component (hpos trialC).1 (hpos trialS).1 (hpos trialC).2 (hpos trialS).2
      ha hu with hl|hl
    · exact ⟨trialC,hl⟩
    · exact ⟨trialS,hl⟩
  obtain ⟨x,hx,hx'⟩ := hex
  refine ⟨x,y,hy,hx,hy0,?_⟩
  change K⁻¹ * qm e x * qa y ≤ h ^ ((1:ℝ) + (10 - (↑(0:ℕ):ℝ)) / 100) * qa x * qm e y
  have heq : h ^ ((1:ℝ) + (10 - (↑(0:ℕ):ℝ)) / 100) = root20 h ^ 22 := by
    rw [root20, ← Real.rpow_mul_natCast hh.le]
    norm_num
  rw [heq,← hym]
  apply mul_le_mul_of_nonneg_right _ hy0.le
  rw [inv_mul_le_iff₀ hK, ← mul_assoc]
  exact hx'

/-- The trial pair has edge energy bounded below by a constant times θ² times effective volume, with a row
envelope. -/
theorem trial_edge : EdgePart := ball_edge_bound trial_amplitude trial_counts

/-- The full and cut drift costs of the trial pair each have relative order at most t²². -/
theorem trial_residual : ResidualPart :=
  ball_drift_bound cap_face_bounds trial_amplitude trial_counts trial_edge

/-- The relative injection cost of the trial pair is of order at most t²⁶. -/
theorem trial_mass : MassPart := ball_mass_bound trial_amplitude trial_counts trial_edge

/-- The deep and strip surplus costs of the trial pair each have relative order at most t²². -/
theorem trial_surplus : SurplusPart :=
  ball_surplus_bound (cap_loss cap_face_bounds) (outflow_bound inflow_bound) trial_counts trial_edge trial_amplitude

/-- For every positive perturbation coefficient the positive condition number grows at least as fast as h
to the power −11/10. -/
theorem ball_growth : GrowthFrom 0 :=
  growth_of_parts energy_identities unit_witness trial_edge trial_residual trial_mass trial_surplus

end NLA.Statements.IE25ThreeD
end
