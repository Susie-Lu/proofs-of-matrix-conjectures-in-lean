import IE25ThreeD.AmpStep
import IE25ThreeD.AmpMul
import IE25ThreeD.ResRow
/-! # Cancellation of transverse first differences in the amplitude -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset Real
open scoped Classical Topology
variable {h : ℝ} {p q : Pt h}

/-- First variation from the parabolic exponent and the transverse cutoff. -/
def linearAmp (p q : Pt h) :=
  amp p * linearExponent p q + (tent (axial p)*slopeB (sideV p)*(sideV q-sideV p))*waveAmp p

/-- The truncated weight is zero or the full exponential. -/
lemma wave_choice (p : Pt h) : waveAmp p = 0 ∨ waveAmp p = exp (exponentW p) := by
  unfold waveAmp
  split <;> simp

/-- Amplitude changes by at most 2·10⁸t¹² times the envelope bound with remainder at most 2·10⁸t¹⁸ times
that bound. -/
lemma amp_expansion (s : Tiny h) (hw : window p) (hr : RadialOK p) (hr' : RadialOK q)
    (hl : layer q-layer p = h) (hx : |xi q-xi p| ≤ h) (hv : |v q-v p| ≤ h) :
    |amp q-amp p| ≤ 200000000*root20 h^12*(exp 100*env p) ∧
    |amp q-amp p-linearAmp p q| ≤ 200000000*root20 h^18*(exp 100*env p) := by
  have ht := s.root_pos
  obtain ⟨he,hf,hg⟩ := exponent_ok s hw hr
  obtain ⟨h1,h2,h3⟩ := exponent_step s hw hl hx hr'
  have hm := firstE_bound s hw hx
  obtain ⟨h4,h5,h6⟩ := amp_chopped ht s.root_le_one (mul_pos (exp_pos _) (exp_pos _)) he hf hg h1 h2 h3 hm
    (wave_choice p) (wave_choice q) (amp_cap_split s hw hx)
  have ha : |axial q-axial p| ≤ root20 h^18 := by rw [axial_step s hl,abs_of_pos (by positivity)]
  have hv' : |sideV q-sideV p| ≤ root20 h^15 := by
    rw [sideV,sideV,← sub_div,abs_div,abs_of_pos s.width_pos,div_le_iff₀ s.width_pos,width,← pow_add]
    exact hv.trans_eq s.pow.symm
  obtain ⟨h7,h8,h9⟩ := amp_cut_diff ht s.root_le_one ha (axial_ok s hw).2.2 hv'
  exact amp_combine ht s.root_le_one (mul_pos (exp_pos _) (exp_pos _)) h4 h5 h6 hm h7 h8 h9

/-- Outgoing mass three and vanishing transverse first moments. -/
def AmpRows (p : Pt h) := outMass p = 3 ∧
  (∑ q, forward p q * (xi q-xi p)) = 0 ∧ (∑ q, forward p q * (v q-v p)) = 0

/-- The weighted first variations sum to half the squared phase scale times the amplitude. -/
lemma linear_sum (hf : AmpRows p) :
    (∑ q, forward p q * linearAmp p q) = theta h^2/2*amp p := by
  have he : ∀ q, forward p q * linearAmp p q =
      (amp p/(2*axial p*ell h))*(forward p q*(xi q-xi p)) +
      (tent (axial p)*slopeB (sideV p)*waveAmp p/width h)*(forward p q*(v q-v p)) +
      (root20 h^14/6*amp p)*forward p q := by
    intro q
    unfold linearAmp linearExponent sideV
    ring
  have hs : (∑ q, forward p q) = 3 := hf.1
  simp only [he,sum_add_distrib,← mul_sum,hf.2.1,hf.2.2,hs,theta]
  ring

/-- Eventual radial, moment and step conditions for the amplitude expansion. -/
def AmpGrid := ∀ᶠ h : ℝ in 𝓝[>] 0, Tiny h ∧ ∀ p : Pt h,
  RadialOK p ∧ (full p → AmpRows p) ∧ (∀ q, 0 ≤ forward p q) ∧
  (∀ q, 0 < forward p q → layer q-layer p = h ∧ |xi q-xi p| ≤ h ∧ |v q-v p| ≤ h)

/-- The grid estimates imply all amplitude bounds with common constant 10⁹ exp(100). -/
theorem amp_of_grid (grid : AmpGrid) : AmplitudePart := by
  refine ⟨1000000000*exp 100,by positivity,?_⟩
  filter_upwards [grid] with h hg
  obtain ⟨s,hg⟩ := hg
  intro p
  obtain ⟨hr,hf,hn,hstep⟩ := hg p
  have ht := s.root_pos
  have he : 0 < env p := exp_pos _
  have hd := s.delta_pos
  have hh := s.pos
  have ho (hw : ¬window p) : amp p = 0 ∧ ∀ q, 0 < forward p q → amp q = 0 := by
    constructor
    · by_contra ha
      exact hw (amp_support (p:=p) (q:=p) s (by simp [hh.le]) (by simp [hh.le]) (by simp [hh.le]) ha)
    intro q hq
    by_contra ha
    obtain ⟨hl,hx,hv⟩ := hstep q hq
    exact hw (amp_support s (by rw [hl,abs_of_pos hh]) hx hv ha)
  refine ⟨?_,inner_amp s,?_,?_,ho⟩
  · by_cases hw : window p
    · have h1 := (exponent_ok s hw hr).2.1
      have h2 : |waveAmp p| ≤ exp 100*env p := by
        rcases wave_choice p with h|h
        · rw [h,abs_zero]; positivity
        · rw [h,abs_of_pos (exp_pos _)]; exact h1
      have h3 : |tent (axial p)*bump (sideV p)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (tent_bounds _).1 (bump_bounds _).1)]
        exact (mul_le_of_le_one_left (bump_bounds _).1 (tent_bounds _).2).trans (bump_bounds _).2
      rw [amp,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) h3).trans
      linarith only [h2,mul_pos (exp_pos 100) he]
    rw [(ho hw).1,abs_zero]
    positivity
  · intro q hq
    by_cases hw : window p
    · obtain ⟨hl,hx,hv⟩ := hstep q hq
      rw [abs_sub_comm,lam]
      apply (amp_expansion s hw hr (hg q).1 hl hx hv).1.trans
      linarith only [show 0 ≤ exp 100*root20 h^12*env p by positivity]
    rw [(ho hw).1,(ho hw).2 q hq,sub_self,abs_zero,lam]
    positivity
  · intro hfull
    by_cases hw : window p
    · have hrow := hf hfull
      have h1 : -(drift amp p+theta h^2/2*amp p) =
          ∑ q, forward p q * (amp q-amp p-linearAmp p q) := by
        rw [drift_as_sum,← linear_sum hrow,← sum_add_distrib,← sum_neg_distrib]
        apply sum_congr rfl
        intros; ring
      rw [← abs_neg,h1]
      have h2 := drift_bound hn (fun q => amp q-amp p-linearAmp p q)
        (U:=200000000*root20 h^18*(exp 100*env p)) (by
          intro q hq
          obtain ⟨hl,hx,hv⟩ := hstep q hq
          exact (amp_expansion s hw hr (hg q).1 hl hx hv).2)
      apply h2.trans
      have h3 : h/δ h = root20 h^18 := by
        rw [div_eq_iff hd.ne',δ,← pow_add]; exact s.pow.symm
      rw [hrow.1,h3]
      linarith only [show 0 ≤ exp 100*root20 h^18*env p by positivity]
    have h1 : drift amp p = 0 := by
      rw [drift_as_sum]
      apply sum_eq_zero
      intro q _
      rcases (hn q).eq_or_lt with hq|hq
      · simp [← hq]
      simp [(ho hw).1,(ho hw).2 q hq]
    rw [h1,(ho hw).1,mul_zero,add_zero,abs_zero]
    positivity

end NLA.Statements.IE25ThreeD
end
