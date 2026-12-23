import IE25ThreeD.Parts
/-! # Support and mass of the two real components -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset
open scoped Classical Topology
variable {h c K : ℝ}

/-- Mesh identity, degree bounds, nonnegative weights and the edge representation of energy. -/
def TrialBasics := ∀ {h : ℝ}, 0 < h → h < 1/10000 →
  root20 h ^ 20 = h ∧ (∀ p, a h p ≤ 6) ∧ (∀ p : Pt h, outMass p ≤ 3) ∧
  (∀ p q : Pt h, 0 ≤ forward p q) ∧ (∀ x : Pt h → ℝ, qa x = ∑ p, edgeEnergy x p)

/-- Positive meshes approaching zero are eventually smaller than 1/10000. -/
lemma basic_small : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1/10000 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num))] with h h1 h2
  exact ⟨h1,h2⟩

/-- The sum of the two row edge energies is nonnegative. -/
lemma bothQ_nn (hn : ∀ p q : Pt h, 0 ≤ forward p q) (p : Pt h) : 0 ≤ bothQ p :=
  add_nonneg (sum_nonneg (fun q _ => mul_nonneg (hn p q) (sq_nonneg _)))
    (sum_nonneg (fun q _ => mul_nonneg (hn p q) (sq_nonneg _)))

/-- Vanishing amplitude at a vertex and its positive successors kills both row costs. -/
lemma off_window (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    {p : Pt h} (ha : amp p = 0 ∧ ∀ q, 0 < forward p q → amp q = 0) :
    bothQ p = 0 ∧ bothG p = 0 := by
  have hz (x : Pt h → ℝ) (hp : x p = 0) (hq : ∀ q, 0 < forward p q → x q = 0) :
      edgeEnergy x p = 0 ∧ drift x p = 0 := by
    constructor
    · apply sum_eq_zero
      intro q _
      rcases (hn p q).eq_or_lt with hw|hw
      · simp [← hw]
      simp [hp,hq q hw]
    · have hm : neighborSum x p = 0 := by
        apply sum_eq_zero
        intro q _
        rcases (hn p q).eq_or_lt with hw|hw
        · simp [← hw]
        simp [hq q hw]
      simp [drift,hp,hm]
  obtain ⟨h1,h2⟩ := hz trialC (by simp [trialC,ha.1]) (fun q hw => by simp [trialC,ha.2 q hw])
  obtain ⟨h3,h4⟩ := hz trialS (by simp [trialS,ha.1]) (fun q hw => by simp [trialS,ha.2 q hw])
  simp [bothQ,bothG,h1,h2,h3,h4]

/-- The squared envelope is at most one. -/
lemma env_le (p : Pt h) : env p ^ 2 ≤ 1 := by
  apply pow_le_one₀ (Real.exp_pos _).le
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (by unfold ell; positivity)

/-- The squared norm of the trial pair equals the amplitude squared. -/
lemma trial_norm (p : Pt h) : trialC p ^ 2 + trialS p ^ 2 = amp p ^ 2 := by
  rw [trialC,trialS,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

/-- The degree, envelope, count and edge bounds put the relative injection cost at order t²⁶. -/
theorem mass_of_bounds (base : TrialBasics) (ha : AmplitudePart) (hc : CountsPart)
    (he : EdgePart) : MassPart := by
  obtain ⟨H,hH,hh'⟩ := ha
  obtain ⟨J,hJ,hj⟩ := hc
  obtain ⟨E,hE,he'⟩ := he
  intro c hcp
  refine ⟨6*c*H^2*J*E,by positivity,?_⟩
  filter_upwards [basic_small,hh',hj,he'] with h hs hA hC hQ
  obtain ⟨hh,hs⟩ := hs
  obtain ⟨ht,hd,_,_,_⟩ := base hh hs
  intro e _
  have hθ : root20 h ^ 26 * theta h ^ 2 = h^2 := by
    rw [theta,← pow_mul,← pow_add,show 26+7*2 = (20:ℕ)*2 by decide,pow_mul,ht]
  have h1 : massCost (c*h^2) h ≤ (6*c*h^2*H^2) *
      ∑ p ∈ univ.filter (window (h:=h)), env p ^ 2 := by
    rw [massCost,mul_sum,sum_filter]
    apply sum_le_sum
    intro p _
    rw [trial_norm]
    by_cases hp : window p
    · rw [ite_eq_left hp]
      have ht' : inj (c*h^2) p ≤ 6*c*h^2 := by
        unfold inj
        split
        · positivity
        · linarith only [mul_le_mul_of_nonneg_left (hd p) (by positivity : 0 ≤ c*h^2)]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hA p).1 2
      rw [sq_abs,mul_pow] at h2
      exact (mul_le_mul ht' h2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    · simp [hp,((hA p).2.2.2.2 hp).1]
  apply (h1.trans (mul_le_mul_of_nonneg_left hC.1 (by positivity))).trans
  have h0 : 0 < root20 h := Real.rpow_pos_of_pos hh _
  calc
    _ = 6*c*H^2*J*E * root20 h ^ 26 * (theta h^2*volW h/E) := by
      rw [← hθ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ.1 (by positivity)

end NLA.Statements.IE25ThreeD
end
