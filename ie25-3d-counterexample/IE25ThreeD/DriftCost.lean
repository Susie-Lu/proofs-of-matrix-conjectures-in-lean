import IE25ThreeD.TrialCosts
/-! # Total drift cost on full and cut cubes -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset
open scoped Classical Topology

/-- Paired drift vanishes outside the window and has separate squared bounds on full and cut cubes. -/
def LocalResidual := ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ p : Pt h, (¬window p → bothG p = 0) ∧
      (full p → bothG p ≤ 2*D^2*root20 h^36*env p^2 ∧ outMass p = 3) ∧
      (¬full p → bothG p ≤ 2*D^2*lam h^2*outMass p^2)

/-- The boundary count scale times λ² is t²² times the edge energy scale. -/
lemma cut_scale {h : ℝ} (hh : 0 < h) (ht : root20 h^20 = h) :
    lam h^2 * (δ h*width h/h^2) = root20 h^22 * (theta h^2 * volW h) := by
  unfold lam δ width theta volW ell
  unfold δ width
  field_simp
  generalize root20 h = t at *
  rw [← ht]
  ring

/-- Summing local squared drift divided by pivots gives relative order t²² on each class of cells. -/
theorem residual_of_local (base : TrialBasics) (pivot : PivotPart)
    (hl : LocalResidual) (hc : CountsPart) (he : EdgePart) : ResidualPart := by
  obtain ⟨D,hD,hd⟩ := hl
  obtain ⟨J,hJ,hj⟩ := hc
  obtain ⟨E,hE,he'⟩ := he
  intro c hcp
  constructor
  · refine ⟨2*D^2*J*E,by positivity,?_⟩
    filter_upwards [basic_small,hd,hj,he'] with h hs hL hC hQ
    obtain ⟨hh,hs⟩ := hs
    intro e hp
    have hpiv := pivot hh (by linarith) (by positivity : 0 < c*h^2) hp
    have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
    have hle : driftCost e full ≤ (2*D^2*root20 h^36) *
        ∑ p ∈ univ.filter (window (h:=h)), env p^2 := by
      rw [driftCost,mul_sum,sum_filter,sum_filter]
      apply sum_le_sum
      intro p _
      by_cases hw : window p
      · rw [ite_eq_left hw]
        split_ifs with hf
        · obtain ⟨h1,h2⟩ := (hL p).2.1 hf
          have h3 := (hpiv p).2.1
          exact (div_le_self (by unfold bothG; positivity) (by linarith : 1 ≤ e p)).trans h1
        · positivity
      · simp [hw,(hL p).1 hw]
    apply (hle.trans (mul_le_mul_of_nonneg_left hC.1 (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hQ.1 (by positivity))
    unfold theta
    exact le_of_eq (by field_simp)
  · refine ⟨6*D^2*J*E,by positivity,?_⟩
    filter_upwards [basic_small,hd,hj,he'] with h hs hL hC hQ
    obtain ⟨hh,hs⟩ := hs
    intro e hp
    have hpiv := pivot hh (by linarith) (by positivity : 0 < c*h^2) hp
    have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
    obtain ⟨hrt,_,hs3,hn,_⟩ := base hh hs
    have hle : driftCost e (fun p => ¬full p) ≤
        countW (fun p : Pt h => window p ∧ ¬full p)*(6*D^2*lam h^2) := by
      unfold countW
      rw [driftCost,sum_filter,← nsmul_eq_mul,← sum_const,sum_filter]
      apply sum_le_sum
      intro p _
      by_cases hw : window p
      · by_cases hf : full p
        · simp [hf]
        · rw [ite_eq_left hf,ite_eq_left (And.intro hw hf),div_le_iff₀ (hpiv p).1]
          have hn' : 0 ≤ outMass p := sum_nonneg fun q _ => hn p q
          have h1 : outMass p ^ 2 ≤ 3*e p := by nlinarith [(hpiv p).2.1,hs3 p]
          apply ((hL p).2.2 hf).trans
          linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ D^2*lam h^2 by positivity)]
      · simp [hw,(hL p).1 hw]
    apply (hle.trans (mul_le_mul_of_nonneg_right hC.2.1 (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hQ.1 (by positivity))
    apply le_of_eq
    calc
      _ = 6*D^2*J*(lam h^2 * (δ h*width h/h^2)) := by ring
      _ = _ := by rw [cut_scale hh hrt]; field_simp

end NLA.Statements.IE25ThreeD
end
