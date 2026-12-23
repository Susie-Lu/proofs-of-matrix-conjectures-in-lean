import IE25ThreeD.Kernel
import IE25ThreeD.Outflow
import IE25ThreeD.SurCost
/-! # Application of the cost estimates to the ball -/

noncomputable section
namespace NLA.Statements.IE25ThreeD

/-- On the ball the degree is at most six, outgoing mass at most three and the energy equals the edge sum.
-/
theorem trial_basics : TrialBasics := by
  intro h hh hs
  refine ⟨root_eq hh,degree_le hh,?_,forward_nonneg hh,A_energy⟩
  intro p
  rw [out_eq hh,wX_frac,wY_frac,wZ_frac]
  exact (add_le_add (add_le_add (frac_le hh _ _ _) (frac_le hh _ _ _))
    (frac_le hh _ _ _)).trans (by norm_num)

/-- The amplitude, count and edge bounds imply the injection cost estimate on the ball. -/
theorem ball_mass_bound (ha : AmplitudePart) (hc : CountsPart) (he : EdgePart) :
    MassPart := mass_of_bounds trial_basics ha hc he

/-- The cap loss and interior estimates bound both parts of the surplus cost for the trial pair. -/
theorem ball_surplus_bound (hl : LossPart) (ho : OutflowPart) (hc : CountsPart) (he : EdgePart)
    (ha : AmplitudePart) : SurplusPart :=
  surplus_of_bounds trial_basics pivot_bounds hl ho hc he ha

end NLA.Statements.IE25ThreeD
end
