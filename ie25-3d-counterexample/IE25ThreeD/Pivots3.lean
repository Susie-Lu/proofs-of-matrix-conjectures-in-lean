import IE25ThreeD.Graph
/-! # Positivity and propagation of pivot surplus -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Matrix Finset
open scoped Classical
variable {h r : ℝ} {e : Pt h → ℝ}

/-- The weight summed over later neighbours is the outgoing mass. -/
lemma out_sum (q : Pt h) :
    (∑ z ∈ univ.filter (fun z : Pt h => Before q z), w h q.val z.val) = outMass q := by
  rw [sum_filter]; rfl

/-- Each pivot is its degree plus injection minus the weighted predecessor ratios of outgoing mass to
pivot. -/
lemma pmilu_eq (hh : 0 < h) (he : IsPMILU h r e) (p : Pt h) :
    e p = a h p + inj r p - ∑ q, forward q p / e q * outMass q := by
  conv_lhs => rw [he p]
  unfold inj
  split_ifs with hp
  · have hz (q : Pt h) : forward q p = 0 := ite_eq_right (hp q)
    simp [hz]
  · rw [sum_filter,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro q _
    rw [w_symm p.val q.val,out_sum]
    by_cases hb : Before q p
    · have hw : forward q p = w h q.val p.val := ite_eq_left hb
      rw [← hw]
      rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
      · simp [← hz]
      · rw [ite_eq_left ⟨hb,hz⟩]
    · simp [forward,hb]

/-- Positive pivots dominate outgoing mass and propagate normalized surplus along forward edges. -/
theorem pivot_bounds : PivotPart := by
  intro h r hh hs hr e he p
  induction p using (measure rank).wf.induction with
  | h p ih =>
    have ha := (positive_connected hh hs).1 p
    have heq := pmilu_eq hh he p
    have hk : surplusK e p = inj r p + ∑ q, forward q p * normZ e q := by
      unfold surplusK
      rw [heq,degree_split]
      have hm : (∑ q, forward q p) - (∑ q, forward q p / e q * outMass q) =
          ∑ q, forward q p * normZ e q := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro q _
        rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
        · simp [← hz]
        have hq := (ih q (rank_lt (before_of_forward_pos hz))).1
        unfold normZ surplusK
        field_simp
      linarith only [hm]
    have hsum : 0 ≤ ∑ q, forward q p * normZ e q := by
      apply sum_nonneg
      intro q _
      rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
      · simp [← hz]
      exact mul_nonneg hz.le (ih q (rank_lt (before_of_forward_pos hz))).2.2.2.2.1
    have hi : 0 ≤ inj r p ∧ inj r p ≤ r * a h p := by
      unfold inj
      split <;> simp [mul_nonneg hr.le ha.le]
    have hl : outMass p ≤ e p := sub_nonneg.mp (show 0 ≤ surplusK e p from
      hk.symm ▸ add_nonneg hi.1 hsum)
    have hp : 0 < e p := by
      by_cases hf : ∀ q, ¬ Before q p
      · simpa [he p,hf] using ha
      · rw [inj, ite_eq_right hf, surplusK] at hk
        linarith [mul_pos hr ha,outMass_nonneg hh p]
    have hu : e p ≤ (1+r)*a h p := by
      have hnn : 0 ≤ ∑ q, forward q p / e q * outMass q := by
        apply sum_nonneg
        intro q _
        rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
        · simp [← hz]
        exact mul_nonneg (div_nonneg hz.le (ih q (rank_lt (before_of_forward_pos hz))).1.le) (outMass_nonneg hh q)
      linarith only [heq, hi.2, hnn]
    exact ⟨hp,hl,hu,hk,div_nonneg (sub_nonneg.mpr hl) hp.le,
      (div_le_one hp).mpr (sub_le_self _ (outMass_nonneg hh p))⟩

end NLA.Statements.IE25ThreeD
end
