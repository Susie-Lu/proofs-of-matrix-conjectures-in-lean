import IE24Planar.Parts
/-! A common surplus inequality and its strict propagation. -/

set_option autoImplicit false

noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset
open scoped Classical
open GridOrder
variable {h : ℝ} {Ω : Set (ℝ × ℝ)}

variable {r : ℝ} {e : Pt h Ω → ℝ}

/-- Contribution J from a predecessor in the common surplus inequality. -/
def injTerm (r : ℝ) (e : Pt h Ω → ℝ) (q p : Pt h Ω) :=
  forward q p / e q * (e q - outMass q + r * (outMass q - forward q p))

/-- The filtered sum over later indices is the outgoing mass. -/
lemma out_sum (q : Pt h Ω) :
    (∑ z ∈ univ.filter (fun z : Pt h Ω => Before q z), w h Ω q.val z.val) = outMass q := by
  rw [sum_filter]; rfl

/-- Excluding one later index subtracts its forward weight. -/
lemma out_other (q p : Pt h Ω) (hb : Before q p) :
    (∑ z ∈ univ.filter (fun z : Pt h Ω => Before q z ∧ z ≠ p), w h Ω q.val z.val) =
      outMass q - forward q p := by
  have he : univ.filter (fun z : Pt h Ω => Before q z ∧ z ≠ p) =
      (univ.filter (fun z : Pt h Ω => Before q z)).erase p := by
    ext; simp [and_comm]
  rw [he,← out_sum,forward,ite_eq_left hb]
  exact eq_sub_of_add_eq (sum_erase_add _ _ (by simp [hb]))

/-- RILU subtracts the outgoing mass discounted by r times the unused part, scaled by weight over
pivot. -/
lemma rilu_eq (hh : 0 < h) (hr : IsRILU h Ω r e) (p : Pt h Ω) :
    e p = a h Ω p - ∑ q, forward q p / e q * (outMass q - r * (outMass q - forward q p)) := by
  rw [hr p, sum_filter]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [w_symm p.val q.val]
  by_cases hb : Before q p
  · rw [out_other q p hb]
    have hw : forward q p = w h Ω q.val p.val := ite_eq_left hb
    rw [← hw]
    rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
    · simp [← hz]
    · rw [ite_eq_left ⟨hb,hz⟩]; ring
  · simp [forward,hb]

/-- PMILU covers the full incoming correction even with the unperturbed first pivot. -/
lemma pmilu_ge (hh : 0 < h) (hr : 0 < r) (he : IsPMILU h Ω r e) (p : Pt h Ω) :
    outMass p + ∑ q, (forward q p * (1+r) - forward q p / e q * outMass q) ≤ e p := by
  rw [he p,a_eq,sum_sub_distrib,← sum_mul]
  split_ifs with hp
  · have hz (q : Pt h Ω) : forward q p = 0 := ite_eq_right (hp q)
    simp [hz]
  · rw [sum_filter]
    have heq : (∑ q : Pt h Ω, if Before q p ∧ 0 < w h Ω p.val q.val then
        w h Ω p.val q.val / e q * ∑ z ∈ univ.filter (fun z : Pt h Ω => Before q z), w h Ω q.val z.val
        else 0) = ∑ q, forward q p / e q * outMass q := by
      apply sum_congr rfl
      intro q _
      rw [w_symm p.val q.val,out_sum]
      by_cases hb : Before q p
      · have hw : forward q p = w h Ω q.val p.val := ite_eq_left hb
        rw [← hw]
        rcases (forward_nonneg hh q p).eq_or_lt with hz|hz
        · simp [← hz]
        · rw [ite_eq_left ⟨hb,hz⟩]
      · simp [forward,hb]
    rw [heq]
    linarith [mul_nonneg hr.le (outMass_nonneg hh p)]

/-- If earlier pivots cover outgoing mass, the current surplus covers the sum of J. -/
lemma surplus_step (hh : 0 < h) (hr : 0 < r)
    (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e) (p : Pt h Ω)
    (ih : ∀ q, Before q p → outMass q ≤ e q) :
    outMass p + ∑ q, injTerm r e q p ≤ e p := by
  rcases he with he|he
  · rw [rilu_eq hh he p,a_eq,add_sub_assoc,← sum_sub_distrib]
    apply add_le_add_right
    apply sum_le_sum
    intro q _
    unfold injTerm
    by_cases hz : e q = 0
    · simpa [hz] using forward_nonneg hh q p
    · apply le_of_eq; field_simp; ring
  · apply le_trans _ (pmilu_ge hh hr he p)
    apply add_le_add_right
    apply sum_le_sum
    intro q _
    unfold injTerm
    rcases (forward_nonneg hh q p).eq_or_lt with hz|hw
    · simp [← hz]
    have hs := ih q (before_of_forward_pos hw)
    have hp := (hw.trans_le (forward_le_outMass hh q p)).trans_le hs
    field_simp
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs),mul_nonneg hr.le hw.le]

/-- Induction over the ordering gives nonnegative surplus for both recurrences. -/
lemma surplus (hh : 0 < h) (hr : 0 < r) (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e)
    (p : Pt h Ω) : outMass p ≤ e p := by
  induction p using (measure rank).wf.induction with
  | h p ih =>
    have hpre (q) (hb : Before q p) : outMass q ≤ e q := ih q (rank_lt hb)
    apply le_trans _ (surplus_step hh hr he p hpre)
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro q _
    unfold injTerm
    rcases (forward_nonneg hh q p).eq_or_lt with hz|hw
    · simp [← hz]
    have hs := hpre q (before_of_forward_pos hw)
    exact mul_nonneg (div_nonneg hw.le ((outMass_nonneg hh q).trans hs))
      (add_nonneg (sub_nonneg.mpr hs) (mul_nonneg hr.le (sub_nonneg.mpr (forward_le_outMass hh q p))))

/-- Each contribution to the surplus is nonnegative. -/
lemma inj_nn (hh : 0 < h) (hr : 0 < r) (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e)
    (q p : Pt h Ω) : 0 ≤ injTerm r e q p := by
  have hs := surplus hh hr he q
  exact mul_nonneg (div_nonneg (forward_nonneg hh q p) ((outMass_nonneg hh q).trans hs))
    (add_nonneg (sub_nonneg.mpr hs) (mul_nonneg hr.le (sub_nonneg.mpr (forward_le_outMass hh q p))))

/-- Vertices from which a directed positive path reaches the given vertex, including that vertex. -/
inductive Ancestor (z : Pt h Ω) : Pt h Ω → Prop
  | here : Ancestor z z
  | step {p q} : 0 < forward q p → Ancestor z p → Ancestor z q

/-- A second positive successor forces the first edge weight strictly below the outgoing sum. -/
lemma edge_lt_sum_of_branch (hh : 0 < h) {p q z : Pt h Ω} (hq : q ≠ z)
    (hz : 0 < forward p z) : forward p q < outMass p := by
  have he : forward p q + forward p z ≤ outMass p := by
    rw [← sum_pair hq (f := forward p)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => forward_nonneg hh p i)
  linarith

/-- Connectivity and one full branch exclude zero pivots, even at sinks. -/
theorem pivot_pos (hh : 0 < h) (hs : GraphOK h Ω) (hr : 0 < r)
    (he : IsRILU h Ω r e ∨ IsPMILU h Ω r e) (z : Pt h Ω) : 0 < e z := by
  by_contra! hn
  have hu := surplus hh hr he
  have zero_step (q p : Pt h Ω) (hw : 0 < forward q p) (hz : e p ≤ outMass p) :
      e q ≤ outMass q ∧ outMass q ≤ forward q p := by
    have hle := single_le_sum (f := fun i => injTerm r e i p)
      (fun i _ => inj_nn hh hr he i p) (mem_univ q)
    have h0 : injTerm r e q p ≤ 0 := by
      linarith [surplus_step hh hr he p (fun i _ => hu i)]
    have heq := hw.trans_le ((forward_le_outMass hh q p).trans (hu q))
    have h1 := nonpos_of_mul_nonpos_right h0 (div_pos hw heq)
    constructor
    · linarith [mul_nonneg hr.le (sub_nonneg.mpr (forward_le_outMass hh q p))]
    · by_contra! h
      linarith [hu q,mul_pos hr (sub_pos.mpr h)]
  have ha (p) (hp : Ancestor z p) : e p ≤ outMass p := by
    induction hp with
    | here => exact hn.trans (outMass_nonneg hh z)
    | step hw _ ih => exact (zero_step _ _ hw ih).1
  have only (p q) (hp : Ancestor z p) (hw : 0 < forward p q) :
      Ancestor z q ∧ outMass p ≤ forward p q := by
    cases hp with
    | here => exact False.elim (hw.not_ge (((forward_le_outMass hh z q).trans (hu z)).trans hn))
    | @step u v hv h =>
      have ht := (zero_step _ u hv (ha u h)).2
      have hqu : u = q := by
        by_contra ne
        exact (edge_lt_sum_of_branch hh ne hw).not_ge ht
      subst q
      exact ⟨h,ht⟩
  have all := hs.1 (Ancestor z) ⟨z,.here⟩ (by
    intro p q hp hw
    rw [← forward_add_reverse] at hw
    rcases lt_or_ge 0 (forward p q) with h|h
    · exact (only p q hp h).1
    · exact .step (by linarith) hp)
  obtain ⟨p,q,u,hne,hq,hv⟩ := hs.2
  exact (edge_lt_sum_of_branch hh hne (show 0 < forward p u by rw [hv]; norm_num)).not_ge
    (only p q (all p) (by rw [hq]; norm_num)).2

/-- Both schemes have strictly positive pivots under GraphOK and positive perturbation. -/
theorem positive_pivots : PositivePart := fun hh hs hr he => pivot_pos hh hs hr he

end NLA.Statements.IE24Planar
end
