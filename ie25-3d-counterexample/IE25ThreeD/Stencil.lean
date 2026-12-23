import IE25ThreeD.Faces
import IE25ThreeD.Transfer
/-! # The directed three-point stencil in rotated coordinates -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset MeasureTheory
open scoped Classical
variable {h : ℝ}

/-- A positive outgoing edge is a positive coordinate step. -/
lemma forward_cases {p q : Pt h} (hw : 0 < forward p q) :
    q.val = p.val + (1,0,0) ∨ q.val = p.val + (0,1,0) ∨ q.val = p.val + (0,0,1) := by
  have hb := before_of_forward_pos hw
  by_contra hn
  push Not at hn
  rw [forward,ite_eq_left hb,w, ite_eq_right hn.1,ite_eq_right hn.2.1,ite_eq_right hn.2.2] at hw
  rw [Before, Prod.Lex.toLex_lt_toLex] at hb
  simp only [Prod.Lex.toLex_lt_toLex] at hb
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hn hw
  split_ifs at hw <;> first | omega | exact lt_irrefl _ hw

/-- A weighted outgoing sum reduces to three face contributions. -/
lemma forward_sum (hh : 0 < h) (p : Pt h) (f : Pt h → ℝ) (X Y Z : ℝ)
    (hx : ∀ q : Pt h, q.val = p.val + (1,0,0) → f q = X)
    (hy : ∀ q : Pt h, q.val = p.val + (0,1,0) → f q = Y)
    (hz : ∀ q : Pt h, q.val = p.val + (0,0,1) → f q = Z) :
    ∑ q, forward p q * f q = wX h p.val * X + wY h p.val * Y + wZ h p.val * Z := by
  have aux (d : ℤ × ℤ × ℤ) (c m : ℝ)
      (hw : ∀ q : Pt h, q.val = p.val + d → forward p q = m)
      (hf : ∀ q : Pt h, q.val = p.val + d → f q = c)
      (he : m ≠ 0 → ∃ q : Pt h, q.val = p.val + d ∧ 0 < forward p q) :
      (∑ q : Pt h, if q.val = p.val + d then forward p q * f q else 0) = m * c := by
    by_cases hm : m = 0
    · rw [hm,zero_mul]
      apply sum_eq_zero
      intro q _
      split_ifs with hq
      · rw [hw q hq,hm,zero_mul]
      · rfl
    obtain ⟨q,hq,_⟩ := he hm
    rw [sum_eq_single q,ite_eq_left hq,hw q hq,hf q hq]
    · intro i _ hi
      exact ite_eq_right (fun ha => hi (Subtype.ext (ha.trans hq.symm)))
    · simp
  have h1 := aux (1,0,0) X (wX h p.val) (fun _ hq => W_X hq) hx (by
    intro hm
    unfold wX at hm
    by_contra hn
    have he : {b : ℝ × ℝ | b.1 ∈ seg ((p.val.2.1:ℝ)*h) h ∧ b.2 ∈ seg ((p.val.2.2:ℝ)*h) h ∧
        ((p.val.1:ℝ)*h+h/2)^2 + b.1^2 + b.2^2 < 1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun b hb => hn (plusX hh p _ _ hb.1 hb.2.1 hb.2.2)
    unfold seg at he
    rw [he] at hm
    simp at hm)
  have h2 := aux (0,1,0) Y (wY h p.val) (fun _ hq => W_Y hq) hy (by
    intro hm
    unfold wY at hm
    by_contra hn
    have he : {b : ℝ × ℝ | b.1 ∈ seg ((p.val.1:ℝ)*h) h ∧ b.2 ∈ seg ((p.val.2.2:ℝ)*h) h ∧
        b.1^2 + ((p.val.2.1:ℝ)*h+h/2)^2 + b.2^2 < 1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun b hb => hn (plusY hh p _ _ hb.1 hb.2.1 hb.2.2)
    unfold seg at he
    rw [he] at hm
    simp at hm)
  have h3 := aux (0,0,1) Z (wZ h p.val) (fun _ hq => W_Z hq) hz (by
    intro hm
    unfold wZ at hm
    by_contra hn
    have he : {b : ℝ × ℝ | b.1 ∈ seg ((p.val.1:ℝ)*h) h ∧ b.2 ∈ seg ((p.val.2.1:ℝ)*h) h ∧
        b.1^2 + b.2^2 + ((p.val.2.2:ℝ)*h+h/2)^2 < 1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun b hb => hn (plusZ hh p _ _ hb.1 hb.2.1 hb.2.2)
    unfold seg at he
    rw [he] at hm
    simp at hm)
  rw [← h1,← h2,← h3,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rcases (forward_nonneg hh p q).eq_or_lt with hw|hw
  · simp [← hw]
  rcases forward_cases hw with ha|ha|ha <;> simp [ha,Prod.ext_iff]

/-- Outgoing mass equals the sum of the three positive face fractions. -/
lemma out_eq (hh : 0 < h) (p : Pt h) :
    outMass p = wX h p.val + wY h p.val + wZ h p.val := by
  simpa [outMass] using forward_sum hh p (fun _ => 1) 1 1 1 (by simp) (by simp) (by simp)

/-- A face fraction is at most one. -/
lemma frac_le (hh : 0 < h) (x z y : ℝ) : frac h x z y ≤ 1 := by
  have hs : patch h x z y ⊆ Set.Icc (x-h/2) (x+h/2) ×ˢ Set.Icc (z-h/2) (z+h/2) :=
    fun _ hp => ⟨hp.1,hp.2.1⟩
  have hm := measureReal_mono (μ := volume) hs (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  rw [rect_area (by linarith) (by linarith)] at hm
  rw [frac,div_le_iff₀ (by positivity)]
  linarith

/-- Each directed weight is at most one. -/
lemma forward_le_one (hh : 0 < h) (p q : Pt h) : forward p q ≤ 1 := by
  rcases (forward_nonneg hh p q).eq_or_lt with hz|hw
  · rw [← hz]; norm_num
  rcases forward_cases hw with ha|ha|ha
  · rw [W_X ha,wX_frac]; exact frac_le hh _ _ _
  · rw [W_Y ha,wY_frac]; exact frac_le hh _ _ _
  · rw [W_Z ha,wZ_frac]; exact frac_le hh _ _ _

/-- The six incident faces give degree at most six. -/
theorem degree_le (hh : 0 < h) (p : Pt h) : a h p ≤ 6 := by
  have hout : outMass p ≤ 3 := by
    rw [out_eq hh,wX_frac,wY_frac,wZ_frac]
    exact (add_le_add (add_le_add (frac_le hh _ _ _) (frac_le hh _ _ _))
      (frac_le hh _ _ _)).trans (by norm_num)
  let I := univ.filter (fun q => 0 < forward q p)
  let S : Finset (ℤ × ℤ × ℤ) := {p.val-(1,0,0),p.val-(0,1,0),p.val-(0,0,1)}
  have hI : I.card ≤ 3 := by
    have hi : I.image Subtype.val ⊆ S := by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      simp only [S,mem_insert,mem_singleton,eq_sub_iff_add_eq]
      exact (forward_cases (mem_filter.mp hi).2).imp Eq.symm (Or.imp Eq.symm Eq.symm)
    rw [← card_image_of_injective I Subtype.val_injective]
    exact (card_le_card hi).trans (by simp [S,Prod.ext_iff])
  have hi : ∑ q, forward q p ≤ (I.card:ℝ) := by
    calc
      _ = ∑ q ∈ I, forward q p := by
        unfold I
        rw [sum_filter]
        apply sum_congr rfl
        intro q _
        split
        · rfl
        · exact le_antisymm (le_of_not_gt (by assumption)) (forward_nonneg hh _ _)
      _ ≤ ∑ _q ∈ I, (1:ℝ) := sum_le_sum fun q _ => forward_le_one hh q p
      _ = _ := by simp
  rw [degree_split]
  have hi' : (I.card:ℝ) ≤ 3 := by exact_mod_cast hI
  linarith

/-- Rotated coordinate increments for the positive x step. -/
lemma step_X {p q : Pt h} (hq : q.val = p.val + (1,0,0)) :
    layer q-layer p = h ∧ xi q-xi p = -2*h/Real.sqrt 6 ∧ v q-v p = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp [layer,xi,v,hq] <;> ring

/-- Rotated coordinate increments for the positive y step. -/
lemma step_Y {p q : Pt h} (hq : q.val = p.val + (0,1,0)) :
    layer q-layer p = h ∧ xi q-xi p = h/Real.sqrt 6 ∧ v q-v p = h/Real.sqrt 2 := by
  refine ⟨?_,?_,?_⟩ <;> simp [layer,xi,v,hq] <;> ring

/-- Rotated coordinate increments for the positive z step. -/
lemma step_Z {p q : Pt h} (hq : q.val = p.val + (0,0,1)) :
    layer q-layer p = h ∧ xi q-xi p = h/Real.sqrt 6 ∧ v q-v p = -(h/Real.sqrt 2) := by
  refine ⟨?_,?_,?_⟩ <;> simp [layer,xi,v,hq] <;> ring

/-- A forward edge increases the layer by h and changes each transverse coordinate by at most h. -/
lemma coord_step (hh : 0 < h) {p q : Pt h} (hw : 0 < forward p q) :
    layer q-layer p = h ∧ |xi q-xi p| ≤ h ∧ |v q-v p| ≤ h := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hs : 2 ≤ Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  have ht : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h3 : (2*h)/Real.sqrt 6 ≤ h := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : h/Real.sqrt 2 ≤ h := div_le_self hh.le ht
  have h5 : h/Real.sqrt 6 ≤ h := div_le_self hh.le (by linarith)
  rcases forward_cases hw with hx|hy|hz
  · obtain ⟨ha,hb,hc⟩ := step_X hx
    rw [ha,hb,hc,neg_mul,neg_div,abs_neg,abs_of_pos (by positivity),abs_zero]
    exact ⟨rfl,h3,hh.le⟩
  · obtain ⟨ha,hb,hc⟩ := step_Y hy
    rw [ha,hb,hc,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact ⟨rfl,h5,h4⟩
  · obtain ⟨ha,hb,hc⟩ := step_Z hz
    rw [ha,hb,hc,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact ⟨rfl,h5,h4⟩

/-- The forward increment of ξ is proportional to the sum of transverse weights minus twice the x weight.
-/
lemma delta_xi (hh : 0 < h) (p : Pt h) :
    deltaW xi p = (-2*wX h p.val + wY h p.val + wZ h p.val)*h/Real.sqrt 6 := by
  unfold deltaW
  rw [forward_sum hh p _ (-2*h/Real.sqrt 6) (h/Real.sqrt 6) (h/Real.sqrt 6)
    (fun _ hq => (step_X hq).2.1) (fun _ hq => (step_Y hq).2.1) (fun _ hq => (step_Z hq).2.1)]
  ring

/-- The forward increment of v is proportional to the difference of transverse weights. -/
lemma delta_v (hh : 0 < h) (p : Pt h) :
    deltaW v p = (wY h p.val - wZ h p.val)*h/Real.sqrt 2 := by
  unfold deltaW
  rw [forward_sum hh p _ 0 (h/Real.sqrt 2) (-(h/Real.sqrt 2))
    (fun _ hq => (step_X hq).2.2) (fun _ hq => (step_Y hq).2.2) (fun _ hq => (step_Z hq).2.2)]
  ring

end NLA.Statements.IE25ThreeD
end
