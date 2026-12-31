import PF01Proof.Active
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- Two differences based at the third index and the correction direction are independent. -/
lemma axis_three (rowAxis : Axis a b X Z f) {i j k : Idx} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LinearIndependent ℝ ![X i - X k, X j - X k, Z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at hg
  let c : Idx → ℝ := fun l => (if l = i then g 0 else 0) + (if l = j then g 1 else 0) -
    (if l = k then g 0 + g 1 else 0)
  have e : ∑ l, c l • X l = -(g 2 • Z) := by
    simp only [c,sub_smul,add_smul,ite_smul,zero_smul,sum_sub_distrib,sum_add_distrib,
      sum_ite_eq',mem_univ,↓reduceIte]
    rw [← eq_neg_of_add_eq_zero_left hg,smul_sub,smul_sub]
    abel
  have hc := Pair.detect rowAxis.coord c (by
    intro t ht
    rw [e,Matrix.neg_mul,trace_neg,Matrix.smul_mul,trace_smul,rowAxis.ext.2 t ht,smul_zero,neg_zero])
  have a0 := hc i
  have a1 := hc j
  simp [c,ij,ik,jk,ij.symm] at a0 a1
  rw [a0,a1,zero_smul,zero_smul,zero_add,zero_add] at hg
  have a2 := (smul_eq_zero.mp hg).resolve_right rowAxis.nz
  intro l
  fin_cases l <;> assumption

/-- Three row coefficients cannot agree on two independent kernel vectors. -/
lemma no_three_repeat (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    {x y : Vec} (hl : LinearIndependent ℝ ![x,y]) (hx : Z *ᵥ x = 0) (hy : Z *ᵥ y = 0)
    {i j k : Idx} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xi : X i *ᵥ x = X k *ᵥ x) (xj : X j *ᵥ x = X k *ᵥ x)
    (yi : X i *ᵥ y = X k *ᵥ y) (yj : X j *ᵥ y = X k *ᵥ y) : False := by
  obtain ⟨r,t,pd⟩ := pd_axis pairing.flip colAxis
  let T := r • (∑ l, Y l) + t • W
  have ht : T ∈ space b := (space b).add_mem ((space b).smul_mem _ colAxis.total_mem)
    ((space b).smul_mem _ colAxis.ext.1)
  have tr (m : Idx) : (X m * T).trace = r := by
    have z : (X m * W).trace = 0 := by rw [trace_mul_comm]; exact Pair.ortho colAxis.ext (rowAxis.mem m)
    obtain ⟨s,hs⟩ : ∃ s : Cut, s.card = 4 := ⟨{0,1,2,3},by decide⟩
    have e := congrArg (fun P : Mat => (X m * P).trace) (colAxis.sums hs)
    simp only [Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,z,smul_zero,add_zero,
      rowAxis.coord _ _ hs,rowAxis.coord _ _ (card_compl8 hs)] at e
    unfold T
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
      z,smul_zero,add_zero,← e]
    by_cases hm : m ∈ s <;> simp [miss,hm]
  have sym (l) := pairing.sym (rowAxis.mem l)
  refine plane_lemma x y hl ![X i-X k,X j-X k,Z] ?_ ?_ ?_ (axis_three rowAxis ij ik jk) T pd ?_
  · intro l
    fin_cases l
    · exact (sym i).sub (sym k)
    · exact (sym j).sub (sym k)
    exact pairing.sym rowAxis.ext.1
  · intro l
    fin_cases l <;> simp [sub_mulVec,xi,xj,hx]
  · intro l
    fin_cases l <;> simp [sub_mulVec,yi,yj,hy]
  · intro l
    fin_cases l <;> simp [Matrix.sub_mul,tr,Pair.ortho rowAxis.ext ht]

/-- The two active sets for independent kernel directions must be disjoint triples. -/
lemma joint_sets (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    {x y z w : Vec} (hl : LinearIndependent ℝ ![x,y]) (hx : Z *ᵥ x = 0) (hy : Z *ᵥ y = 0)
    {I J : Cut} (hi : Active (fun i => X i *ᵥ x) z I) (hj : Active (fun i => X i *ᵥ y) w J) :
    I.card = 3 ∧ J.card = 3 ∧ (I ∩ J).card = 0 := by
  have lb : 6 ≤ (I ∪ J).card := by
    by_contra! bad
    let K := (I ∪ J)ᶜ
    have d : 3 ≤ K.card := by unfold K; rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨i,hi',j,hj',ij⟩ := one_lt_card.mp (show 1 < #(K.erase k) by
      rw [card_erase_of_mem hk]; omega)
    obtain ⟨ik,im⟩ := mem_erase.mp hi'
    obtain ⟨jk,jm⟩ := mem_erase.mp hj'
    simp only [K,mem_compl,mem_union,not_or] at im jm hk
    exact no_three_repeat pairing rowAxis colAxis hl hx hy ij ik jk
      ((hi.off im.1).trans (hi.off hk.1).symm) ((hi.off jm.1).trans (hi.off hk.1).symm)
      ((hj.off im.2).trans (hj.off hk.2).symm) ((hj.off jm.2).trans (hj.off hk.2).symm)
  have := card_union_add_card_inter I J
  have := hi.card
  have := hj.card
  omega

end
end NLA.Statements.PF01.Eight
