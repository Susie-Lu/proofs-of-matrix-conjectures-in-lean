import PF01Proof.Support
import PF01Proof.Dyad
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A configuration constant outside a set of at most three indices with independent increments on
that set. -/
structure Active (p : Idx → Vec) (z : Vec) (I : Cut) : Prop where
  card : I.card ≤ 3
  mem : ∀ i, i ∈ I ↔ p i ≠ z
  lin : LinearIndependent ℝ (fun i : I => p i - z)

/-- Outside the active set each point equals the common value. -/
lemma Active.off {p : Idx → Vec} {z : Vec} {I : Cut} (h : Active p z I)
    {i : Idx} (hi : i ∉ I) : p i = z := not_ne_iff.mp (mt (h.mem i).mpr hi)

/-- The actions of the row coefficients on the chosen dyad factor have at most three independent
increments. -/
lemma active_action (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    {c d : Vec} (ew : W = dyad c d) (hc : c ≠ 0) (hd : Z *ᵥ d = 0) :
    ∃ z I, Active (fun i => X i *ᵥ d) z I := by
  obtain ⟨k,m,pd⟩ := pd_axis pairing.flip colAxis
  let T := k • (∑ i, Y i) + m • W
  let p := fun i => X i *ᵥ d
  let w := -(T *ᵥ ((∑ i, X i) *ᵥ d))
  have eq (s : Cut) (hs : s.card = 4) :
      (∑ i ∈ s, p i) ⬝ᵥ (w + T *ᵥ (∑ i ∈ s, p i)) = 0 := by
    have ea : (∑ i, X i) *ᵥ d = a s *ᵥ d + a sᶜ *ᵥ d := by
      rw [← add_mulVec,rowAxis.sum_action hd hs]
    have eb : w + T *ᵥ (a s *ᵥ d) = -(T *ᵥ (a sᶜ *ᵥ d)) := by
      unfold w
      rw [ea,mulVec_add]
      abel
    unfold p
    rw [← sum_mulVec,← rowAxis.action hd hs,eb,dotProduct_neg]
    exact neg_eq_zero.mpr (paired_quadratic pairing colAxis ew k m hs)
  have pc (i j) : c ⬝ᵥ (p i - p j) = 0 := by
    unfold p
    rw [← sub_mulVec]
    exact dyad_orth pairing colAxis ew ((space a).sub_mem (rowAxis.mem i) (rowAxis.mem j))
  obtain ⟨z,I,di,hi,li⟩ := Support.small_support p w 0 pd eq hc pc
  exact ⟨z,I,di,hi,li⟩

/-- Cut sums of actions on the respective kernel vectors are orthogonal. -/
lemma mixed_actions (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    {d r : Vec} (hd : Z *ᵥ d = 0) (hr : W *ᵥ r = 0) (s : Cut) (cutSize : s.card = 4) :
    (∑ i ∈ s, X i *ᵥ d) ⬝ᵥ (0 + ∑ i ∈ s, Y i *ᵥ r) = 0 := by
  rw [zero_add,← sum_mulVec,← sum_mulVec,← rowAxis.action hd cutSize,← colAxis.action hr cutSize,
    dotProduct_comm,(pairing.psdA s cutSize).isHermitian.isSymm.dotProduct_mulVec_comm,
    mulVec_mulVec,pairing.zero_self cutSize,zero_mulVec,dotProduct_zero]

/-- Two sets of size at most three leave two distinct indices unused. -/
lemma outside_pair {I J : Cut} (hi : I.card ≤ 3) (hj : J.card ≤ 3) :
    ∃ m n : Idx, m ∉ I ∧ m ∉ J ∧ n ∉ I ∧ n ∉ J ∧ m ≠ n := by
  have d : 1 < #(I ∪ J)ᶜ := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le I J
    omega
  obtain ⟨m,hm,n,hn,mn⟩ := one_lt_card.mp d
  simp only [mem_compl,mem_union,not_or] at hm hn
  exact ⟨m,n,hm.1,hm.2,hn.1,hn.2,mn⟩

/-- The mixed identity forces orthogonality of increments at distinct indices using two unused
indices. -/
lemma outside_orth {I J : Cut} {p q : Idx → Vec} {z w : Vec}
    (hp : Active p z I) (hq : Active q w J)
    (he : ∀ s : Cut, s.card = 4 → (∑ i ∈ s, p i) ⬝ᵥ (0 + ∑ i ∈ s, q i) = 0)
    {i : Idx} (hi : i ∈ I) (hj : i ∉ J) (j : Idx) :
    (p i - z) ⬝ᵥ (q j - w) = 0 := by
  by_cases h : j ∈ J
  · obtain ⟨m,n,mi,mj,ni,nj,mn⟩ := outside_pair hp.card hq.card
    have e := Support.mixed p q 0 0 he i m j n
      (fun e => mi (e ▸ hi)) (fun e => hj (e ▸ h)) (fun e => ni (e ▸ hi))
      (fun e => mj (e ▸ h)) mn (fun e => nj (e ▸ h))
    rw [hp.off mi,hq.off nj,hq.off hj,hq.off mj,sub_self,dotProduct_zero,add_zero] at e
    exact e
  rw [hq.off h,sub_self,dotProduct_zero]

end
end NLA.Statements.PF01.Eight
