import PF01Proof.Bi
import PF01Proof.Upper
import PF01Proof.Axis
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W S T : Mat} {f g : Cut → ℝ}
  {p : Fin 8 → V2}

/-- Rows P in the first span admitting a partner Q in the second with PT = SQ. -/
def transported (a b : Family) (S T : Mat) : Submodule ℝ Mat where
  carrier := {P | P ∈ space a ∧ ∃ Q ∈ space b, P*T = S*Q}
  zero_mem' := ⟨(space a).zero_mem,0,(space b).zero_mem,by simp⟩
  add_mem' := by
    rintro P R ⟨hp,Q,hq,eq⟩ ⟨hr,D,hd,ed⟩
    exact ⟨(space a).add_mem hp hr,Q+D,(space b).add_mem hq hd,
      by rw [Matrix.add_mul,eq,ed,Matrix.mul_add]⟩
  smul_mem' := by
    rintro r P ⟨hp,Q,hq,eq⟩
    exact ⟨(space a).smul_mem r hp,r • Q,(space b).smul_mem r hq,
      by rw [Matrix.smul_mul,eq,Matrix.mul_smul]⟩

/-- Transportable rows intertwine ST with its transpose. -/
lemma transported_sol (pairing : Pair a b) (sPos : S.PosDef) (tPos : T.PosDef) :
    transported a b S T ≤ Intertwine.sol (S*T) := by
  rintro A ⟨ha,B,hb,e⟩
  have hs := sPos.isHermitian.isSymm.eq
  have ht := tPos.isHermitian.isSymm.eq
  have eq := congrArg transpose e
  rw [transpose_mul,transpose_mul,hs,ht,(pairing.sym ha).eq,(pairing.flip.sym hb).eq] at eq
  refine ⟨pairing.sym ha,?_⟩
  rw [transpose_mul,ht,hs,Matrix.mul_assoc,eq,← Matrix.mul_assoc A T,e,Matrix.mul_assoc]

/-- Positive definite transport cannot carry the first axis into the opposite span. -/
lemma not_transport (pairing : Pair a b) (rowAxis : Axis a b X Z f) (sPos : S.PosDef) (tPos : T.PosDef) :
    Z ∉ transported a b S T := by
  rintro ⟨_,Q,hq,he⟩
  apply rowAxis.nz
  apply sandwich_zero (pairing.sym rowAxis.ext.1) sPos tPos
  rw [Matrix.mul_assoc S⁻¹,he,← Matrix.mul_assoc S⁻¹,
    nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp sPos.isUnit),Matrix.one_mul]
  exact Pair.ortho rowAxis.ext hq

/-- Common sums on cuts detected by two forms give at least eight independent transportable rows. -/
lemma transport_big (pairing : Pair a b) (twoForms : Bi p) (rowFixed : FixedSum p a S)
    (colFixed : FixedSum p b T) : 8 ≤ finrank ℝ (transported a b S T) := by
  have inc : localSpan p a ≤ transported a b S T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    refine ⟨member _ _ s.property.1,b s.valᶜ,member _ _ (card_compl8 s.property.1),?_⟩
    rw [← rowFixed _ s.property,← colFixed _ s.property]
    exact pairing.cross s.property.1
  obtain ⟨X,hx,ex⟩ := pairing.bi_coords twoForms
  let F (i : Fin 8) : transported a b S T := ⟨X i,inc (hx i)⟩
  have hl : LinearIndependent ℝ F :=
    LinearIndependent.of_comp (transported a b S T).subtype (Pair.independent ex)
  simpa using hl.fintype_card_le_finrank

/-- The two positive definite common sums multiply to a nonzero scalar matrix. -/
lemma transport_scalar (pairing : Pair a b) (twoForms : Bi p) (rowFixed : FixedSum p a S)
    (colFixed : FixedSum p b T) : ∃ c : ℝ, c ≠ 0 ∧ S*T = c • (1 : Mat) ∧ T*S = c • (1 : Mat) := by
  have ps := pairing.bi_pd twoForms rowFixed
  have pt := pairing.flip.bi_pd twoForms colFixed
  have big := (transport_big pairing twoForms rowFixed colFixed).trans (Submodule.finrank_mono (transported_sol pairing ps pt))
  obtain ⟨c,hc⟩ : ∃ c : ℝ, S*T = c • (1 : Mat) := by
    by_contra! bad
    exact (by decide : ¬8 ≤ 7) (big.trans (Intertwine.sol_bound bad))
  refine ⟨c,?_,hc,?_⟩
  · intro cz
    rw [cz,zero_smul] at hc
    exact (ps.isUnit.mul pt.isUnit).ne_zero hc
  have eq := congrArg transpose hc
  rwa [transpose_mul,pt.isHermitian.isSymm.eq,ps.isHermitian.isSymm.eq,
    transpose_smul,transpose_one] at eq

/-- At every cut the row and complementary column can be adjusted along their axes to satisfy
transport. -/
lemma adjusted_pair (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (twoForms : Bi p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T)
    (s : Cut) (cutSize : s.card = 4) :
    ∃ r t : ℝ, (a s - r • Z)*T = S*(b sᶜ - t • W) := by
  let U := Submodule.span ℝ {Z*T} ⊔ Submodule.span ℝ {S*W}
  let G (i : Fin 8) := X i * T - S * ((1/4 : ℝ) • (∑ j, Y j) - Y i)
  have e (w : Cut) (hw : w.card = 4) :
      U.mkQ (∑ i ∈ w, G i) = U.mkQ (a w * T - S * b wᶜ) := by
    have ey : ∑ i ∈ w, ((1/4 : ℝ) • (∑ j, Y j) - Y i) = b wᶜ - g wᶜ • W := by
      rw [sum_sub_distrib,sum_const,hw,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
        show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,one_smul,colAxis.rep _ (card_compl8 hw),
        add_sub_cancel_right,← sum_add_sum_compl w Y]
      abel
    have ex : ∑ i ∈ w, X i = a w - f w • Z := by rw [rowAxis.rep w hw,add_sub_cancel_right]
    have z : U.mkQ (Z*T) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
      (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
    have l : U.mkQ (S*W) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    unfold G
    rw [sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,ey,ex,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    simp only [map_sub,map_smul,z,l,smul_zero,sub_zero]
  have det := twoForms.detect (fun i => U.mkQ (G i)) (by
    intro w hw
    rw [← map_sum,e w hw.1,← rowFixed w hw,← colFixed w hw,pairing.cross hw.1,sub_self,map_zero])
  have mem : a s * T - S * b sᶜ ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (a s * T - S * b sᶜ) = 0
    rw [← e s cutSize,map_sum]
    exact sum_eq_zero fun i _ => det i
  obtain ⟨A,hA,B,hB,he⟩ := Submodule.mem_sup.mp mem
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hA
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hB
  refine ⟨r,-t,?_⟩
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul]
  linear_combination (norm := module) -he

end
end NLA.Statements.PF01.Eight
