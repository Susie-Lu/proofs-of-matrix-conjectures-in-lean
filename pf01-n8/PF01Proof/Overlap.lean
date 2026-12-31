import PF01Proof.TraceDual
import PF01Proof.Active
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

variable {r q c d z w : Vec} {I J : Cut}

/-- An increment outside the opposite support is proportional to the opposite test line's normal. -/
lemma outer_increment (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) (ez : Z = dyad r q) (nq : q ≠ 0)
    (hd : Z *ᵥ d = 0) (hq : W *ᵥ q = 0)
    (hi : Active (fun i => X i *ᵥ d) z I) (hj : Active (fun i => Y i *ᵥ q) w J)
    {i : Idx} (him : i ∈ I) (hjm : i ∉ J) :
    ∃ k : ℝ, X i *ᵥ d - z = k • r := by
  refine constant_action pairing rowAxis colAxis colDim ez nq hq (t := (X i *ᵥ d - z) ⬝ᵥ w) ?_
  intro j
  have e := outside_orth hi hj (mixed_actions pairing rowAxis colAxis hd hq) him hjm j
  rw [dotProduct_sub,sub_eq_zero] at e
  exact e

/-- At most one first active index lies outside the opposite active set. -/
lemma overlap (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) (ez : Z = dyad r q) (nq : q ≠ 0)
    (hd : Z *ᵥ d = 0) (hq : W *ᵥ q = 0)
    (hi : Active (fun i => X i *ᵥ d) z I) (hj : Active (fun i => Y i *ᵥ q) w J) :
    (I \ J).card ≤ 1 := by
  by_contra! bad
  obtain ⟨i,him,j,hjm,ij⟩ := one_lt_card.mp bad
  obtain ⟨ii,ij'⟩ := mem_sdiff.mp him
  obtain ⟨ji,jj⟩ := mem_sdiff.mp hjm
  obtain ⟨k,ek⟩ := outer_increment pairing rowAxis colAxis colDim ez nq hd hq hi hj ii ij'
  obtain ⟨l,el⟩ := outer_increment pairing rowAxis colAxis colDim ez nq hd hq hi hj ji jj
  have ne : (⟨i,ii⟩ : I) ≠ ⟨j,ji⟩ := fun e => ij (congrArg Subtype.val e)
  have lin : LinearIndependent ℝ ![X i *ᵥ d - z,X j *ᵥ d - z] := by
    have hlin := hi.lin.comp ![⟨i,ii⟩,⟨j,ji⟩] (show Function.Injective ![(⟨i,ii⟩ : I),⟨j,ji⟩] by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [ne,ne.symm])
    have eq : (fun m : I => X m.val *ᵥ d - z) ∘ ![(⟨i,ii⟩ : I),⟨j,ji⟩] =
        ![X i *ᵥ d - z,X j *ᵥ d - z] := by funext m; fin_cases m <;> rfl
    rw [← eq]
    exact hlin
  have e : l • (X i *ᵥ d - z) + (-k) • (X j *ᵥ d - z) = 0 := by rw [ek,el]; module
  have el0 := (LinearIndependent.pair_iff.mp lin _ _ e).1
  rw [el0,zero_smul] at el
  exact (hi.mem j).mp ji (sub_eq_zero.mp el)

/-- In the oriented nonzero case the first support is contained in the second. -/
lemma nested (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) (ez : Z = dyad r q) (ew : W = dyad c d) (nq : q ≠ 0)
    (hd : Z *ᵥ d = 0) (hq : W *ᵥ q = 0)
    (hi : Active (fun i => X i *ᵥ d) z I) (hj : Active (fun i => Y i *ᵥ q) w J)
    (cr : c ⬝ᵥ r ≠ 0) : I ⊆ J := by
  intro i e
  by_contra ne
  obtain ⟨k,ek⟩ := outer_increment pairing rowAxis colAxis colDim ez nq hd hq hi hj e ne
  obtain ⟨m,_,mi,_⟩ := outside_pair hi.card hj.card
  have em : X m *ᵥ d = z := hi.off mi
  have h0 := dyad_orth pairing colAxis ew ((space a).sub_mem (rowAxis.mem i) (rowAxis.mem m))
  rw [sub_mulVec,em,ek,dotProduct_smul,smul_eq_mul] at h0
  rw [(mul_eq_zero.mp h0).resolve_right cr,zero_smul] at ek
  exact (hi.mem i).mp e (sub_eq_zero.mp ek)

end
end NLA.Statements.PF01.Eight
