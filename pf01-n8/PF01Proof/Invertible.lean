import PF01Proof.TripleSpace
import PF01Proof.Lower
import PF01Proof.Projection

namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- First components intertwine ZW with its transpose. -/
lemma first_sol (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) :
    firstSpace a b Z W ≤ Intertwine.sol (Z * W) := by
  rintro _ ⟨⟨A,B⟩,ha,rfl⟩
  have e : A * W = Z * B := sub_eq_zero.mp ha.2
  have e' := congrArg transpose e
  rw [transpose_mul,transpose_mul,(pairing.sym ha.1.1).eq,(pairing.flip.sym ha.1.2).eq,
    (pairing.sym rowAxis.ext.1).eq,(pairing.flip.sym colAxis.ext.1).eq] at e'
  refine ⟨pairing.sym ha.1.1,?_⟩
  change Z * W * A = A * (Z*W)ᵀ
  rw [transpose_mul,(pairing.sym rowAxis.ext.1).eq,(pairing.flip.sym colAxis.ext.1).eq,
    Matrix.mul_assoc,e',← Matrix.mul_assoc A W,e,Matrix.mul_assoc]

/-- With invertible directions the first projection preserves coupled dimension. -/
lemma first_dim_unit (hz : IsUnit Z) (a b : Family) (W : Mat) :
    finrank ℝ (firstSpace a b Z W) = finrank ℝ (coupled a b Z W) := by
  let K := coupled a b Z W
  let F := (LinearMap.fst ℝ Mat Mat).domRestrict K
  have hi : Function.Injective F := by
    rintro ⟨⟨P,Q⟩,he⟩ ⟨⟨A,B⟩,hk⟩ e
    have hr : P * W = Z * Q := sub_eq_zero.mp he.2
    have hs : A * W = Z * B := sub_eq_zero.mp hk.2
    change P = A at e
    subst A
    have eq : Q = B := hz.mul_left_cancel (hr.symm.trans hs)
    subst B
    rfl
  have d := LinearMap.finrank_range_of_inj hi
  unfold F at d
  rw [LinearMap.range_domRestrict] at d
  exact d

/-- Invertible directions force an eigenspace of ZW of dimension at least three. -/
theorem triple_of_unit (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hw : IsUnit W) : ∃ c : ℝ, 3 ≤ finrank ℝ (Intertwine.eig (Z*W) c) := by
  have hz := unit_of_unit pairing rowAxis colAxis hw
  have hd := coupled_lower pairing rowAxis colAxis
  rw [← first_dim_unit hz] at hd
  have hZ := (pairing.sym rowAxis.ext.1).eq
  have hW := (pairing.flip.sym colAxis.ext.1).eq
  have hWI : W⁻¹.IsSymm := by
    unfold IsSymm
    rw [transpose_nonsing_inv,hW]
  have det := (Matrix.isUnit_iff_isUnit_det W).mp hw
  have hi : W⁻¹ ∈ Intertwine.sol (Z*W) := by
    refine ⟨hWI,?_⟩
    rw [transpose_mul,hW,hZ,Matrix.mul_assoc,mul_nonsing_inv W det,
      ← Matrix.mul_assoc,nonsing_inv_mul W det,Matrix.one_mul,Matrix.mul_one]
  apply Intertwine.triple
  by_contra! hsmall
  have eq := Submodule.eq_of_le_of_finrank_le (first_sol pairing rowAxis colAxis)
    ((Nat.le_of_lt_succ hsmall).trans hd)
  rw [← eq] at hi
  have e := first_trace colAxis hi
  rw [mul_nonsing_inv W det] at e
  norm_num at e

end
end NLA.Statements.PF01.Eight
