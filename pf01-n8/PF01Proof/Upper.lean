import PF01Proof.Invertible
namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

namespace Intertwine

/-- A nonscalar four-by-four matrix has at most seven independent symmetric intertwiners. -/
lemma sol_bound {M : M4} (ns : ∀ c : ℝ, M ≠ c • (1 : M4)) :
    finrank ℝ (sol M) ≤ 7 := by
  obtain ⟨v,hv⟩ : ∃ v : C4, LinearIndependent ℝ ![v,Mᵀ *ᵥ v] := by
    by_contra! hn
    obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := Mᵀ.mulVecLin) hn
    have he : Mᵀ = a • (1 : M4) := by
      apply Matrix.mulVec_injective
      funext x
      rw [smul_mulVec,one_mulVec]
      exact LinearMap.congr_fun ha x
    apply ns a
    rw [← transpose_transpose M,he,transpose_smul,transpose_one]
  let f : sol M →ₗ[ℝ] C4 := {
    toFun := fun P => P.val *ᵥ v
    map_add' := by intros; simp [add_mulVec]
    map_smul' := by intros; simp [smul_mulVec] }
  let K := (LinearMap.ker f).map (sol M).subtype
  have inc : K ≤ kill v (Mᵀ *ᵥ v) := by
    rintro _ ⟨P,hP,rfl⟩
    have eq : P.val *ᵥ v = 0 := hP
    refine ⟨P.property.1,?_⟩
    change (P.val *ᵥ v,P.val *ᵥ Mᵀ *ᵥ v) = (0,0)
    rw [mulVec_mulVec,← P.property.2,← mulVec_mulVec,eq,mulVec_zero]
  have b := kill_two (kill v (Mᵀ *ᵥ v)) (fun _ hx => hx.1) _ _ hv (fun _ hx => hx.2)
  have dk := (Submodule.finrank_mono inc).trans b
  unfold K at dk
  rw [Submodule.finrank_map_subtype_eq] at dk
  have he := f.finrank_range_add_finrank_ker
  have dr := (LinearMap.range f).finrank_le
  rw [show finrank ℝ C4 = 4 by simp [C4]] at dr
  omega

end Intertwine
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- In the invertible case the coupled space has dimension six and the intertwiner space seven. -/
theorem coupled_exact (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hw : IsUnit W) : finrank ℝ (coupled a b Z W) = 6 ∧
      finrank ℝ (Intertwine.sol (Z*W)) = 7 := by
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
  have lt : firstSpace a b Z W < Intertwine.sol (Z*W) := by
    apply lt_of_le_not_ge (first_sol pairing rowAxis colAxis)
    intro he
    have e := first_trace colAxis (he hi)
    rw [mul_nonsing_inv W det] at e
    norm_num at e
  have de := Submodule.finrank_lt_finrank_of_lt lt
  have ds : finrank ℝ (Intertwine.sol (Z*W)) ≤ 7 := by
    apply Intertwine.sol_bound
    intro c he
    have ht := Pair.ortho rowAxis.ext colAxis.ext.1
    rw [he,trace_smul,smul_eq_mul] at ht
    have cz := (mul_eq_zero.mp ht).resolve_right (by norm_num)
    rw [cz,zero_smul] at he
    exact rowAxis.nz (hw.mul_right_cancel (he.trans (Matrix.zero_mul W).symm))
  rw [← first_dim_unit hz]
  exact ⟨le_antisymm (Nat.le_of_lt_succ (de.trans_le ds)) hd,
    le_antisymm ds (lt_of_le_of_lt hd de)⟩
end
end NLA.Statements.PF01.Eight
