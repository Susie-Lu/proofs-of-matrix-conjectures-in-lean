import PF01Proof.LinePlane
import PF01Proof.LocalTransport
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W S T M A B : Mat} {f g : Cut → ℝ}
    {l n : Vec} {c r : ℝ}

/-- Membership in the sum of the intertwiner space and the line through S. -/
def shiftSol (M S A : Mat) := ∃ k t : ℝ, k ≠ 0 ∧ k • A - t • S ∈ Intertwine.sol M

/-- When S intertwines, a solution modulo S already intertwines. -/
lemma sol_shifted (h : shiftSol M S A) (hs : S ∈ Intertwine.sol M) :
    A ∈ Intertwine.sol M := by
  obtain ⟨k,t,kn,hk⟩ := h
  have e := (Intertwine.sol M).add_mem hk ((Intertwine.sol M).smul_mem t hs)
  rw [sub_add_cancel] at e
  simpa [inv_smul_smul₀ kn] using (Intertwine.sol M).smul_mem k⁻¹ e

/-- A solution modulo S sends n into the span of ℓ and Sn. -/
lemma shifted_action (he : M = r • (1 : Mat) + vecMulVec l n)
    (ln : l ≠ 0) (h : shiftSol M S A) :
    ∃ u v : ℝ, A *ᵥ n = u • l + v • S *ᵥ n := by
  obtain ⟨k,t,kn,hk⟩ := h
  obtain ⟨d,hd⟩ := (line_iff he ln hk.1).mp hk
  rw [sub_mulVec,smul_mulVec,smul_mulVec] at hd
  refine ⟨k⁻¹*d,k⁻¹*t,?_⟩
  rw [mul_smul,mul_smul,← smul_add,← sub_eq_iff_eq_add.mp hd,inv_smul_smul₀ kn]

/-- Transport between shifted solutions sends n and Tℓ into the plane spanned by ℓ and Sn. -/
lemma plane_action (he : M = r • (1 : Mat) + vecMulVec l n)
    (ln : l ≠ 0) (nn : n ≠ 0) (st : S*T = c • (1 : Mat))
    (ha : A.IsSymm) (eq : A*T=S*B) (ap : shiftSol M S A) (bp : shiftSol Mᵀ T B) :
    A ∈ preserve n (T *ᵥ l) (planeSpan l (S *ᵥ n)) := by
  let D := planeSpan l (S *ᵥ n)
  have dl := planeSpan_left l (S *ᵥ n)
  have dr := planeSpan_right l (S *ᵥ n)
  obtain ⟨u,v,e⟩ := shifted_action he ln ap
  have he' : Mᵀ = r • (1 : Mat) + vecMulVec n l := by
    rw [he,transpose_add,transpose_smul,transpose_one,transpose_vecMulVec]
  obtain ⟨u',v',e'⟩ := shifted_action he' nn bp
  refine ⟨ha,?_,?_⟩
  · rw [e]
    exact D.add_mem (D.smul_mem _ dl) (D.smul_mem _ dr)
  rw [mulVec_mulVec,eq,← mulVec_mulVec,e',mulVec_add,mulVec_smul,mulVec_smul,
    mulVec_mulVec,st,smul_mulVec,one_mulVec]
  exact D.add_mem (D.smul_mem _ dr) (D.smul_mem _ (D.smul_mem _ dl))

/-- The symmetric product of ℓ and Sn is excluded from the transport space. -/
lemma dyad_out (rowAxis : Axis a b X Z f) (tPos : T.PosDef)
    (ts : T*S = c • (1 : Mat)) (cn : c ≠ 0)
    (hz : Z.IsSymm) (zUnit : IsUnit Z) (ln : l ≠ 0) (nn : n ≠ 0)
    (zl : ∃ k : ℝ, Z *ᵥ n = k • l) :
    dyad l (S *ᵥ n) ∉ transported a b S T := by
  obtain ⟨k,hk⟩ := zl
  have kn : k ≠ 0 := by
    intro h
    rw [h,zero_smul] at hk
    exact nn (mulVec_injective_of_isUnit zUnit (hk.trans (mulVec_zero Z).symm))
  have nz : l ⬝ᵥ T *ᵥ l ≠ 0 :=
    fun e => ln (pd_kernel tPos (quad_zero tPos.posSemidef e))
  rintro ⟨_,B,hB,eq⟩
  have sy := tPos.isHermitian.isSymm
  have sym : (T*Z*T).IsSymm := by
    unfold IsSymm
    rw [transpose_mul,transpose_mul,sy.eq,hz.eq,Matrix.mul_assoc]
  have h0 : (dyad l (S *ᵥ n) * (T*Z*T)).trace = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq,trace_mul_comm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,ts,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,trace_smul,
      trace_mul_comm B Z,Pair.ortho rowAxis.ext hB,smul_zero]
  rw [dyad_trace sym,← mulVec_mulVec,← mulVec_mulVec,
    show T *ᵥ S *ᵥ n = c • n by rw [mulVec_mulVec,ts,smul_mulVec,one_mulVec],
    mulVec_smul,hk,mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at h0
  exact (mul_ne_zero two_ne_zero (mul_ne_zero cn (mul_ne_zero kn nz))) h0

/-- In the unaligned case transport cuts the six-dimensional plane constraint to dimension at most
five. -/
lemma transverse_bound (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (zUnit : IsUnit Z) (sPos : S.PosDef) (tPos : T.PosDef)
    (st : S*T = c • (1 : Mat)) (ts : T*S = c • (1 : Mat)) (cn : c ≠ 0)
    (he : Z*W = r • (1 : Mat) + vecMulVec l n) (ln : l ≠ 0) (nn : n ≠ 0)
    (ns : S ∉ Intertwine.sol (Z*W)) :
    finrank ℝ (transported a b S T ⊓ preserve n (T *ᵥ l)
      (planeSpan l (S *ᵥ n)) : Submodule ℝ Mat) ≤ 5 := by
  have hz := pairing.sym rowAxis.ext.1
  have hw := pairing.flip.sym colAxis.ext.1
  have zm : Z ∈ Intertwine.sol (Z*W) := by
    refine ⟨hz,?_⟩
    rw [transpose_mul,hz.eq,hw.eq,Matrix.mul_assoc]
  have bad := dyad_out rowAxis tPos ts cn hz zUnit ln nn ((line_iff he ln hz).mp zm)
  let U := preserve n (T *ᵥ l) (planeSpan l (S *ᵥ n))
  have le : finrank ℝ U ≤ 6 := preserve_bound (line_indep he ln sPos tPos st ns)
    (planeSpan_dim _ _) (planeSpan_right _ _) (fun e => nn (pd_kernel sPos (quad_zero sPos.posSemidef e)))
  have lt : transported a b S T ⊓ U < U := by
    apply lt_of_le_not_ge inf_le_right
    exact fun h' => bad (h' (dyad_preserve _ _ _ _)).1
  exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le le)

end
end NLA.Statements.PF01.Eight
