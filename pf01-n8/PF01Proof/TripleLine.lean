import PF01Proof.Comm
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {M Z W : Mat} {c : ℝ}

/-- A traceless matrix with a three-dimensional eigenspace is a scalar plus an outer product of trace
minus four times the scalar. -/
lemma triple_line (ht : M.trace = 0) (hc : finrank ℝ (Intertwine.eig M c) = 3) :
    ∃ l n : Vec, M = c • (1 : Mat) + vecMulVec l n ∧ n ⬝ᵥ l = -4*c := by
  let A := M - c • (1 : Mat)
  have he : nulls A = Intertwine.eig M c := by
    ext x
    rw [Intertwine.mem_eig]
    change A *ᵥ x = 0 ↔ _
    unfold A; rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]
  have d := null_rank A
  rw [he,hc] at d
  obtain ⟨x,hx⟩ := finrank_le_one_iff.mp
    (show finrank ℝ (LinearMap.range A.mulVecLin) ≤ 1 by omega)
  choose n hn using fun j : Fin 4 => hx ⟨A *ᵥ Pi.single j 1, Pi.single j 1, rfl⟩
  have e : A = vecMulVec x.val n := by
    ext i j
    have h : n j • x.val = A *ᵥ Pi.single j 1 := congrArg Subtype.val (hn j)
    rw [mulVec_single_one] at h
    exact (congrFun h.symm i).trans (mul_comm _ _)
  refine ⟨x.val,n,?_,?_⟩
  · rw [← e]; unfold A; abel
  rw [dotProduct_comm,← trace_vecMulVec,← e]
  unfold A
  rw [trace_sub,ht,trace_smul]
  norm_num
  ring

/-- The triple eigenvalue of an invertible matrix is nonzero. -/
lemma triple_nonzero (hm : IsUnit M) (hc : finrank ℝ (Intertwine.eig M c) = 3) : c ≠ 0 := by
  obtain ⟨x,hx,xn,_⟩ := Intertwine.perp_in (Intertwine.eig M c) (by omega) 0
  have e := Intertwine.mem_eig.mp hx
  intro h
  rw [h,zero_smul] at e
  exact xn (mulVec_injective_of_isUnit hm (e.trans (mulVec_zero M).symm))

/-- The exceptional line complements the triple eigenspace. -/
lemma triple_split (cn : c ≠ 0) {l n : Vec}
    (he : M = c • (1 : Mat) + vecMulVec l n) (hn : n ⬝ᵥ l = -4*c) :
    M *ᵥ l = (-3*c) • l ∧ ∀ x : Vec, ∃ y ∈ Intertwine.eig M c,
      ∃ t : ℝ, x = y + t • l := by
  have nz : n ⬝ᵥ l ≠ 0 := hn.symm ▸ mul_ne_zero (by norm_num) cn
  constructor
  · rw [he,add_mulVec,smul_mulVec,one_mulVec,outer_action,hn,← add_smul]
    congr 1
    ring
  intro x
  let t := (n ⬝ᵥ x) / (n ⬝ᵥ l)
  refine ⟨x - t • l,?_,t,(sub_add_cancel ..).symm⟩
  rw [Intertwine.mem_eig,he,add_mulVec,smul_mulVec,one_mulVec,outer_action,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self,zero_smul,add_zero]

/-- The exceptional direction is W-orthogonal to the triple eigenspace. -/
lemma triple_perp (hz : Z.IsSymm) (hw : W.IsSymm) (cn : c ≠ 0)
    {l : Vec} (hl : (Z*W) *ᵥ l = (-3*c) • l) {x : Vec}
    (hx : x ∈ Intertwine.eig (Z*W) c) : x ⬝ᵥ W *ᵥ l = 0 := by
  have e : x ⬝ᵥ W *ᵥ ((Z*W) *ᵥ l) = ((Z*W) *ᵥ x) ⬝ᵥ W *ᵥ l := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hw.eq,
      dotProduct_mulVec,← mulVec_transpose,hz.eq]
  rw [hl,Intertwine.mem_eig.mp hx,mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at e
  exact (mul_eq_zero.mp (show c * (x ⬝ᵥ W *ᵥ l) = 0 by linarith)).resolve_left cn

end
end NLA.Statements.PF01.Eight
