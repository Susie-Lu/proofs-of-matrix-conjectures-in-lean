import PF01Proof.TripleLine
import PF01Proof.Dyad
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {M A S T : Mat} {l n : Vec} {c r : ℝ}

/-- For a scalar plus a rank-one matrix, symmetric intertwining reduces to mapping one specified
vector into a line. -/
lemma line_iff (he : M = r • (1 : Mat) + vecMulVec l n) (ln : l ≠ 0)
    (ha : A.IsSymm) : A ∈ Intertwine.sol M ↔ ∃ a : ℝ, A *ᵥ n = a • l := by
  have test : A ∈ Intertwine.sol M ↔ (A * Mᵀ).IsSymm := by
    change (A.IsSymm ∧ M*A = A*Mᵀ) ↔ (A*Mᵀ)ᵀ = A*Mᵀ
    rw [transpose_mul,transpose_transpose,ha.eq,and_iff_right ha]
  rw [test,he,transpose_add,transpose_smul,transpose_one,transpose_vecMulVec,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,mul_vecMulVec]
  unfold IsSymm
  rw [transpose_add,transpose_smul,ha.eq,add_right_inj]
  constructor
  · intro eq
    obtain ⟨i,hi⟩ : ∃ i, l i ≠ 0 := by by_contra! h; exact ln (funext h)
    refine ⟨(A *ᵥ n) i / l i,?_⟩
    funext j
    change (A *ᵥ n) j = _ / _ * l j
    rw [div_mul_eq_mul_div,eq_div_iff hi]
    exact congrArg (fun B : Mat => B i j) eq
  rintro ⟨a,h⟩
  rw [h,transpose_vecMulVec]
  ext i j
  simp [vecMulVec]
  ring

/-- The two input vectors n and Tℓ are independent in the unaligned case. -/
lemma line_indep (he : M = r • (1 : Mat) + vecMulVec l n) (ln : l ≠ 0)
    (sPos : S.PosDef) (tPos : T.PosDef) (st : S*T = c • (1 : Mat))
    (ns : S ∉ Intertwine.sol M) : LinearIndependent ℝ ![n,T *ᵥ l] := by
  apply linearIndependent_fin2.mpr
  refine ⟨fun e => ln (mulVec_injective_of_isUnit tPos.isUnit (e.trans (mulVec_zero T).symm)),?_⟩
  intro k hk
  change k • T *ᵥ l = n at hk
  apply ns
  apply (line_iff he ln sPos.isHermitian.isSymm).mpr
  exact ⟨k*c,by rw [← hk,mulVec_smul,mulVec_mulVec,st,smul_mulVec,one_mulVec,mul_smul]⟩

/-- Symmetric matrices sending both specified vectors into D. -/
def preserve (x y : Vec) (D : Submodule ℝ Vec) : Submodule ℝ Mat where
  carrier := {P | P.IsSymm ∧ P *ᵥ x ∈ D ∧ P *ᵥ y ∈ D}
  zero_mem' := ⟨isSymm_zero,by simp,by simp⟩
  add_mem' := fun h k => ⟨h.1.add k.1,by rw [add_mulVec]; exact D.add_mem h.2.1 k.2.1,
    by rw [add_mulVec]; exact D.add_mem h.2.2 k.2.2⟩
  smul_mem' := fun c P h => ⟨h.1.smul _,by rw [smul_mulVec]; exact D.smul_mem _ h.2.1,
    by rw [smul_mulVec]; exact D.smul_mem _ h.2.2⟩

/-- Requiring two independent inputs to land in a plane leaves at most six dimensions of symmetric
matrices. -/
lemma preserve_bound {x y z : Vec} (hl : LinearIndependent ℝ ![x,y])
    {D : Submodule ℝ Vec} (hd : finrank ℝ D ≤ 2) (hz : z ∈ D) (ne : x ⬝ᵥ z ≠ 0) :
    finrank ℝ (preserve x y D) ≤ 6 := by
  let U := preserve x y D
  have de := eval_pair_dim (U := U) (fun _ hp => hp.1) hl
  have lt : U.map (Intertwine.eval₂ x y) < D.prod D := by
    apply lt_of_le_not_ge
    · rintro _ ⟨P,hp,rfl⟩
      exact ⟨hp.2.1,hp.2.2⟩
    intro h
    obtain ⟨P,hp,e⟩ := h (show (0,z) ∈ D.prod D from ⟨D.zero_mem,hz⟩)
    have a : P *ᵥ x = 0 := congrArg Prod.fst e
    have b : P *ᵥ y = z := congrArg Prod.snd e
    apply ne
    rw [← b,hp.1.dotProduct_mulVec_comm,a,dotProduct_zero]
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at d
  exact de.trans (Nat.add_le_add (Nat.le_of_lt_succ (d.trans_le (Nat.add_le_add hd hd))) (le_refl 3))

/-- The span of the two specified vectors. -/
def planeSpan (l m : Vec) := Submodule.span ℝ (Set.range ![l,m])
/-- The first generator lies in the span. -/
lemma planeSpan_left (l m : Vec) : l ∈ planeSpan l m := Submodule.subset_span ⟨0,rfl⟩
/-- The second generator lies in the span. -/
lemma planeSpan_right (l m : Vec) : m ∈ planeSpan l m := Submodule.subset_span ⟨1,rfl⟩
/-- Two vectors span at most two dimensions. -/
lemma planeSpan_dim (l m : Vec) : finrank ℝ (planeSpan l m) ≤ 2 := by
  exact (finrank_range_le_card (R := ℝ) ![l,m]).trans (by simp)

/-- The symmetric product maps both inputs into the span of its factors. -/
lemma dyad_preserve (x y l m : Vec) : dyad l m ∈ preserve x y (planeSpan l m) := by
  have h (v : Vec) : dyad l m *ᵥ v ∈ planeSpan l m := by
    rw [dyad_action]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (planeSpan_left l m))
      (Submodule.smul_mem _ _ (planeSpan_right l m))
  exact ⟨dyad_sym _ _,h _,h _⟩

end
end NLA.Statements.PF01.Eight
