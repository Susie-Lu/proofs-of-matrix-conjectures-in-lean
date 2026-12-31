import PF01Proof.ComplexDim
namespace NLA.Statements.PF01.Eight.Pencil
open Matrix Finset Module
noncomputable section

/-- The pencil contains a nonzero matrix with two independent kernel vectors. -/
def Low (A : Submodule ℂ M4) : Prop :=
  ∃ G ∈ A, G ≠ 0 ∧ ∃ x y : C4, LinearIndependent ℂ ![x,y] ∧ G *ᵥ x = 0 ∧ G *ᵥ y = 0

/-- A map from four-space of rank at most two kills two independent vectors. -/
lemma two_ker {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : C4 →ₗ[ℂ] W) (d : finrank ℂ W ≤ 2) :
    ∃ x y : C4, LinearIndependent ℂ ![x,y] ∧ f x = 0 ∧ f y = 0 := by
  have e := f.finrank_range_add_finrank_ker
  have b := (LinearMap.range f).finrank_le
  have h : 2 ≤ finrank ℂ (LinearMap.ker f) := by
    rw [show finrank ℂ C4 = 4 by simp [C4]] at e
    omega
  obtain ⟨z,hz⟩ := exists_linearIndependent_of_le_finrank h
  have he := hz.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
  have heq : (LinearMap.ker f).subtype ∘ z = ![(z 0).val,(z 1).val] := by
    funext i
    fin_cases i <;> rfl
  rw [heq] at he
  exact ⟨_,_,he,(z 0).property,(z 1).property⟩

/-- In the absence of low-rank elements, evaluation of the coefficient span at a nonzero vector is
surjective. -/
lemma eval_full {V : Fin 8 → M4} (hs : ∀ i, (V i).IsSymm) (hn : ¬ Low (ann V))
    {w : C4} (hw : w ≠ 0) :
    Submodule.span ℂ (Set.range fun i => V i *ᵥ w) = ⊤ := by
  let U := Submodule.span ℂ (Set.range fun i => V i *ᵥ w)
  by_contra bad
  have h : U.dualAnnihilator ≠ ⊥ := fun he => bad (Submodule.dualAnnihilator_eq_bot_iff.mp he)
  obtain ⟨g,hg,gn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨z,rfl⟩ := (dotProductEquiv ℂ (Fin 4)).surjective g
  have hz : z ≠ 0 := fun e => gn (by rw [e,map_zero])
  have hzero (i) : z ⬝ᵥ V i *ᵥ w = 0 := (U.mem_dualAnnihilator _).mp hg _ (Submodule.subset_span ⟨i,rfl⟩)
  let G := vecMulVec w z + vecMulVec z w
  have hG : G ∈ ann V := by
    refine ⟨by unfold G IsSymm; rw [transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm],?_⟩
    intro i
    unfold G
    rw [Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
        dotProduct_comm _ z,dotProduct_comm _ w,(hs i).dotProduct_mulVec_comm (x := w),
        hzero,zero_add]
  have gnz : G ≠ 0 := by
    intro e
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! hh; exact hw (funext hh)
    have eq (j) : w i * z j + z i * w j = 0 := congrFun (congrFun e i) j
    have zi : z i = 0 := by
      have he := eq i
      rw [mul_comm (z i),← two_mul] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left hi
    apply hz
    funext j
    have he := eq j
    rw [zi,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  let f := (dotProductEquiv ℂ (Fin 4) w).prod (dotProductEquiv ℂ (Fin 4) z)
  have kill (x : C4) (hx : f x = 0) : G *ᵥ x = 0 := by
    have a : w ⬝ᵥ x = 0 := congrArg Prod.fst hx
    have b : z ⬝ᵥ x = 0 := congrArg Prod.snd hx
    simp only [G,add_mulVec,vecMulVec_mulVec,a,b,MulOpposite.op_zero,zero_smul,add_zero]
  obtain ⟨x,y,hl,hx,hy⟩ := two_ker f (by simp)
  exact hn ⟨G,hG,gnz,x,y,hl,kill x hx,kill y hy⟩

/-- Every complex matrix space of dimension at least two contains a nonzero singular element. -/
lemma singular (A : Submodule ℂ M4) (d : 2 ≤ finrank ℂ A) :
    ∃ G ∈ A, G ≠ 0 ∧ ∃ x : C4, x ≠ 0 ∧ G *ᵥ x = 0 := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank d
  have h := hv.map' A.subtype (Submodule.ker_subtype _)
  let B := (v 0).val
  let F := (v 1).val
  have eq : A.subtype ∘ v = ![B,F] := by funext i; fin_cases i <;> rfl
  rw [eq] at h
  by_cases hd : B.det = 0
  · exact ⟨B,(v 0).property,h.ne_zero 0,Matrix.exists_mulVec_eq_zero_iff.mpr hd⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (B⁻¹ * F).mulVecLin
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  refine ⟨F - c • B,A.sub_mem (v 1).property (A.smul_mem c (v 0).property),?_,x,hx.2,?_⟩
  · intro e
    have he : (-c) • B + (1 : ℂ) • F = 0 := by rw [neg_smul,one_smul,add_comm,← sub_eq_add_neg,e]
    exact one_ne_zero (LinearIndependent.pair_iff.mp h _ _ he).2
  have he : (B⁻¹ * F) *ᵥ x = c • x := hx.apply_eq_smul
  have e := congrArg (fun y => B *ᵥ y) he
  rw [mulVec_mulVec,← Matrix.mul_assoc,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mul,mulVec_smul] at e
  rw [sub_mulVec,smul_mulVec,e,sub_self]

/-- Choose inputs reducing pencil evaluation to at most a line, independent whenever a low-rank
element is present. -/
lemma pick_pair (A : Submodule ℂ M4) (da : finrank ℂ A ≤ 2) :
    ∃ x y : C4, x ≠ 0 ∧ (Low A → LinearIndependent ℂ ![x,y]) ∧
    finrank ℂ (LinearMap.range ((eval₂ x y).domRestrict A)) ≤ 1 := by
  have bound (G : M4) (hg : G ∈ A) (gn : G ≠ 0) (x y : C4)
      (hx : G *ᵥ x = 0) (hy : G *ᵥ y = 0) :
      finrank ℂ (LinearMap.range ((eval₂ x y).domRestrict A)) ≤ 1 := by
    let f := (eval₂ x y).domRestrict A
    have ne : LinearMap.ker f ≠ ⊥ := by
      intro h
      have hm : (⟨G,hg⟩ : A) ∈ LinearMap.ker f := by
        change (G *ᵥ x,G *ᵥ y) = (0,0)
        rw [hx,hy]
      rw [h,Submodule.mem_bot] at hm
      exact gn (congrArg Subtype.val hm)
    have e := f.finrank_range_add_finrank_ker
    have hn : finrank ℂ (LinearMap.ker f) ≠ 0 := fun hz => ne (Submodule.finrank_eq_zero.mp hz)
    change finrank ℂ (LinearMap.range f) ≤ 1
    omega
  by_cases hl : Low A
  · obtain ⟨G,hg,gn,x,y,hxy,hx,hy⟩ := hl
    exact ⟨x,y,hxy.ne_zero 0,fun _ => hxy,bound G hg gn x y hx hy⟩
  by_cases hd : 2 ≤ finrank ℂ A
  · obtain ⟨G,hg,gn,x,xn,hx⟩ := singular A hd
    exact ⟨x,0,xn,fun h => (hl h).elim,bound G hg gn x 0 hx (mulVec_zero _)⟩
  exact ⟨1,0,one_ne_zero,fun h => (hl h).elim,(LinearMap.finrank_range_le _).trans (by omega)⟩
end
end NLA.Statements.PF01.Eight.Pencil
