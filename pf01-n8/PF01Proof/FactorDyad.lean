import PF01Proof.Dyad
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A nonzero symmetric form orthogonal to a positive definite matrix has an isotropic vector outside
its kernel. -/
lemma real_null_cone (hs : Z.IsSymm) (hn : Z ≠ 0) {T : Mat}
    (pd : T.PosDef) (ht : (Z*T).trace = 0) :
    ∃ x : Vec, x ⬝ᵥ Z *ᵥ x = 0 ∧ Z *ᵥ x ≠ 0 := by
  have aux (A : Mat) (sy : A.IsSymm) (ne : A ≠ 0) (tr : (A*T).trace = 0) :
      ∃ y : Vec, y ⬝ᵥ A *ᵥ y < 0 := by
    by_contra! h
    have ps : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr sy) (fun x => by simpa using h x)
    exact ne (pd.isUnit.mul_right_cancel
      ((product_zero ps pd.posSemidef tr).trans (Matrix.zero_mul T).symm))
  obtain ⟨y,hy⟩ := aux Z hs hn ht
  obtain ⟨x,hx⟩ := aux (-Z) hs.neg (neg_ne_zero.mpr hn) (by rw [Matrix.neg_mul,trace_neg,ht,neg_zero])
  rw [neg_mulVec,dotProduct_neg,neg_lt_zero] at hx
  let r := (x ⬝ᵥ Z *ᵥ y) / (x ⬝ᵥ Z *ᵥ x)
  let w := y - r • x
  have he : x ⬝ᵥ Z *ᵥ w = 0 := by
    unfold w r
    rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      div_mul_cancel₀ _ hx.ne',sub_self]
  have hw : w ⬝ᵥ Z *ᵥ w < 0 := by
    have e : y = w + r • x := (sub_add_cancel y _).symm
    have e' : w ⬝ᵥ Z *ᵥ x = 0 := (hs.dotProduct_mulVec_comm ..).trans he
    rw [e,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
      dotProduct_add,dotProduct_smul,dotProduct_smul,e',he] at hy
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add] at hy
    nlinarith [mul_nonneg (sq_nonneg r) hx.le]
  let t := Real.sqrt (-(w ⬝ᵥ Z *ᵥ w) / (x ⬝ᵥ Z *ᵥ x))
  have et : t^2 = -(w ⬝ᵥ Z *ᵥ w) / (x ⬝ᵥ Z *ᵥ x) :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hw.le) hx.le)
  have ew : w ⬝ᵥ Z *ᵥ x = 0 := (hs.dotProduct_mulVec_comm ..).trans he
  refine ⟨w + t • x,?_,?_⟩
  · simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_smul,ew,he,smul_eq_mul]
    linear_combination (eq_div_iff hx.ne').mp et
  intro e
  have h0 : w ⬝ᵥ Z *ᵥ (w + t • x) = 0 := by rw [e,dotProduct_zero]
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,ew,smul_zero,add_zero] at h0
  exact hw.ne h0

/-- A rank-two symmetric form with a regular isotropic vector factors as a symmetric product using its
image. -/
lemma dyad_extract (hs : Z.IsSymm) (zNullity : finrank ℝ (nulls Z) = 2)
    {x : Vec} (hx : x ⬝ᵥ Z *ᵥ x = 0) (hn : Z *ᵥ x ≠ 0) :
    ∃ a : Vec, x ⬝ᵥ a = 1 ∧ Z = dyad a (Z *ᵥ x) := by
  let b := Z *ᵥ x
  let y := (b ⬝ᵥ b)⁻¹ • b
  have bb : b ⬝ᵥ b ≠ 0 := fun e => hn (dotProduct_self_eq_zero.mp e)
  have yb : y ⬝ᵥ b = 1 := by unfold y; rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ bb]
  have xy : x ⬝ᵥ Z *ᵥ y = 1 := by rw [hs.dotProduct_mulVec_comm]; exact yb
  let a := Z *ᵥ y - ((y ⬝ᵥ Z *ᵥ y)/2) • b
  have xb : x ⬝ᵥ b = 0 := hx
  have xa : x ⬝ᵥ a = 1 := by
    unfold a
    rw [dotProduct_sub,dotProduct_smul,xb,smul_zero,sub_zero,xy]
  have ya : y ⬝ᵥ a = (y ⬝ᵥ Z *ᵥ y)/2 := by
    unfold a
    rw [dotProduct_sub,dotProduct_smul,yb,smul_eq_mul,mul_one]
    ring
  have hl : LinearIndependent ℝ ![a,b] := by
    apply linearIndependent_fin2.mpr
    refine ⟨hn,fun c e => ?_⟩
    change c • b = a at e
    have h := congrArg (fun v => x ⬝ᵥ v) e
    simp only [dotProduct_smul,xb,smul_zero,xa] at h
    exact zero_ne_one h
  let L := LinearMap.range Z.mulVecLin
  have eq : Submodule.span ℝ (Set.range ![a,b]) = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact L.sub_mem (show Z *ᵥ y ∈ L from ⟨y,rfl⟩) (L.smul_mem _ (show b ∈ L from ⟨x,rfl⟩))
      exact ⟨x,rfl⟩
    rw [finrank_span_eq_card hl,Fintype.card_fin]
    have aux := null_rank Z
    rw [zNullity] at aux
    exact Nat.le_of_add_le_add_right (show _ + 2 ≤ 2 + 2 from aux.le)
  refine ⟨a,xa,?_⟩
  apply Matrix.mulVec_injective
  funext v
  have hm : Z *ᵥ v ∈ Submodule.span ℝ (Set.range ![a,b]) := by rw [eq]; exact ⟨v,rfl⟩
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hr
  have e1 : b ⬝ᵥ v = r 0 := by
    change (Z *ᵥ x) ⬝ᵥ v = _
    rw [dotProduct_comm,hs.dotProduct_mulVec_comm,← hr,dotProduct_add,dotProduct_smul,
      dotProduct_smul,xa,xb,smul_eq_mul,smul_zero,mul_one,add_zero]
  have e2 : a ⬝ᵥ v = r 1 := by
    unfold a
    rw [sub_dotProduct,smul_dotProduct,e1,dotProduct_comm _ v,hs.dotProduct_mulVec_comm,
      ← hr,dotProduct_add,dotProduct_smul,dotProduct_smul,ya,yb]
    simp only [smul_eq_mul]
    ring
  change Z *ᵥ v = dyad a b *ᵥ v
  rw [dyad_action,e1,e2,hr]

end
end NLA.Statements.PF01.Eight
