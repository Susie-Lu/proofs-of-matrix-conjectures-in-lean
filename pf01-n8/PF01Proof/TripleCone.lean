import PF01Proof.TripleLine
import PF01Proof.FactorDyad
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {Z W S T : Mat} {c : ℝ}

/-- The W form takes a negative value on the triple eigenspace under the two positive definite trace
tests. -/
lemma triple_neg (hz : Z.IsSymm) (hw : W.IsSymm) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    (sPos : S.PosDef) (tPos : T.PosDef) (ts : (W*S).trace = 0) (tt : (Z*T).trace = 0)
    (ht : (Z*W).trace = 0) (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3) :
    ∃ y ∈ Intertwine.eig (Z*W) c, y ⬝ᵥ W *ᵥ y < 0 := by
  by_contra! hp
  have cn := triple_nonzero (zUnit.mul wUnit) hc
  obtain ⟨l,n,he,hn⟩ := triple_line ht hc
  obtain ⟨hl,split⟩ := triple_split cn he hn
  have orth (x : Vec) (hx : x ∈ Intertwine.eig (Z*W) c) : l ⬝ᵥ W *ᵥ x = 0 :=
    (hw.dotProduct_mulVec_comm ..).trans (triple_perp hz hw cn hl hx)
  have aux (A B : Mat) (sy : A.IsSymm) (ne : A ≠ 0) (pb : B.PosDef)
      (tr : (A*B).trace = 0) : ∃ y : Vec, y ⬝ᵥ A *ᵥ y < 0 := by
    by_contra! h
    have pa : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr sy) (fun x => by simpa using h x)
    exact ne (pb.isUnit.mul_right_cancel
      ((product_zero pa pb.posSemidef tr).trans (Matrix.zero_mul B).symm))
  obtain ⟨x,hx⟩ := aux W S hw wUnit.ne_zero sPos ts
  have neg : l ⬝ᵥ W *ᵥ l < 0 := by
    obtain ⟨y,hy,t,rfl⟩ := split x
    simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
      dotProduct_smul,orth y hy,triple_perp hz hw cn hl hy,smul_eq_mul,mul_zero,
      zero_add,add_zero] at hx
    by_contra! h
    nlinarith [hp y hy, mul_nonneg (sq_nonneg t) h]
  obtain ⟨z,hz'⟩ := aux (c • Z) T (hz.smul _) (smul_ne_zero cn zUnit.ne_zero) tPos
    (by rw [Matrix.smul_mul,trace_smul,tt,smul_zero])
  obtain ⟨x,rfl⟩ : ∃ x : Vec, W *ᵥ x = z :=
    ⟨W⁻¹ *ᵥ z,by rw [mulVec_mulVec,mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp wUnit),one_mulVec]⟩
  obtain ⟨y,hy,t,rfl⟩ := split x
  rw [smul_mulVec,mulVec_mulVec,dotProduct_smul,dotProduct_comm,
    hw.dotProduct_mulVec_comm] at hz'
  simp only [mulVec_add,mulVec_smul,Intertwine.mem_eig.mp hy,hl,add_dotProduct,
    smul_dotProduct,dotProduct_add,dotProduct_smul,orth y hy,triple_perp hz hw cn hl hy,
    smul_eq_mul,mul_zero,zero_add,add_zero] at hz'
  nlinarith only [hz', mul_nonneg (sq_nonneg c) (hp y hy),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t*c)) neg.le]

/-- Opposite signs of the quadratic form on a subspace yield an isotropic vector there outside its
kernel. -/
lemma cone_subspace (hs : Z.IsSymm) (E : Submodule ℝ Vec)
    {x y : Vec} (mx : x ∈ E) (my : y ∈ E)
    (hx : 0 < x ⬝ᵥ Z *ᵥ x) (hy : y ⬝ᵥ Z *ᵥ y < 0) :
    ∃ z ∈ E, z ⬝ᵥ Z *ᵥ z = 0 ∧ Z *ᵥ z ≠ 0 := by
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
  refine ⟨w + t • x,E.add_mem (E.sub_mem my (E.smul_mem r mx)) (E.smul_mem t mx),?_,?_⟩
  · simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_smul,ew,he,smul_eq_mul]
    linear_combination (eq_div_iff hx.ne').mp et
  intro e
  have h0 : w ⬝ᵥ Z *ᵥ (w + t • x) = 0 := by rw [e,dotProduct_zero]
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,ew,smul_zero,add_zero] at h0
  exact hw.ne h0

/-- The triple eigenspace contains a nonzero W-isotropic vector. -/
theorem triple_cone (hz : Z.IsSymm) (hw : W.IsSymm) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    (sPos : S.PosDef) (tPos : T.PosDef) (ts : (W*S).trace = 0) (tt : (Z*T).trace = 0)
    (ht : (Z*W).trace = 0) (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3) :
    ∃ x ∈ Intertwine.eig (Z*W) c, x ⬝ᵥ W *ᵥ x = 0 ∧ W *ᵥ x ≠ 0 := by
  obtain ⟨y,my,hy⟩ := triple_neg hz hw zUnit wUnit sPos tPos ts tt ht hc
  obtain ⟨x,mx,hx⟩ := triple_neg (c := c) hz.neg hw.neg zUnit.neg wUnit.neg sPos tPos
    (by rw [Matrix.neg_mul,trace_neg,ts,neg_zero])
    (by rw [Matrix.neg_mul,trace_neg,tt,neg_zero])
    (by rw [neg_mul_neg,ht]) (by rw [neg_mul_neg,hc])
  rw [neg_mul_neg] at mx
  rw [neg_mulVec,dotProduct_neg,neg_lt_zero] at hx
  exact cone_subspace hw _ mx my hx hy

end
end NLA.Statements.PF01.Eight
