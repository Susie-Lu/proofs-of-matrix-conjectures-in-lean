import SP08Tail.FiveBlocks

/-!
Words: the combinatorics of an ordered sign pattern. Inertia, determinants and resolvents of a word
matrix, pole counting, canonical runs and sheets, crossings, and the resulting mass bound.
-/

-- module WordInertia
section
namespace IntervalSpread.WordFlow
open Matrix QuadraticForm QuadraticMap
noncomputable section

def negIndex {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :=
  sigNeg A.toQuadraticForm'

theorem matForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply']

theorem negIndex_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℝ)
    (h : IsUnit P.det) : negIndex (Pᵀ*A*P)=negIndex A := by
  letI := ((Matrix.isUnit_iff_isUnit_det P).mpr h).invertible
  apply QuadraticMap.Equivalent.sigNeg_eq
  refine ⟨⟨P.toLinearEquiv' inferInstance,fun x => ?_⟩⟩
  rw [matForm_apply,matForm_apply]
  change (P *ᵥ x) ⬝ᵥ A *ᵥ (P *ᵥ x)=x ⬝ᵥ (Pᵀ*A*P) *ᵥ x
  rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec x Pᵀ,Matrix.vecMul_transpose]

theorem negIndex_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    negIndex (fromBlocks A 0 0 B)=negIndex A+negIndex B := by
  classical
  obtain ⟨w,⟨E⟩⟩ := A.toQuadraticForm'.equivalent_weightedSumSquares
  obtain ⟨z,⟨F⟩⟩ := B.toQuadraticForm'.equivalent_weightedSumSquares
  let split := LinearEquiv.sumPiEquivProdPi ℝ ι κ (fun _ => ℝ)
  let join := (LinearEquiv.sumPiEquivProdPi ℝ (Fin (Module.finrank ℝ (ι → ℝ))) (Fin (Module.finrank ℝ (κ → ℝ))) (fun _ => ℝ)).symm
  let L := (split.trans (E.toLinearEquiv.prodCongr F.toLinearEquiv)).trans join
  have iso : QuadraticMap.Equivalent (fromBlocks A 0 0 B).toQuadraticForm'
      (weightedSumSquares ℝ (Sum.elim w z)) := by
    refine ⟨⟨L,fun x => ?_⟩⟩
    have H := E.map_app (x ∘ Sum.inl)
    have K := F.map_app (x ∘ Sum.inr)
    rw [weightedSumSquares_apply,Fintype.sum_sum_type]
    change (∑ i, w i • (E (x ∘ Sum.inl) i * E (x ∘ Sum.inl) i))+
      (∑ j, z j • (F (x ∘ Sum.inr) j * F (x ∘ Sum.inr) j)) = _
    rw [←weightedSumSquares_apply,←weightedSumSquares_apply,H,K,matForm_apply,matForm_apply,matForm_apply,
      fromBlocks_mulVec]
    simp [dotProduct,Fintype.sum_sum_type,Function.comp_def]
  unfold negIndex
  rw [sigNeg_of_equiv_weightedSumSquares iso,sigNeg_of_equiv_weightedSumSquares ⟨E⟩,
    sigNeg_of_equiv_weightedSumSquares ⟨F⟩]
  simp only [Set.ncard_eq_toFinset_card',Set.toFinset_setOf,Finset.card_filter]
  rw [Fintype.sum_sum_type]
  rfl

theorem negIndex_scalar (d : ℝ) :
    negIndex (of fun (_ _ : Unit) => d)=if d<0 then 1 else 0 := by
  have iso : QuadraticMap.Equivalent (of fun (_ _ : Unit) => d).toQuadraticForm'
    (weightedSumSquares ℝ (fun _ : Unit => d)) := by
    refine ⟨⟨LinearEquiv.refl ℝ _,fun x => ?_⟩⟩
    simp [weightedSumSquares_apply,matForm_apply,Matrix.mulVec,dotProduct]; ring
  unfold negIndex
  rw [sigNeg_of_equiv_weightedSumSquares iso]
  split_ifs with h <;> simp [h]

end
end IntervalSpread.WordFlow
end

-- module WordDeterminants
section
namespace IntervalSpread.WordFlow
open Matrix

def border {ι : Type*} (a : ℝ) (f g : ι → ℝ) (A : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (fun _ _ => a) (fun _ j => f j) (fun i _ => g i) A

private def edgeVec {ι : Type*} (a : ℝ) (f : ι → ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => a) f

private theorem border_update_row {ι : Type*} [DecidableEq ι] (a d : ℝ) (f g h : ι → ℝ) (A : Matrix ι ι ℝ) :
    (border a f g A).updateRow (.inl ()) (edgeVec d h)=border d h g A := by
  ext i j; cases i <;> cases j <;> simp [border,Matrix.fromBlocks,edgeVec,Matrix.updateRow,Function.update]

private theorem border_update_col {ι : Type*} [DecidableEq ι] (a d : ℝ) (f g h : ι → ℝ) (A : Matrix ι ι ℝ) :
    (border a f g A).updateCol (.inl ()) (edgeVec d h)=border d f h A := by
  ext i j; cases i <;> cases j <;> simp [border,Matrix.fromBlocks,edgeVec,Matrix.updateCol,Function.update]

private theorem edgeVec_add {ι : Type*} (a b : ℝ) (u v : ι → ℝ) :
    edgeVec (a+b) (u+v) = edgeVec a u+edgeVec b v := by funext i; cases i <;> rfl

private theorem edgeVec_smul {ι : Type*} (a b : ℝ) (v : ι → ℝ) :
    edgeVec (a*b) (a • v) = a • edgeVec b v := by funext i; cases i <;> rfl

/-- Weighted X border, with no invertibility condition on either pencil. -/
theorem border_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l c s : ℝ) (v : ι → ℝ) (A : Matrix ι ι ℝ) :
    (border (l+c*s^2) ((c*s) • v) ((c*s) • v) A).det =
      l*A.det+c*s^2*(A-c • vecMulVec v v).det := by
  let M := border (0:ℝ) (0:ι → ℝ) ((c*s) • v) A
  have sum := det_updateRow_add M (Sum.inl ()) (edgeVec l (0:ι → ℝ)) (edgeVec (c*s*s) ((c*s) • v))
  rw [←edgeVec_add] at sum
  simp only [M,border_update_row,zero_add] at sum
  have mult := det_updateRow_smul M (Sum.inl ()) (c*s) (edgeVec s v)
  rw [←edgeVec_smul] at mult
  simp only [M,border_update_row] at mult
  have mulc := det_updateCol_smul (border (0:ℝ) v (0:ι → ℝ) A) (Sum.inl ()) s (edgeVec 1 (c • v))
  rw [←edgeVec_smul] at mulc
  simp only [border_update_col,mul_one,smul_smul,mul_comm s c] at mulc
  have diag : (border l 0 ((c*s) • v) A).det=l*A.det := by
    unfold border
    erw [show (fun (_:Unit) (j:ι) => (0:ι → ℝ) j)=(0:Matrix Unit ι ℝ) from rfl,
      det_fromBlocks_zero₁₂,det_unique]
  have one : (border 1 v (c • v) A).det=(A-c • vecMulVec v v).det := by
    unfold border
    erw [show (fun (_ _:Unit) => (1:ℝ))=(1:Matrix Unit Unit ℝ) by ext i j; cases i; cases j; simp,
      det_fromBlocks_one₁₁]
    congr 2
    ext i j
    erw [Matrix.mul_apply]
    simp [vecMulVec_apply,mul_assoc]
  rw [show c*s^2=c*s*s by ring,sum,diag,mult,mulc,one]
  ring

/-- Adjoining a vertex of square-root mass s to (N,e). The second pencil
    is the first minus b times the outer product of the new mass vector. -/
def wordPencilStep {ι : Type*} (isX : Bool) (l b s : ℝ) (e : ι → ℝ) (A : Matrix ι ι ℝ) :=
  if isX then border (l+b*s^2) ((b*s) • e) ((b*s) • e) A else border l 0 0 A

theorem word_det_step {ι : Type*} [Fintype ι] [DecidableEq ι] (isX : Bool)
    (l b s : ℝ) (e : ι → ℝ) (A : Matrix ι ι ℝ) :
    let P := A.det
    let Q := (A-b • vecMulVec e e).det
    let A' := wordPencilStep isX l b s e A
    let e' := Sum.elim (fun _ : Unit => s) e
    A'.det = (if isX then l*P+b*s^2*Q else l*P) ∧
      (A'-b • vecMulVec e' e').det = (if isX then l*Q else l*Q-b*s^2*P) := by
  let T := A-b • vecMulVec e e
  let e' := Sum.elim (fun _ : Unit => s) e
  have diag (D : Matrix ι ι ℝ) : (border l 0 0 D).det=l*D.det := by
    unfold border
    erw [show (fun (_:Unit) (j:ι) => (0:ι → ℝ) j)=(0:Matrix Unit ι ℝ) from rfl,
      det_fromBlocks_zero₁₂,det_unique]
  cases isX
  · have comp : border l (0:ι→ℝ) 0 A-b • vecMulVec e' e' =
        border (l+(-b)*s^2) (((-b)*s) • e) (((-b)*s) • e) T := by
      ext i j; cases i <;> cases j <;> simp [border,Matrix.fromBlocks,e',T,vecMulVec_apply] <;> ring
    have cancel : T-(-b) • vecMulVec e e=A := by dsimp [T]; rw [neg_smul,sub_neg_eq_add,sub_add_cancel]
    exact ⟨diag A, by change (border l 0 0 A-b • vecMulVec e' e').det=_
                      rw [comp,border_det,cancel]; dsimp [T]; ring⟩
  · have comp : border (l+b*s^2) ((b*s) • e) ((b*s) • e) A-b • vecMulVec e' e'=border l 0 0 T := by
      ext i j; cases i <;> cases j <;> simp [border,Matrix.fromBlocks,e',T,vecMulVec_apply] <;> ring
    exact ⟨border_det l b s e A, by change (border _ _ _ A-b • vecMulVec e' e').det=_; rw [comp,diag]; rfl⟩

end IntervalSpread.WordFlow
end

-- module WordResolvent
section
namespace IntervalSpread.WordFlow
open Matrix
noncomputable section

def omega {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℝ) (A : Matrix ι ι ℝ) (e : ι → ℝ) :=
  1-b*(e ⬝ᵥ (A⁻¹ *ᵥ e))

/-- Identify the rational word state Q/P wherever the first pencil is invertible. -/
theorem det_word_update {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : IsUnit A.det) (b : ℝ) (e : ι → ℝ) :
    (A-b • vecMulVec e e).det=A.det*omega b A e := by
  have outer : -b • vecMulVec e e = replicateCol Unit e * replicateRow Unit ((-b) • e) := by
    ext i j; simp [replicateCol,replicateRow,Matrix.mul_apply,vecMulVec_apply]; ring
  rw [sub_eq_add_neg,←neg_smul,outer,det_add_replicateCol_mul_replicateRow h,
    Matrix.mul_assoc,←Matrix.replicateCol_mulVec,
    det_unique (1+replicateRow Unit ((-b) • e) * replicateCol Unit (A⁻¹ *ᵥ e))]
  simp [omega,smul_dotProduct,sub_eq_add_neg]

theorem inverse_moment_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (e : ι → ℝ) (f : κ → ℝ) :
    Sum.elim e f ⬝ᵥ ((fromBlocks A 0 0 B)⁻¹ *ᵥ Sum.elim e f)=e ⬝ᵥ (A⁻¹ *ᵥ e)+f ⬝ᵥ (B⁻¹ *ᵥ f) := by
  let D := fromBlocks A (0:Matrix ι κ ℝ) (0:Matrix κ ι ℝ) B
  have invD : D⁻¹=fromBlocks A⁻¹ 0 0 B⁻¹ := by
    have a := (isUnit_iff_isUnit_det A).mpr hA
    have c := (isUnit_iff_isUnit_det B).mpr hB
    simpa [D] using inv_fromBlocks_zero₂₁_of_isUnit_iff A (0:Matrix ι κ ℝ) B (iff_of_true a c)
  have quad : Sum.elim e f ⬝ᵥ (D⁻¹ *ᵥ Sum.elim e f)=e ⬝ᵥ (A⁻¹ *ᵥ e)+f ⬝ᵥ (B⁻¹ *ᵥ f) := by
    rw [invD,fromBlocks_mulVec]; simp [Function.comp_def,sumElim_dotProduct_sumElim]
  exact quad

/-- The real two-word criterion before considering inertia. Its scalar factor gives
    the sign of the determinant of the original rank-one perturbation at each threshold. -/
theorem two_word_determinant {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (e : ι → ℝ) (f : κ → ℝ) (b : ℝ) :
    b*(fromBlocks A 0 0 B-vecMulVec (Sum.elim e f) (Sum.elim e f)).det =
      A.det*B.det*(omega b A e+omega b B f-2+b) := by
  let D := fromBlocks A (0:Matrix ι κ ℝ) (0:Matrix κ ι ℝ) B
  have detD : D.det=A.det*B.det := det_fromBlocks_zero₂₁ _ _ _
  have quad : Sum.elim e f ⬝ᵥ (D⁻¹ *ᵥ Sum.elim e f)=e ⬝ᵥ (A⁻¹ *ᵥ e)+f ⬝ᵥ (B⁻¹ *ᵥ f) := inverse_moment_blocks hA hB e f
  have det := det_word_update (A:=D) (detD ▸ hA.mul hB) 1 (Sum.elim e f)
  simp only [one_smul,omega,one_mul,quad,detD] at det
  change b*(D-vecMulVec _ _).det=_
  rw [det]; unfold omega; ring

/-- The weighted border acts on the regular word state by the two flows. -/
theorem omega_step {ι : Type*} [Fintype ι] [DecidableEq ι] (isX : Bool)
    (l b s : ℝ) (e : ι → ℝ) (A : Matrix ι ι ℝ) (hl : l ≠ 0)
    (hA : IsUnit A.det) (hNew : IsUnit (wordPencilStep isX l b s e A).det) :
    omega b (wordPencilStep isX l b s e A) (Sum.elim (fun _ : Unit => s) e)=
        if isX then omega b A e/(1+(b*s^2/l)*omega b A e) else omega b A e-b*s^2/l := by
  obtain ⟨P,Q⟩ := word_det_step isX l b s e A
  rw [det_word_update hNew,det_word_update hA] at Q
  rw [det_word_update hA] at P
  have old := isUnit_iff_ne_zero.mp hA
  have new := isUnit_iff_ne_zero.mp hNew
  cases isX <;> simp only [Bool.false_eq_true,ite_false,ite_true] at P Q ⊢
  · rw [P] at Q
    field_simp [hl]
    apply mul_left_cancel₀ old
    linear_combination Q
  · have den : 1+b*s^2/l*omega b A e ≠ 0 := by
      intro z; apply new; rw [P]; field_simp [hl] at z
      linear_combination A.det*z
    apply (eq_div_iff den).2
    field_simp [hl]
    apply mul_left_cancel₀ old
    rw [P] at Q
    linear_combination Q

end
end IntervalSpread.WordFlow
end

-- module SchurInertia
section
namespace IntervalSpread.WordFlow
open Matrix

theorem negIndex_schur₁₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (sym : A.IsSymm) (unit : IsUnit A.det) :
    negIndex (fromBlocks A B Bᵀ D)=negIndex A+negIndex (D-Bᵀ*A⁻¹*B) := by
  letI := ((Matrix.isUnit_iff_isUnit_det A).mpr unit).invertible
  let P := fromBlocks (1:Matrix ι ι ℝ) (A⁻¹*B) (0:Matrix κ ι ℝ) 1
  have hP : IsUnit P.det := by simp [P]
  have tP : Pᵀ=fromBlocks (1:Matrix ι ι ℝ) 0 (Bᵀ*A⁻¹) 1 := by
    simp [P,fromBlocks_transpose,transpose_mul,transpose_nonsing_inv,sym.eq]
  have factor := fromBlocks_eq_of_invertible₁₁ A B Bᵀ D
  rw [invOf_eq_nonsing_inv,←tP] at factor
  rw [factor,negIndex_congr _ P hP,negIndex_blocks]

theorem negIndex_schur₂₂ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (sym : D.IsSymm) (unit : IsUnit D.det) :
    negIndex (fromBlocks A B Bᵀ D)=negIndex (A-B*D⁻¹*Bᵀ)+negIndex D := by
  letI := ((Matrix.isUnit_iff_isUnit_det D).mpr unit).invertible
  let P := fromBlocks (1:Matrix ι ι ℝ) (0:Matrix ι κ ℝ) (D⁻¹*Bᵀ) 1
  have hP : IsUnit P.det := by simp [P]
  have tP : Pᵀ=fromBlocks (1:Matrix ι ι ℝ) (B*D⁻¹) 0 1 := by
    simp [P,fromBlocks_transpose,transpose_mul,transpose_nonsing_inv,sym.eq]
  have factor := fromBlocks_eq_of_invertible₂₂ A B Bᵀ D
  rw [invOf_eq_nonsing_inv,←tP] at factor
  rw [factor,negIndex_congr _ P hP,negIndex_blocks]

theorem negIndex_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) (e : ι → ℝ) (D : Matrix ι ι ℝ) (sym : D.IsSymm) (unit : IsUnit D.det) :
    negIndex (border d e e D)=(if d-e ⬝ᵥ (D⁻¹ *ᵥ e)<0 then 1 else 0)+negIndex D := by
  let row := replicateRow Unit e
  have h := negIndex_schur₂₂ (of fun (_ _ : Unit) => d) row D sym unit
  have scalar : (of fun (_ _ : Unit) => d)-row*D⁻¹*rowᵀ=
      of (fun (_ _ : Unit) => d-e ⬝ᵥ (D⁻¹ *ᵥ e)) := by
    dsimp [row]; rw [transpose_replicateRow,Matrix.mul_assoc,←replicateCol_mulVec]; rfl
  rw [scalar,negIndex_scalar] at h
  exact h

theorem negIndex_add_outer {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (D : Matrix ι ι ℝ) (sym : D.IsSymm) (unit : IsUnit D.det) :
    1+negIndex (D+vecMulVec e e)=(if 0<1+e ⬝ᵥ (D⁻¹ *ᵥ e) then 1 else 0)+negIndex D := by
  let A := of fun (_ _ : Unit) => (-1:ℝ)
  let row := replicateRow Unit e
  have one := negIndex_schur₁₁ A row D (by rfl) (by rw [det_unique]; norm_num [A])
  have hA : A= -1 := by ext i j; cases i; cases j; simp [A]
  have out : D-rowᵀ*A⁻¹*row=D+vecMulVec e e := by
    have ai : A⁻¹=A := by
      apply Matrix.inv_eq_left_inv
      rw [hA]; simp
    rw [ai]; ext i j; simp [A,row,Matrix.mul_apply,vecMulVec_apply]
  rw [out,negIndex_scalar] at one
  have two := negIndex_border (-1) e D sym unit
  change negIndex (border (-1) e e D)=_ at one
  norm_num at one
  rw [←one,two]
  congr 1
  split_ifs <;> first | rfl | linarith

theorem negIndex_sub_outer {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (D : Matrix ι ι ℝ) (sym : D.IsSymm) (unit : IsUnit D.det) :
    negIndex (D-vecMulVec e e)=(if 1<e ⬝ᵥ (D⁻¹ *ᵥ e) then 1 else 0)+negIndex D := by
  let A := of fun (_ _ : Unit) => (1:ℝ)
  let row := replicateRow Unit e
  have one := negIndex_schur₁₁ A row D (by rfl) (by rw [det_unique]; norm_num [A])
  have hA : A=1 := by ext i j; cases i; cases j; simp [A]
  have out : D-rowᵀ*A⁻¹*row=D-vecMulVec e e := by
    rw [hA,inv_one,Matrix.mul_one]; ext i j; simp [row,Matrix.mul_apply,vecMulVec_apply]
  rw [out,negIndex_scalar] at one
  have two := negIndex_border 1 e D sym unit
  change negIndex (border 1 e e D)=_ at one
  norm_num at one
  rw [←one,two]
  congr 1
  split_ifs <;> first | rfl | linarith

end IntervalSpread.WordFlow
end

-- module PoleCount
section
namespace IntervalSpread.WordFlow
open Matrix QuadraticForm QuadraticMap

theorem omega_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (unit : IsUnit D.det) (b : ℝ) (e : ι → ℝ) :
    omega b (-D) e=1+b*(e ⬝ᵥ D⁻¹ *ᵥ e) := by
  have inv : (-D)⁻¹= -D⁻¹ := Matrix.inv_eq_left_inv (by simpa using Matrix.nonsing_inv_mul D unit)
  unfold omega; rw [inv,neg_mulVec,dotProduct_neg]; ring

/-- The index increments at exactly the pole of the X update. This is the negative
    index of the shifted *positive*-sign bottom pencil D=βI-bN. -/
theorem bottom_border_count {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (sym : D.IsSymm) (unit : IsUnit D.det) (e : ι → ℝ) (β b s : ℝ) :
    negIndex (border (β-b*s^2) ((-b*s) • e) ((-b*s) • e) D)=
      (if β<b*s^2*omega b (-D) e then 1 else 0)+negIndex D := by
  rw [negIndex_border _ _ _ sym unit,omega_neg unit,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  congr 1
  split_ifs <;> first | rfl | nlinarith

/-- Two regular word pencils pass the bottom spectral test precisely on the stated
    strata of their combined crossing count. -/
theorem two_word_bottom {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (sA : A.IsSymm) (sB : B.IsSymm) (e : ι → ℝ) (f : κ → ℝ) {b : ℝ} (hb : 0 < b) :
    0 < negIndex (fromBlocks A 0 0 B+vecMulVec (Sum.elim e f) (Sum.elim e f)) ↔
      2 ≤ negIndex A+negIndex B ∨
        (negIndex A+negIndex B=1 ∧ 2-b<omega b (-A) e+omega b (-B) f) := by
  let D := fromBlocks A (0:Matrix ι κ ℝ) (0:Matrix κ ι ℝ) B
  have sym : D.IsSymm := by unfold D Matrix.IsSymm; simp [fromBlocks_transpose,sA.eq,sB.eq]
  have det : IsUnit D.det := by unfold D; rw [det_fromBlocks_zero₂₁]; exact hA.mul hB
  have up := negIndex_add_outer (Sum.elim e f) D sym det
  dsimp only [D] at up
  rw [negIndex_blocks,inverse_moment_blocks hA hB] at up
  rw [omega_neg hA,omega_neg hB]
  have e' : 2-b < 1+b*(e ⬝ᵥ A⁻¹ *ᵥ e)+(1+b*(f ⬝ᵥ B⁻¹ *ᵥ f)) ↔
      0<1+(e ⬝ᵥ A⁻¹ *ᵥ e+f ⬝ᵥ B⁻¹ *ᵥ f) := by
    rw [←mul_pos_iff_of_pos_left hb]; constructor <;> intro H <;> nlinarith only [H]
  rw [e']
  split_ifs at up with h <;> simp only [h,and_true,and_false,or_false] <;> omega

theorem negIndex_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    0 < negIndex A ↔ ∃ x : ι → ℝ, x ⬝ᵥ A *ᵥ x < 0 := by
  classical
  obtain ⟨w,⟨E⟩⟩ := A.toQuadraticForm'.equivalent_weightedSumSquares
  unfold negIndex
  rw [sigNeg_of_equiv_weightedSumSquares ⟨E⟩,Set.ncard_pos]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨E.symm (Pi.single i 1),?_⟩
    rw [←matForm_apply,←E.map_app, E.apply_symm_apply,weightedSumSquares_apply]
    simpa [Pi.single_apply,Finset.sum_ite_eq',smul_eq_mul] using hi
  · rintro ⟨x,hx⟩
    by_contra none
    have H : ∀ i, 0 ≤ w i := by intro i; exact le_of_not_gt (fun lt => none ⟨i,lt⟩)
    have h := E.map_app x
    rw [matForm_apply,weightedSumSquares_apply] at h
    have non : 0 ≤ ∑ i, w i * (E x i * E x i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (H i) (mul_self_nonneg _)
    exact (not_lt_of_ge (non.trans_eq h)) hx

theorem two_word_top {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (sA : A.IsSymm) (sB : B.IsSymm) (nA : negIndex A=0) (nB : negIndex B=0)
    (e : ι → ℝ) (f : κ → ℝ) {b : ℝ} (hb : 0 < b) :
    0 < negIndex (fromBlocks A 0 0 B-vecMulVec (Sum.elim e f) (Sum.elim e f)) ↔
      omega b A e+omega b B f<2-b := by
  let D := fromBlocks A (0:Matrix ι κ ℝ) (0:Matrix κ ι ℝ) B
  have sym : D.IsSymm := by unfold D Matrix.IsSymm; simp [fromBlocks_transpose,sA.eq,sB.eq]
  have det : IsUnit D.det := by unfold D; rw [det_fromBlocks_zero₂₁]; exact hA.mul hB
  have up := negIndex_sub_outer (Sum.elim e f) D sym det
  dsimp only [D] at up
  rw [negIndex_blocks,inverse_moment_blocks hA hB,nA,nB] at up
  rw [up]
  unfold omega
  split_ifs with h
  · simp only [Nat.add_zero,Nat.zero_lt_succ, true_iff]
    nlinarith only [mul_pos hb (sub_pos.mpr h)]
  · simp only [Nat.zero_add,lt_self_iff_false,false_iff,not_lt]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr (le_of_not_gt h))]

end IntervalSpread.WordFlow
end

-- module WordThresholds
section
namespace IntervalSpread.WordFlow
open Matrix SP08

theorem below_bottom {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (β : ℝ) :
    0 < negIndex (algebraMap ℝ _ β+A) ↔ sInf (spectrum ℝ A) < -β := by
  have form (x : Fin n → ℝ) : x ⬝ᵥ (algebraMap ℝ _ β+A) *ᵥ x=β*normSq x+quadratic A x := by
    rw [Matrix.add_mulVec,dotProduct_add]
    exact congrArg (· + quadratic A x) (quadratic_scalar β x)
  rw [negIndex_pos_iff]
  constructor
  · rintro ⟨x,h⟩
    rw [form] at h
    by_contra! le
    have H := (rayleigh_bounds hA x).1
    have non : 0 ≤ normSq x := by rw [normSq_eq]; positivity
    nlinarith only [h,H,mul_le_mul_of_nonneg_right le non]
  · intro lt
    obtain ⟨x,hx,e⟩ := unit_eigenvector hA (spectrum_extremes hn hA).1
    refine ⟨x,?_⟩
    rw [form,quadratic_eigen e,hx]; linarith

theorem above_top {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (α : ℝ) :
    0 < negIndex (algebraMap ℝ _ α-A) ↔ α < sSup (spectrum ℝ A) := by
  have form (x : Fin n → ℝ) : x ⬝ᵥ (algebraMap ℝ _ α-A) *ᵥ x=α*normSq x-quadratic A x := by
    rw [Matrix.sub_mulVec,dotProduct_sub]
    exact congrArg (· - quadratic A x) (quadratic_scalar α x)
  rw [negIndex_pos_iff]
  constructor
  · rintro ⟨x,h⟩
    rw [form] at h
    by_contra! le
    have H := (rayleigh_bounds hA x).2
    have non : 0 ≤ normSq x := by rw [normSq_eq]; positivity
    nlinarith only [h,H,mul_le_mul_of_nonneg_right le non]
  · intro lt
    obtain ⟨x,hx,e⟩ := unit_eigenvector hA (spectrum_extremes hn hA).2
    refine ⟨x,?_⟩
    rw [form,quadratic_eigen e,hx]; linarith

end IntervalSpread.WordFlow
end

-- module WordPrefix
section
namespace IntervalSpread.WordFlow
open Matrix
noncomputable section

theorem omega_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : κ ≃ ι) (A : Matrix ι ι ℝ) (v : ι → ℝ) (b : ℝ) :
    omega b (A.submatrix E E) (v ∘ E)=omega b A v := by
  unfold omega
  rw [inv_submatrix_equiv,submatrix_mulVec_equiv]
  simp [Function.comp_assoc,comp_equiv_dotProduct_comp_equiv]

theorem negIndex_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : κ ≃ ι) (A : Matrix ι ι ℝ) : negIndex (A.submatrix E E)=negIndex A := by
  symm
  apply QuadraticMap.Equivalent.sigNeg_eq
  refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ E,fun x => ?_⟩⟩
  rw [matForm_apply,matForm_apply]
  change (x ∘ E) ⬝ᵥ (A.submatrix E E *ᵥ (x ∘ E))=_
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_assoc,comp_equiv_dotProduct_comp_equiv]

def lastEquiv (n : ℕ) : (Unit ⊕ Fin n) ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => Fin.last n) Fin.castSucc
  invFun := Fin.lastCases (Sum.inl ()) Sum.inr
  left_inv i := by cases i <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

def massMask {n : ℕ} (X : Fin n → Bool) (e : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if X (max i j) then e i*e j else 0

def massPencil {n : ℕ} (l b : ℝ) (X : Fin n → Bool) (e : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := l • 1+b • massMask X e

theorem massPencil_symm {n : ℕ} (l b : ℝ) (X : Fin n → Bool) (e : Fin n → ℝ) :
    (massPencil l b X e).IsSymm := by
  ext i j
  by_cases h : i=j
  · subst j; rfl
  · simp [massPencil,massMask,h,Ne.symm h,max_comm i j,mul_comm (e i) (e j)]

theorem massPencil_last {n : ℕ} (l b : ℝ) (X : Fin (n+1) → Bool) (e : Fin (n+1) → ℝ) :
    (massPencil l b X e).submatrix (lastEquiv n) (lastEquiv n) =
      wordPencilStep (X (Fin.last n)) l b (e (Fin.last n)) (e ∘ Fin.castSucc)
        (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)) := by
  have last (i : Fin n) : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
  have castmax (i j : Fin n) : max i.castSucc j.castSucc=(max i j).castSucc := by
    rcases le_total i j with h|h
    · simp [max_eq_right h,max_eq_right (Fin.castSucc_le_castSucc_iff.mpr h)]
    · simp [max_eq_left h,max_eq_left (Fin.castSucc_le_castSucc_iff.mpr h)]
  ext i j
  cases H : X (Fin.last n) <;> cases i <;> cases j <;>
    simp [wordPencilStep,H,massPencil,massMask,Matrix.one_apply,lastEquiv,border,Matrix.fromBlocks,
      max_eq_right (last _).le,max_eq_left (last _).le, (last _).ne,(last _).ne',
      castmax,Function.comp_apply,pow_two,mul_left_comm,mul_comm]

theorem omega_last {n : ℕ} (l b : ℝ) (X : Fin (n+1) → Bool) (e : Fin (n+1) → ℝ)
    (hl : l ≠ 0)
    (old : IsUnit (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det)
    (new : IsUnit (massPencil l b X e).det) :
    let s := e (Fin.last n)
    let o := omega b (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)) (e ∘ Fin.castSucc)
    omega b (massPencil l b X e) e = if X (Fin.last n) then o/(1+(b*s^2/l)*o) else o-b*s^2/l := by
  have re := omega_submatrix (lastEquiv n) (massPencil l b X e) e b
  have d := det_submatrix_equiv_self (lastEquiv n) (massPencil l b X e)
  rw [massPencil_last] at re d
  rw [←re]
  have ee : e ∘ lastEquiv n = Sum.elim (fun _ : Unit => e (Fin.last n)) (e ∘ Fin.castSucc) := by
    funext i; cases i <;> rfl
  rw [ee]
  exact omega_step _ _ _ _ _ _ hl old (d ▸ new)

theorem negIndex_last {n : ℕ} (β b : ℝ) (X : Fin (n+1) → Bool) (e : Fin (n+1) → ℝ)
    (hp : 0 < β) (unit : IsUnit (massPencil β (-b) (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det) :
    let D := massPencil β (-b) (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)
    let s := e (Fin.last n)
    let o := omega b (-D) (e ∘ Fin.castSucc)
    negIndex (massPencil β (-b) X e) =
      (if X (Fin.last n)=true ∧ β<b*s^2*o then 1 else 0)+negIndex D := by
  let D := massPencil β (-b) (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)
  have sym : D.IsSymm := massPencil_symm _ _ _ _
  rw [←negIndex_submatrix (lastEquiv n) (massPencil β (-b) X e),massPencil_last]
  dsimp only
  cases H : X (Fin.last n)
  · simp only [wordPencilStep,Bool.false_eq_true,ite_false,false_and,zero_add]
    change negIndex (fromBlocks (of fun (_ _ : Unit) => β) 0 0 D)=negIndex D
    rw [negIndex_blocks,negIndex_scalar,ite_eq_right hp.not_gt,zero_add]
  · simp only [wordPencilStep,ite_true,true_and]
    rw [show β+ -b*e (Fin.last n)^2=β-b*e (Fin.last n)^2 by ring]
    exact bottom_border_count sym unit _ _ _ _

end
end IntervalSpread.WordFlow
end

-- module CanonicalRuns
section
namespace IntervalSpread.WordFlow
open Set

noncomputable def switchM (r t : ℝ) := 1/(1+r*t)+r/(1-t)

/-- The pure-X switch realizes every sufficiently large value of u+r v before its pole. -/
theorem switch_exists {r m : ℝ} (hr : 0<r) (hm : 1+r ≤ m) :
    ∃ t : ℝ, 0 ≤ t ∧ t<1 ∧ switchM r t=m := by
  let b := 1-r/(m+r+1)
  have hp : 0 < m+r+1 := by linarith
  have h1 : r/(m+r+1) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hb : 0 ≤ b := sub_nonneg.mpr h1
  have hb1 : b<1 := by dsimp [b]; linarith only [div_pos hr hp]
  have cont : ContinuousOn (switchM r) (Icc 0 b) := by
    apply ContinuousOn.add
    · apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      intro t ht
      exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.le ht.1)).ne'
    · apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      intro t ht
      exact (sub_pos.mpr (ht.2.trans_lt hb1)).ne'
  have hupp : m ≤ switchM r b := by
    have eq : r/(1-b)=m+r+1 := by dsimp [b]; rw [sub_sub_cancel, div_div_eq_mul_div]; field_simp [hr.ne', hp.ne']
    unfold switchM
    rw [eq]
    have v : 0<1+r*b := by positivity
    linarith only [one_div_pos.mpr v,hr]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hb cont
    (show m ∈ Icc (switchM r 0) (switchM r b) from ⟨by simpa [switchM] using hm,hupp⟩)
  exact ⟨t,ht.1,ht.2.trans_lt hb1,eq⟩

theorem switch_strict {r x y : ℝ} (hr : 0<r) (hx : 0 ≤ x) (hxy : x<y) (hy : y<1) :
    switchM r x<switchM r y := by
  have hx1 : x<1 := hxy.trans hy
  have hy0 := hx.trans_lt hxy
  have a : 0<1+r*x := by positivity
  have b : 0<1+r*y := by positivity
  have c := sub_pos.mpr hx1
  have d := sub_pos.mpr hy
  have p : (1-x)*(1-y)<(1+r*x)*(1+r*y) := by
    calc _  ≤  1*(1-y) := mul_le_mul_of_nonneg_right (by linarith) d.le
         _ < 1 := by linarith
         _  ≤  _ := one_le_mul_of_one_le_of_one_le
           (by linarith only [mul_nonneg hr.le hx]) (by linarith only [mul_nonneg hr.le hy0.le])
  have diff : switchM r y-switchM r x =
      r*(y-x)*((1+r*x)*(1+r*y)-(1-x)*(1-y))/((1+r*x)*(1+r*y)*(1-x)*(1-y)) := by
    unfold switchM
    field_simp
    ring
  exact sub_pos.mp (diff ▸ div_pos (mul_pos (mul_pos hr (sub_pos.mpr hxy)) (sub_pos.mpr p))
    (mul_pos (mul_pos (mul_pos a b) c) d))

/-- From the two sheet-zero invariant bounds one can choose a pure X followed by a pure Y
    reaching the same state. Their scaled durations are t and h. -/
theorem canonical_representation {r u v : ℝ} (hr : 0<r) (hu : 0<u) (hu1 : u ≤ 1) (hv : 1 ≤ v)
    (hm : 1+r ≤ u+r*v) (hL : 1+r ≤ 1/u+r/v) :
    ∃ t h : ℝ, 0 ≤ t ∧ t<1 ∧ 0 ≤ h ∧ u=1/(1+r*t)-r*h ∧ v=1/(1-t)+h := by
  obtain ⟨t,ht,ht1,eq⟩ := switch_exists hr hm
  let U := 1/(1+r*t)
  let V := 1/(1-t)
  have a : 0<1+r*t := by positivity
  have b := sub_pos.mpr ht1
  have hU : 0<U := one_div_pos.mpr a
  have hV : 0<V := one_div_pos.mpr b
  have hV1 : 1 ≤ V := (one_le_div b).2 (by linarith)
  have hv0 : 0<v := by linarith
  have line : U+r*V=u+r*v := by simpa [switchM,U,V,div_eq_mul_inv] using eq
  have inv : 1/U+r/V=1+r := by dsimp [U,V]; field_simp; ring
  have ok : V ≤ v := by
    by_contra! hv'
    have lt : U<u := by nlinarith only [line,mul_pos hr (sub_pos.mpr hv')]
    have strict : u*U<v*V := calc
      u*U  ≤  1*U := mul_le_mul_of_nonneg_right hu1 hU.le
      _ < 1 := by linarith
      _  ≤  v*V := one_le_mul_of_one_le_of_one_le hv hV1
    have eqn : ((1/u+r/v)-(1/U+r/V))*(u*U*v*V)=(U-u)*(v*V-u*U) := by
      field_simp
      linear_combination u*U*line
    have lhs := mul_nonneg (sub_nonneg.mpr (inv ▸ hL)) (mul_nonneg (mul_nonneg (mul_nonneg hu.le hU.le) hv0.le) hV.le)
    rw [eqn] at lhs
    exact (not_lt_of_ge lhs) (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr strict))
  exact ⟨t,v-V,ht,ht1,sub_nonneg.mpr ok,by dsimp only [U,V] at line ⊢; linarith only [line,mul_sub r v V],by ring⟩

end IntervalSpread.WordFlow
end

-- module SwitchTime
section
namespace IntervalSpread.WordFlow
open Set Filter
open scoped Topology

noncomputable def switchTime (r m : ℝ) : ℝ :=
  let e := m-(1+r)
  ((r-1)*e+Real.sqrt (((r-1)*e)^2+4*m*r*e))/(2*m*r)

/-- The positive quadratic root gives the inverse also at its double root. -/
theorem switchTime_eq {r m t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht1 : t < 1)
    (hm : 1+r ≤ m) (eq : switchM r t=m) : switchTime r m=t := by
  let e := m-(1+r)
  have he : 0 ≤ e := sub_nonneg.mpr hm
  have hm0 : 0 < m := by linarith
  have ht' := sub_pos.mpr ht1
  have d : 0 < 1+r*t := by positivity
  unfold switchM at eq
  field_simp at eq
  have root : m*r*t^2=(r-1)*e*t+e := by dsimp [e]; nlinarith only [eq]
  have sign : 0 ≤ 2*m*r*t-(r-1)*e := by
    rcases ht.eq_or_lt with z|z
    · subst t; simp at root; dsimp [e] at root ⊢; nlinarith
    · have h : 0 ≤ (m*r*t-(r-1)*e)*t := by nlinarith only [root,he]
      have h' := nonneg_of_mul_nonneg_left h z
      nlinarith only [h',mul_nonneg (mul_nonneg hm0.le hr.le) ht]
  have sq : ((r-1)*e)^2+4*m*r*e=(2*m*r*t-(r-1)*e)^2 := by
    linear_combination -4*m*r*root
  change ((r-1)*e+Real.sqrt _)/_=t
  rw [sq,Real.sqrt_sq sign,div_eq_iff (by positivity : (2*m*r) ≠ 0)]
  ring

theorem switchTime_spec {r m : ℝ} (hr : 0 < r) (hm : 1+r ≤ m) :
    0 ≤ switchTime r m ∧ switchTime r m < 1 ∧ switchM r (switchTime r m)=m := by
  obtain ⟨t,ht,ht1,eq⟩ := switch_exists hr hm
  rw [switchTime_eq hr ht ht1 hm eq]
  exact ⟨ht,ht1,eq⟩

theorem switchTime_continuousAt {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    ContinuousAt (switchTime r) m := by
  unfold switchTime
  fun_prop (disch := positivity)

theorem switchTime_differentiableAt {r m : ℝ} (hr : 0 < r) (hm : 1+r < m) :
    DifferentiableAt ℝ (switchTime r) m := by
  have e : 0 < m-(1+r) := sub_pos.mpr hm
  have mpos : 0 < m := by linarith
  unfold switchTime
  fun_prop (disch := positivity)

theorem switchM_derivative {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (switchM r) (r*((1/(1-t))^2-(1/(1+r*t))^2)) t := by
  have d₁ : 0 < 1+r*t := by positivity
  have d₂ := sub_pos.mpr ht1
  unfold switchM
  convert (((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_const t (1:ℝ)).add
      ((hasDerivAt_id t).const_mul r)) d₁.ne').add
    ((hasDerivAt_const t r).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) d₂.ne')) using 1 <;>
    first | rfl | (simp [id_eq]; ring)

/-- An implicit derivative identity with no inverse differentiation at the initial point. -/
theorem switchTime_derivative_mul {r m : ℝ} (hr : 0 < r) (hm : 1+r < m) :
    r*((1/(1-switchTime r m))^2-(1/(1+r*switchTime r m))^2)*deriv (switchTime r) m=1 := by
  obtain ⟨ht,ht1,_⟩ := switchTime_spec hr hm.le
  have d := (switchM_derivative hr ht ht1).comp m (switchTime_differentiableAt hr hm).hasDerivAt
  have e : (switchM r ∘ switchTime r) =ᶠ[𝓝 m] id := by
    filter_upwards [lt_mem_nhds hm] with x hx using (switchTime_spec hr hx.le).2.2
  exact (d.congr_of_eventuallyEq e.symm).unique (hasDerivAt_id m)

end IntervalSpread.WordFlow
end

-- module ProtectedRuns
section
namespace IntervalSpread.WordFlow

/-- Monotonicity of the exact gain in a fractional step on the pole-free interval. -/
private theorem gain_mono {a x y : ℝ} (hx : 0  ≤  x) (hxy : x  ≤  y)
    (dx : 0  <  1+a*x) (dy : 0  <  1+a*y) :
    x^2/(1+a*x)  ≤  y^2/(1+a*y) := by
  apply (div_le_div_iff₀ dx dy).2
  have h := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (mul_nonneg hx dy.le) (hx.trans hxy))
  nlinarith only [h]

/-- A last X increases the invariant m at least as much as a pure initial X
    of the same duration. Both times use the bottom scale η. -/
theorem terminal_x_gain {r s u v : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 1 ≤ v) (beforePole : s*v < 1) :
    switchM r s - (1+r)  ≤  (u/(1+r*s*u)+r*(v/(1-s*v))) - (u+r*v) := by
  have hv0 : 0 ≤ v := by linarith
  have hs1 : s < 1 := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hv hs) beforePole
  have du : 0 < 1+r*s*u := by positivity
  have du1 : 0 < 1+r*s := by positivity
  have dv := sub_pos.mpr beforePole
  have dv1 := sub_pos.mpr hs1
  have g₁ := gain_mono (a:=r*s) hu.le hu1 du (by simpa using du1)
  have g₂ := gain_mono (a:=-s) (by norm_num : (0:ℝ) ≤ 1) hv
    (by simpa [sub_eq_add_neg] using dv1) (by simpa [sub_eq_add_neg] using dv)
  simp only [one_pow,mul_one,neg_mul,←sub_eq_add_neg] at g₁ g₂
  have e₁ : u/(1+r*s*u)+r*(v/(1-s*v))-(u+r*v) =
      r*s*(v^2/(1-s*v)-u^2/(1+r*s*u)) := by field_simp; ring
  have e₂ : switchM r s-(1+r)=r*s*(1/(1-s)-1/(1+r*s)) := by
    unfold switchM; field_simp; ring
  rw [e₁,e₂]
  exact mul_le_mul_of_nonneg_left (sub_le_sub g₂ g₁) (mul_nonneg hr.le hs)

/-- In every XY representation of the state after a last X, the initial X
    has at least the duration of that letter. -/
theorem protected_initial_x {r s u v t h : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 1 ≤ v) (hm : 1+r ≤ u+r*v)
    (beforePole : s*v < 1) (ht : 0 ≤ t) (_ht1 : t < 1)
    (eu : u/(1+r*s*u)=1/(1+r*t)-r*h) (ev : v/(1-s*v)=1/(1-t)+h) : s ≤ t := by
  have gain := terminal_x_gain hr hs hu hu1 hv beforePole
  rw [eu,ev] at gain
  have le : switchM r s ≤ switchM r t := by
    unfold switchM at *
    linarith only [gain,hm,mul_add r (1/(1-t)) h,div_eq_mul_one_div r (1-t)]
  by_contra! lt
  have hs1 : s < 1 := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hv hs) beforePole
  exact (not_lt_of_ge le) (switch_strict hr ht lt hs1)

/-- Appending a Y to the endpoint of an XY representation keeps the same switch and
    preserves the entire appended Y duration in the terminal run. -/
theorem protected_final_y {r s u v : ℝ} (hr : 0 < r) (_hs : 0 ≤ s)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 1 ≤ v) (hm : 1+r ≤ u+r*v) (hL : 1+r ≤ 1/u+r/v) :
    ∃ t h : ℝ, 0 ≤ t ∧ t < 1 ∧ s ≤ h ∧ u-r*s=1/(1+r*t)-r*h ∧ v+s=1/(1-t)+h := by
  obtain ⟨t,h,ht,ht1,hh,eu,ev⟩ := canonical_representation hr hu hu1 hv hm hL
  exact ⟨t,h+s,ht,ht1,by linarith,by rw [eu]; ring,by rw [ev]; ring⟩

/-- The sheet-zero inequalities satisfied before a bottom pole. -/
structure SheetZero (r u v : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  large : 1 ≤ v
  mass : 1+r ≤ u+r*v
  reciprocal : 1+r ≤ 1/u+r/v

theorem SheetZero.dual {r u v : ℝ} (S : SheetZero r u v) (hr : 0 < r) :
    SheetZero (1/r) (1/v) (1/u) := by
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one S.large
  refine ⟨one_div_pos.mpr hv, (div_le_one hv).2 S.large, (one_le_div S.pos).2 S.small, ?_, ?_⟩
  · have e : 1/r+1 ≤ (1/u+r/v)/r := by
      rw [le_div_iff₀ hr]
      convert S.reciprocal using 1; field_simp
    convert e using 1 <;> field_simp [hr.ne',hv.ne',S.pos.ne'] <;> ring
  · have e : (1+r)/r ≤ (u+r*v)/r := div_le_div_of_nonneg_right S.mass hr.le
    convert e using 1 <;> field_simp [hr.ne',hv.ne',S.pos.ne'] <;> ring

theorem SheetZero.afterY {r u v s : ℝ} (S : SheetZero r u v) (hr : 0 < r) (hs : 0 ≤ s)
    (pos : 0 < u-r*s) : SheetZero r (u-r*s) (v+s) := by
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one S.large
  have dvs : 0 < v+s := by positivity
  have hprod : (u-r*s)*u ≤ (v+s)*v :=
    mul_le_mul (by linarith only [S.small,S.large,mul_nonneg hr.le hs,hs])
      (S.small.trans S.large) S.pos.le dvs.le
  have inv := one_div_le_one_div_of_le (mul_pos pos S.pos) hprod
  have diff : 1/(u-r*s)+r/(v+s)-(1/u+r/v) =
      r*s*(1/((u-r*s)*u)-1/((v+s)*v)) := by
    field_simp [S.pos.ne',pos.ne',hv.ne',dvs.ne']; ring
  exact ⟨pos,by linarith only [S.small,mul_nonneg hr.le hs],by linarith only [S.large,hs],
    by linarith only [S.mass,mul_add r v s],
    S.reciprocal.trans (sub_nonneg.mp (diff ▸ mul_nonneg (mul_nonneg hr.le hs) (sub_nonneg.mpr inv)))⟩

/-- The two possible canonical layouts after a terminal Y both retain this letter's full
    duration. In the reciprocal layout durations use the dual scale and X denotes primal Y. -/
theorem protected_y_layouts {r u v s : ℝ} (S : SheetZero r u v) (hr : 0 < r)
    (hs : 0 ≤ s) (pos : 0 < u-r*s) :
    (∃ t h : ℝ, 0 ≤ t ∧ t < 1 ∧ s ≤ h ∧ u-r*s=1/(1+r*t)-r*h ∧ v+s=1/(1-t)+h) ∧
    (∃ t h : ℝ, r*s ≤ t ∧ t < 1 ∧ 0 ≤ h ∧
      1/(v+s)=1/(1+(1/r)*t)-(1/r)*h ∧ 1/(u-r*s)=1/(1-t)+h) := by
  refine ⟨protected_final_y hr hs S.pos S.small S.large S.mass S.reciprocal, ?_⟩
  have D := S.dual hr
  have N := (S.afterY hr hs pos).dual hr
  have ir := one_div_pos.mpr hr
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one S.large
  have vs : 0 < v+s := by positivity
  obtain ⟨t,h,ht,ht1,hh,eu,ev⟩ := canonical_representation ir N.pos N.small N.large N.mass N.reciprocal
  have pole : r*s*(1/u) < 1 := by
    rw [←div_eq_mul_one_div, div_lt_one S.pos]; linarith only [pos]
  have e₁ : (1/v)/(1+(1/r)*(r*s)*(1/v)) = 1/(v+s) := by
    field_simp [hr.ne',hv.ne',vs.ne']
  have e₂ : (1/u)/(1-r*s*(1/u)) = 1/(u-r*s) := by
    field_simp [S.pos.ne',pos.ne']
  exact ⟨t,h,protected_initial_x ir (mul_nonneg hr.le hs) D.pos D.small D.large D.mass
    pole ht ht1 (e₁.trans eu) (e₂.trans ev),ht1,hh,eu,ev⟩

/-- The corresponding statement for a terminal X. The first layout is primal XY
    and the second is XY in reciprocal coordinates. -/
theorem protected_x_layouts {r u v s : ℝ} (S : SheetZero r u v) (hr : 0 < r)
    (hs : 0 ≤ s) (pole : s*v < 1) :
    (∃ t h : ℝ, s ≤ t ∧ t < 1 ∧ 0 ≤ h ∧
       u/(1+r*s*u)=1/(1+r*t)-r*h ∧ v/(1-s*v)=1/(1-t)+h) ∧
    (∃ t h : ℝ, 0 ≤ t ∧ t < 1 ∧ r*s ≤ h ∧
       1/v-s=1/(1+(1/r)*t)-(1/r)*h ∧ 1/u+r*s=1/(1-t)+h) := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have dpos : 0 < 1/v-s := sub_pos.mpr ((lt_div_iff₀ hv).2 pole)
  have rt : (1/r)*(r*s)=s := by field_simp
  have H := protected_y_layouts (S.dual hr) (one_div_pos.mpr hr) (mul_nonneg hr.le hs)
    (show 0 < 1/v-(1/r)*(r*s) by simpa only [rt] using dpos)
  rw [rt] at H
  have e₁ : 1/(1/u+r*s)=u/(1+r*s*u) := by field_simp [S.pos.ne']
  have e₂ : 1/(1/v-s)=v/(1-s*v) := by field_simp [hv.ne']
  exact ⟨by simpa only [one_div_one_div,e₁,e₂] using H.2,H.1⟩

end IntervalSpread.WordFlow
end

-- module BoundaryTime
section
namespace IntervalSpread.WordFlow

/-- On the switching boundary m=L, the two canonical durations agree.
    x=1+r*t is the first primal switch and y=1-t' is the reciprocal switch;
    both durations in the conclusion are measured on the top scale ζ. -/
theorem boundary_cost_eq {r m u v x y : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (hx : 1 ≤ x) (hy : y ≤ 1) (hy0 : 0 < y)
    (hx1 : x < 1+r) (M : m=u+r*v) (L : m=1/u+r/v)
    (eqx : m=1/x+r^2/(1+r-x)) (eqy : m=1/y+r^2/(1+r-y)) :
    x+1/x-1-u = 1+1/u-y-1/y := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have dx := sub_pos.mpr hx1
  have dy : 0 < 1+r-y := by linarith
  let A := m*(1+r)+1-r^2
  have qx : m*x^2-A*x+(1+r)=0 := by
    field_simp at eqx
    dsimp [A]; nlinarith only [eqx]
  have qy : m*y^2-A*y+(1+r)=0 := by
    field_simp at eqy
    dsimp [A]; nlinarith only [eqy]
  have xy : m*(x*y)=1+r ∧ m*(x+y)=A := by
    by_cases eq : x=y
    · have ex : x=1 := by linarith
      have ey : y=1 := by linarith
      rw [ex] at qx
      have z : r*(m-(1+r))=0 := by dsimp [A] at qx; nlinarith only [qx]
      have em := sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hr.ne' z)
      rw [ex,ey]; dsimp [A]; rw [em]; constructor <;> ring
    · have z : (x-y)*(m*(x+y)-A)=0 := by linear_combination qx-qy
      have es := sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr eq) z)
      exact ⟨by linear_combination x*es-qx,es⟩
  have eu : (m-u)*(m-1/u)=r^2 := by
    have e₁ : m-u=r*v := by linarith only [M]
    have e₂ : m-1/u=r/v := by linarith only [L]
    rw [e₁,e₂]; field_simp
  have sumU : m*(u+1/u)=m^2+1-r^2 := by
    field_simp [hu.ne'] at eu ⊢
    nlinarith only [eu]
  have xypos := mul_pos hx0 hy0
  have ixy : 1/x+1/y=(x+y)/(x*y) := by field_simp; ring
  have sc : m*(x+y+1/x+1/y-2)=m^2+1-r^2 := by
    rw [show x+y+1/x+1/y=x+y+(1/x+1/y) by ring,ixy]
    have e : m*((x+y)/(x*y))=A/(x*y) := by rw [←mul_div_assoc,xy.2]
    have divxy : A/(x*y)=A*m/(1+r) := by
      rw [←xy.1]; field_simp
    rw [mul_sub,mul_add,xy.2,e,divxy]
    field_simp [show 1+r ≠ 0 by positivity]
    dsimp [A]; ring
  have f := (mul_left_cancel₀ hm.ne' (sc.trans sumU.symm))
  linarith only [f]

end IntervalSpread.WordFlow
end

-- module CanonicalCost
section
namespace IntervalSpread.WordFlow

noncomputable def xCost (r u v : ℝ) : ℝ :=
  let t := switchTime r (u+r*v)
  r*t+1/(1+r*t)-u

/-- The value of the XY cost in normalized geometric coordinates. -/
theorem xCost_rep {r u v : ℝ} (hr : 0 < r) (S : SheetZero r u v) :
    let t := switchTime r (u+r*v)
    ∃ h : ℝ, 0 ≤ h ∧ u=1/(1+r*t)-r*h ∧ v=1/(1-t)+h ∧ xCost r u v=r*(t+h) := by
  obtain ⟨t,h,ht,ht1,hh,eu,ev⟩ := canonical_representation hr S.pos S.small S.large S.mass S.reciprocal
  have e : switchM r t=u+r*v := by rw [eu,ev]; unfold switchM; ring
  have et := switchTime_eq hr ht ht1 S.mass e
  dsimp only
  refine ⟨h,hh,et ▸ eu,et ▸ ev,?_⟩
  unfold xCost
  dsimp only; rw [et]; linarith only [eu,mul_add r t h]

theorem xCost_afterY (r s u v : ℝ) : xCost r (u-r*s) (v+s)=xCost r u v+r*s := by
  unfold xCost; dsimp only
  rw [show u-r*s+r*(v+s)=u+r*v by ring]; ring

/-- Bound on the actual derivative of the cost on a pure X trajectory, including
    the dependence of the optimal switch on the endpoint of the trajectory. -/
theorem xCost_speed {r s : ℝ} {u v : ℝ → ℝ} (hr : 0 < r) (S : SheetZero r (u s) (v s))
    (hm : 1+r < u s+r*v s) (band : 1/u s+r/v s ≤ u s+r*v s)
    (du : HasDerivAt u (-r*(u s)^2) s) (dv : HasDerivAt v ((v s)^2) s) :
    ∃ g : ℝ, HasDerivAt (fun k => xCost r (u k) (v k)) g s ∧ g ≤ r := by
  let m := u s+r*v s
  let t := switchTime r m
  let U := 1/(1+r*t)
  let V := 1/(1-t)
  let D := deriv (switchTime r) m * (-r*(u s)^2+r*(v s)^2)
  have ht := switchTime_spec hr hm.le
  change 0 ≤ t ∧ t < 1 ∧ switchM r t=m at ht
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with z|z
    · have e := ht.2.2; rw [←z] at e; simp [switchM] at e; linarith
    · exact z
  have dU : 0 < 1+r*t := by positivity
  have dV := sub_pos.mpr ht.2.1
  have hU : 0 < U := one_div_pos.mpr dU
  have uv : U < V := by
    apply one_div_lt_one_div_of_lt dV
    linarith only [ht0,mul_nonneg hr.le ht.1]
  have dUV : 0 < V^2-U^2 := by nlinarith only [mul_pos (sub_pos.mpr uv) (by linarith : 0 < V+U)]
  obtain ⟨h,hh,eu,ev,_⟩ := xCost_rep hr S
  change u s=U-r*h at eu
  change v s=V+h at ev
  have speed := canonical_speed r t h hr ht0 ht.2.1 hh (eu ▸ S.pos)
    (by rw [←ev,←eu]; exact band)
  change ((V+h)^2-1)*(1-U^2) ≤ (1-(U-r*h)^2)*(V^2-1) at speed
  rw [←eu,←ev] at speed
  have inv := switchTime_derivative_mul hr hm
  change r*(V^2-U^2)*deriv (switchTime r) m=1 at inv
  have rel : D*(V^2-U^2)=(v s)^2-(u s)^2 := by
    dsimp only [D]
    linear_combination ((v s)^2-(u s)^2)*inv
  have limit : ((1-U^2)*D+(u s)^2) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ dUV).mp
    nlinarith only [speed,rel,congrArg (fun a : ℝ => U^2*a) rel]
  have dm := du.add (dv.const_mul r)
  have df : HasDerivAt (switchTime r) (deriv (switchTime r) m) ((u + fun k => r*v k) s) :=
    (switchTime_differentiableAt (m:=m) hr hm).hasDerivAt
  have dt : HasDerivAt (fun k => switchTime r (u k+r*v k)) D s :=
    df.comp s dm
  have dd := (dt.const_mul r).add ((hasDerivAt_const s (1:ℝ)).div
    ((hasDerivAt_const s (1:ℝ)).add (dt.const_mul r)) dU.ne')
  refine ⟨r*((1-U^2)*D+(u s)^2),?_,by simpa using mul_le_mul_of_nonneg_left limit hr.le⟩
  convert dd.sub du using 1
  · rfl
  · change _=r*D+(0*(1+r*t)-1*(0+r*D))/(1+r*t)^2-(-r*(u s)^2)
    dsimp only [U]; field_simp [dU.ne']; ring

theorem boundary_cost_agrees {r u v : ℝ} (hr : 0 < r) (S : SheetZero r u v)
    (tie : u+r*v=1/u+r/v) : xCost r u v=r*xCost (1/r) (1/v) (1/u) := by
  let m := u+r*v
  let t := switchTime r m
  let d := switchTime (1/r) (1/v+(1/r)*(1/u))
  have D := S.dual hr
  have ir := one_div_pos.mpr hr
  have A := switchTime_spec hr S.mass
  have B := switchTime_spec ir D.mass
  change 0 ≤ t ∧ t < 1 ∧ switchM r t=m at A
  change 0 ≤ d ∧ d < 1 ∧ switchM (1/r) d=1/v+(1/r)*(1/u) at B
  have mv : m=r*(1/v+(1/r)*(1/u)) := by
    dsimp [m]; rw [tie]; field_simp [hr.ne',S.pos.ne']; ring
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one S.large
  have mp : 0 < m := by dsimp [m]; have := S.pos; positivity
  have t0 := A.1
  have d0 := B.1
  have dx : 0 < 1+r*t := by positivity
  have dx' := sub_pos.mpr A.2.1
  have dy := sub_pos.mpr B.2.1
  have dr : 0 < r+d := by positivity
  have X : m=1/(1+r*t)+r^2/(1+r-(1+r*t)) := by
    rw [←A.2.2]; unfold switchM
    rw [show 1+r-(1+r*t)=r*(1-t) by ring]
    field_simp
  have Y : m=1/(1-d)+r^2/(1+r-(1-d)) := by
    rw [mv,←B.2.2]; unfold switchM
    rw [show 1+r-(1-d)=r+d by ring]
    field_simp; ring
  have e := boundary_cost_eq hr mp S.pos hv (by linarith only [mul_nonneg hr.le t0] : 1 ≤ 1+r*t)
    (by linarith only [d0] : 1-d ≤ 1) dy (by nlinarith only [mul_pos hr dx']) rfl tie X Y
  obtain ⟨h,hh,eu,ev,cost⟩ := xCost_rep ir D
  change 1/u=1/(1-d)+h at ev
  change xCost (1/r) (1/v) (1/u)=1/r*(d+h) at cost
  rw [cost,←mul_assoc,mul_one_div_cancel hr.ne',one_mul]
  change r*t+1/(1+r*t)-u=d+h
  linarith only [e,ev]

noncomputable def sheetCost (r u v : ℝ) : ℝ :=
  if 1/u+r/v ≤ u+r*v then xCost r u v else r*xCost (1/r) (1/v) (1/u)

theorem sheetCost_upper {r u v : ℝ} (h : 1/u+r/v ≤ u+r*v) :
    sheetCost r u v=xCost r u v := ite_eq_left h

theorem sheetCost_lower {r u v : ℝ} (S : SheetZero r u v) (hr : 0 < r)
    (h : u+r*v ≤ 1/u+r/v) : sheetCost r u v=r*xCost (1/r) (1/v) (1/u) := by
  rcases h.eq_or_lt with tie|lt
  · rw [sheetCost_upper tie.ge,boundary_cost_agrees hr S tie]
  · exact ite_eq_right (not_le.mpr lt)

end IntervalSpread.WordFlow
end

-- module SheetSegments
section
namespace IntervalSpread.WordFlow
open Set

noncomputable def xu (r u s : ℝ) := u/(1+r*s*u)
noncomputable def xv (v s : ℝ) := v/(1-s*v)

theorem SheetZero.afterX {r u v s : ℝ} (S : SheetZero r u v) (hr : 0 < r)
    (hs : 0 ≤ s) (pole : s*v < 1) : SheetZero r (xu r u s) (xv v s) := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have ir := one_div_pos.mpr hr
  have dp : 0 < 1/v-s := sub_pos.mpr ((lt_div_iff₀ hv).2 pole)
  have rt : (1/r)*(r*s)=s := by field_simp
  have D := (S.dual hr).afterY ir (mul_nonneg hr.le hs)
    (by rw [rt]; exact dp)
  rw [rt] at D
  have E := D.dual ir
  have e₁ : 1/(1/u+r*s)=xu r u s := by unfold xu; field_simp [S.pos.ne']
  have e₂ : 1/(1/v-s)=xv v s := by unfold xv; field_simp [hv.ne']
  simpa only [one_div_one_div,e₁,e₂] using E

theorem xu_deriv {r u s : ℝ} (d : 1+r*s*u ≠ 0) :
    HasDerivAt (xu r u) (-r*(xu r u s)^2) s := by
  have e := (hasDerivAt_const s u).div ((hasDerivAt_const s (1:ℝ)).add
    (((hasDerivAt_id s).const_mul r).mul_const u)) d
  convert e using 1
  · rfl
  · dsimp [xu]; field_simp; ring

theorem xv_deriv {v s : ℝ} (d : 1-s*v ≠ 0) :
    HasDerivAt (xv v) ((xv v s)^2) s := by
  have e := (hasDerivAt_const s v).div ((hasDerivAt_const s (1:ℝ)).sub
    ((hasDerivAt_id s).mul_const v)) d
  convert e using 1
  · rfl
  · dsimp [xv]; field_simp; ring

theorem x_reciprocal {r u v s : ℝ} (S : SheetZero r u v) :
    1/(xu r u s)+r/(xv v s)=1/u+r/v := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  unfold xu xv
  rw [one_div_div,div_div_eq_mul_div]
  field_simp [S.pos.ne',hv.ne']; ring

theorem xCost_continuousAt {r t : ℝ} {u v : ℝ → ℝ} (hr : 0 < r)
    (S : SheetZero r (u t) (v t)) (cu : ContinuousAt u t) (cv : ContinuousAt v t) :
    ContinuousAt (fun s => xCost r (u s) (v s)) t := by
  have hp : 0 < u t+r*v t := by linarith only [hr,S.mass]
  have cs : ContinuousAt (fun k => switchTime r (u k+r*v k)) t :=
    by
      have C : ContinuousAt (fun k => u k+r*v k) t := cu.add (continuousAt_const.mul cv)
      exact ContinuousAt.comp (f:=fun k => u k+r*v k) (switchTime_continuousAt hr hp) C
  have ht := (switchTime_spec hr S.mass).1
  unfold xCost
  fun_prop (disch := positivity)

/-- Cost growth over a pure-X subinterval lying entirely in the primal region.
    The initial endpoint can be the double root of the switching equation. -/
theorem xCost_on_band {r u v a b : ℝ} (hr : 0 < r) (S : SheetZero r u v)
    (ha : 0 ≤ a) (hab : a < b) (pole : b*v < 1)
    (band : ∀ k ∈ Ioo a b, 1/u+r/v ≤ xu r u k+r*xv v k) :
    xCost r (xu r u b) (xv v b)-xCost r (xu r u a) (xv v a) ≤ r*(b-a) := by
  let f := fun s => xCost r (xu r u s) (xv v s)
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have hdu (k : ℝ) (hk : 0 ≤ k) : 0 < 1+r*k*u := by have := S.pos; positivity
  have hpo (k : ℝ) (hk : k ≤ b) : k*v < 1 := (mul_le_mul_of_nonneg_right hk hv.le).trans_lt pole
  have cont : ContinuousOn f (Icc a b) := by
    intro k hk
    exact (xCost_continuousAt hr (S.afterX hr (ha.trans hk.1) (hpo k hk.2))
      (xu_deriv (hdu k (ha.trans hk.1)).ne').continuousAt
      (xv_deriv (sub_pos.mpr (hpo k hk.2)).ne').continuousAt).continuousWithinAt
  have speed (k : ℝ) (hk : k ∈ Ioo a b) : ∃ g, HasDerivAt f g k ∧ g ≤ r := by
    have kpos := ha.trans_lt hk.1
    have beforePole := hpo k hk.2.le
    have gain := terminal_x_gain hr kpos.le S.pos S.small S.large beforePole
    have ks : k < 1 := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left S.large kpos.le) beforePole
    have strict := switch_strict hr le_rfl kpos ks
    rw [show switchM r 0=1+r by simp [switchM]] at strict
    have hm : 1+r < xu r u k+r*xv v k := by
      unfold xu xv; linarith only [gain,S.mass,strict]
    apply xCost_speed hr (S.afterX hr kpos.le beforePole) hm
    · rw [x_reciprocal S]; exact band k hk
    · exact xu_deriv (hdu k kpos.le).ne'
    · exact xv_deriv (sub_pos.mpr beforePole).ne'
  obtain ⟨k,hk,eq⟩ := exists_deriv_eq_slope f hab cont
    (fun k hk => (speed k hk).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨g,dg,hg⟩ := speed k hk
  rw [dg.deriv] at eq
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp (eq ▸ hg)

end IntervalSpread.WordFlow
end

-- module SheetCost
section
namespace IntervalSpread.WordFlow
open Set

theorem x_mass_monotone {r u v b : ℝ} (hr : 0 < r) (S : SheetZero r u v)
    (pole : b*v < 1) : MonotoneOn (fun k => xu r u k+r*xv v k) (Icc 0 b) := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have du (k : ℝ) (hk : k ∈ Icc 0 b) : 0 < 1+r*k*u := by
    have := hk.1; have := S.pos; positivity
  have dv (k : ℝ) (hk : k ∈ Icc 0 b) : 0 < 1-k*v :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right hk.2 hv.le).trans_lt pole)
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|lt
  · simp [e]
  let f := fun k => xu r u k+r*xv v k
  have der (k) (hk : k ∈ Icc x y) :
      HasDerivAt f (-r*(xu r u k)^2+r*(xv v k)^2) k := by
    have H : k ∈ Icc 0 b := ⟨hx.1.trans hk.1,hk.2.trans hy.2⟩
    exact (xu_deriv (du k H).ne').add ((xv_deriv (dv k H).ne').const_mul r)
  obtain ⟨k,hk,e⟩ := exists_deriv_eq_slope f lt
    (fun k hk => (der k hk).continuousAt.continuousWithinAt)
    (fun k hk => (der k ⟨hk.1.le,hk.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(der k ⟨hk.1.le,hk.2.le⟩).deriv] at e
  have H : k ∈ Icc 0 b := ⟨hx.1.trans hk.1.le,hk.2.le.trans hy.2⟩
  have T := S.afterX hr H.1 (sub_pos.mp (dv k H))
  have ord := T.small.trans T.large
  have gain := mul_nonneg hr.le (sub_nonneg.mpr (pow_le_pow_left₀ T.pos.le ord 2))
  have slope : 0 ≤ (f y-f x)/(y-x) := by rw [←e]; linarith only [gain]
  apply sub_nonneg.mp
  simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr lt)).mp slope

theorem reciprocal_cost_afterX {r u v : ℝ} (hr : 0 < r) (S : SheetZero r u v) (k : ℝ) :
    r*xCost (1/r) (1/(xv v k)) (1/(xu r u k))=r*xCost (1/r) (1/v) (1/u)+r*k := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have q : 1/(xv v k)=1/v-k := by unfold xv; rw [one_div_div]; field_simp [hv.ne']
  have p : 1/(xu r u k)=1/u+r*k := by unfold xu; rw [one_div_div]; field_simp [S.pos.ne']
  have eq := xCost_afterY (1/r) (r*k) (1/v) (1/u)
  rw [show (1/r)*(r*k)=k by field_simp] at eq
  rw [q,p,eq]; ring

theorem sheetCost_afterX {r u v b : ℝ} (hr : 0 < r) (S : SheetZero r u v)
    (hb : 0 ≤ b) (pole : b*v < 1) :
    sheetCost r (xu r u b) (xv v b) ≤ sheetCost r u v+r*b := by
  rcases hb.eq_or_lt with z|bpos
  · subst b; simp [xu,xv]
  let m := fun k => xu r u k+r*xv v k
  let L := 1/u+r/v
  have m0 : m 0=u+r*v := by simp [m,xu,xv]
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have po (k : ℝ) (hk : k ≤ b) := (mul_le_mul_of_nonneg_right hk hv.le).trans_lt pole
  have mono := x_mass_monotone hr S pole
  have Sb := S.afterX hr bpos.le pole
  have band_from (k : ℝ) (hk : k ∈ Icc 0 b) (h : L ≤ m k) (s : ℝ) (hs : s ∈ Ioo k b) :
      L ≤ m s := h.trans (mono hk ⟨hk.1.trans hs.1.le,hs.2.le⟩ hs.1.le)
  have hrb := x_reciprocal (s:=b) S
  by_cases start : L ≤ u+r*v
  · have hk : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb⟩
    have ms : L ≤ m 0 := m0 ▸ start
    have last := ms.trans (mono hk ⟨hb,le_rfl⟩ hb)
    rw [sheetCost_upper (hrb ▸ last),sheetCost_upper start]
    have e := xCost_on_band hr S le_rfl bpos pole (band_from 0 hk ms)
    simp only [xu,xv,mul_zero,zero_mul,add_zero,sub_zero,div_one] at e ⊢
    linarith
  have start' := (lt_of_not_ge start).le
  rw [sheetCost_lower S hr start']
  by_cases last : m b ≤ L
  · rw [sheetCost_lower Sb hr (hrb ▸ last),reciprocal_cost_afterX hr S]
  have cont : ContinuousOn m (Icc 0 b) := by
    intro s hs
    have den : 0 < 1+r*s*u := by have := S.pos; have := hs.1; positivity
    exact ((xu_deriv den.ne').continuousAt.add
      (continuousAt_const.mul (xv_deriv (sub_pos.mpr (po s hs.2)).ne').continuousAt)).continuousWithinAt
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc hb cont (show L ∈ Icc (m 0) (m b) from
    ⟨m0 ▸ start', (lt_of_not_ge last).le⟩)
  have cb : c < b := lt_of_le_of_ne hc.2 (by intro e; subst c; exact last eq.le)
  have Sc := S.afterX hr hc.1 (po c hc.2)
  have sEq : xu r u c+r*xv v c=1/(xu r u c)+r/(xv v c) := eq.trans (x_reciprocal S).symm
  have bc := boundary_cost_agrees hr Sc sEq
  rw [reciprocal_cost_afterX hr S] at bc
  have e := xCost_on_band hr S hc.1 cb pole (band_from c hc eq.ge)
  rw [sheetCost_upper (hrb ▸ (lt_of_not_ge last).le)]
  linarith only [e,bc,mul_sub r b c]

end IntervalSpread.WordFlow
end

-- module SheetTrace
section
namespace IntervalSpread.WordFlow

theorem sheetCost_dual {r u v : ℝ} (hr : 0 < r) (S : SheetZero r u v) :
    sheetCost r u v=r*sheetCost (1/r) (1/v) (1/u) := by
  have ir := one_div_pos.mpr hr
  have D := S.dual hr
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have m : r*(1/v+(1/r)*(1/u))=1/u+r/v := by field_simp [hr.ne',S.pos.ne',hv.ne']; ring
  have l : r*(1/(1/v)+(1/r)/(1/u))=u+r*v := by field_simp [hr.ne',S.pos.ne',hv.ne']; ring
  by_cases band : 1/u+r/v ≤ u+r*v
  · have b := band
    rw [←m,←l] at b
    rw [sheetCost_upper band,sheetCost_lower D ir ((mul_le_mul_iff_right₀ hr).mp b)]
    simp only [one_div_one_div,←mul_assoc,mul_one_div_cancel hr.ne',one_mul]
  · have b := (lt_of_not_ge band).le
    rw [sheetCost_lower S hr b]
    rw [←m,←l] at b
    rw [sheetCost_upper ((mul_le_mul_iff_right₀ hr).mp b)]

theorem sheetCost_afterY {r u v s : ℝ} (hr : 0 < r) (S : SheetZero r u v)
    (hs : 0 ≤ s) (pos : 0 < u-r*s) :
    sheetCost r (u-r*s) (v+s) ≤ sheetCost r u v+r*s := by
  have hv := lt_of_lt_of_le zero_lt_one S.large
  have rt : (1/r)*(r*s)=s := by field_simp
  have pole : r*s*(1/u) < 1 := by rw [←div_eq_mul_one_div,div_lt_one S.pos]; linarith only [pos]
  have cmp := sheetCost_afterX (one_div_pos.mpr hr) (S.dual hr) (mul_nonneg hr.le hs) pole
  have e₁ : xu (1/r) (1/v) (r*s)=1/(v+s) := by
    unfold xu; rw [rt]; field_simp [hv.ne']
  have e₂ : xv (1/u) (r*s)=1/(u-r*s) := by unfold xv; field_simp [S.pos.ne']
  rw [e₁,e₂,rt] at cmp
  rw [sheetCost_dual hr (S.afterY hr hs pos),sheetCost_dual hr S,←mul_add]
  exact mul_le_mul_of_nonneg_left cmp hr.le

/-- A finite real-duration path remaining in the positive sheet. Durations use the
    bottom scale η, so the top scale is r times the time index. -/
inductive ZeroTrace (r : ℝ) : ℝ → ℝ → ℝ → Prop where
  | start : ZeroTrace r 0 1 1
  | x {time u v} (old : ZeroTrace r time u v) (s : ℝ) (hs : 0 ≤ s) (pole : s*v < 1) :
      ZeroTrace r (time+s) (xu r u s) (xv v s)
  | y {time u v} (old : ZeroTrace r time u v) (s : ℝ) (hs : 0 ≤ s) (pos : 0 < u-r*s) :
      ZeroTrace r (time+s) (u-r*s) (v+s)

theorem zeroTrace_cost {r time u v : ℝ} (hr : 0 < r) (path : ZeroTrace r time u v) :
    SheetZero r u v ∧ sheetCost r u v ≤ r*time := by
  induction path with
  | start =>
    have S : SheetZero r 1 1 := ⟨zero_lt_one,le_rfl,le_rfl,by simp,by simp⟩
    refine ⟨S,?_⟩
    rw [sheetCost_upper (by simp : 1/(1:ℝ)+r/1 ≤ 1+r*1)]
    have t := switchTime_eq hr (t:=0) le_rfl zero_lt_one (m:=1+r) le_rfl (by simp [switchM])
    simp [xCost,t]
  | @x time u v _ s hs pole ih =>
    exact ⟨ih.1.afterX hr hs pole,(sheetCost_afterX hr ih.1 hs pole).trans
      (by rw [mul_add]; exact add_le_add_left ih.2 _)⟩
  | @y time u v _ s hs pos ih =>
    exact ⟨ih.1.afterY hr hs pos,(sheetCost_afterY hr ih.1 hs pos).trans
      (by rw [mul_add]; exact add_le_add_left ih.2 _)⟩

/-- Either the primal XY layout or its reciprocal XY layout reaches the same state
    at no greater cost. Reciprocal time is measured on the original top scale. -/
theorem zeroTrace_compress {r time u v : ℝ} (hr : 0 < r) (path : ZeroTrace r time u v) :
    (∃ t h : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ h ∧ t+h ≤ time ∧
      u=1/(1+r*t)-r*h ∧ v=1/(1-t)+h) ∨
    (∃ t h : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ h ∧ t+h ≤ r*time ∧
      1/v=1/(1+(1/r)*t)-(1/r)*h ∧ 1/u=1/(1-t)+h) := by
  obtain ⟨S,cost⟩ := zeroTrace_cost hr path
  by_cases band : 1/u+r/v ≤ u+r*v
  · obtain ⟨h,hh,eu,ev,eq⟩ := xCost_rep hr S
    rw [sheetCost_upper band,eq] at cost
    have spec := switchTime_spec hr S.mass
    exact Or.inl ⟨_,h,spec.1,spec.2.1,hh,(mul_le_mul_iff_right₀ hr).mp cost,eu,ev⟩
  · have D := S.dual hr
    have ir := one_div_pos.mpr hr
    obtain ⟨h,hh,eu,ev,eq⟩ := xCost_rep ir D
    rw [sheetCost_lower S hr (lt_of_not_ge band).le,eq,←mul_assoc,mul_one_div_cancel hr.ne',one_mul] at cost
    have spec := switchTime_spec ir D.mass
    exact Or.inr ⟨_,h,spec.1,spec.2.1,hh,cost,eu,ev⟩

end IntervalSpread.WordFlow
end

-- module FirstPole
section
namespace IntervalSpread.WordFlow
open Filter Set
open scoped Topology

/-- The cost through the first pole. The prefix ends at positive (u,v);
    a further X of duration 1/v reaches that pole with top coordinate 1/L. -/
theorem first_pole_cost {r time u v : ℝ} (hr : 0 < r) (tr : ZeroTrace r time u v) :
    r+1/(1+r)-1/(1/u+r/v) ≤ r*(time+1/v) := by
  obtain ⟨S,_⟩ := zeroTrace_cost hr tr
  have hv := lt_of_lt_of_le zero_lt_one S.large
  let L := 1/u+r/v
  have lp : 0 < L := by dsimp [L]; have := S.pos; positivity
  let bound := min (1/v) (min (r/(L+1)) (r/2))
  have bp : 0 < bound := lt_min (one_div_pos.mpr hv) (lt_min (div_pos hr (by positivity)) (by positivity))
  have near (q : ℝ) (hq : 0 < q) (hq' : q < bound) :
      r*(1-2*q)+1/(1+r)-xu r u (1/v-q) ≤ r*(time+1/v) := by
    let s := 1/v-q
    have sq : 0 ≤ s := sub_nonneg.mpr ((lt_min_iff.mp hq').1.le)
    have small := lt_min_iff.mp (lt_min_iff.mp hq').2
    have pole : s*v < 1 := by
      dsimp [s]; rw [sub_mul,one_div_mul_cancel hv.ne']; linarith only [mul_pos hq hv]
    have endv : xv v s=1/q := by unfold xv; dsimp [s]; field_simp [hv.ne',hq.ne']; ring
    have E := S.afterX hr sq pole
    have top := E.pos
    have mlarge : L ≤ xu r u s + r*xv v s := by
      rw [endv,←div_eq_mul_one_div]
      have H := (lt_div_iff₀ (by positivity : 0 < L+1)).mp small.1
      have h : L+1 < r/q := (lt_div_iff₀ hq).2 (by linarith only [H,mul_comm q (L+1)])
      linarith only [h,top]
    have cost := (zeroTrace_cost hr (tr.x s sq pole)).2
    rw [sheetCost_upper ((x_reciprocal S) ▸ mlarge)] at cost
    let t := switchTime r (xu r u s+r*xv v s)
    obtain ⟨h,hh,eu,ev,_⟩ := xCost_rep hr E
    change xu r u s=1/(1+r*t)-r*h at eu
    change xv v s=1/(1-t)+h at ev
    change r*t+1/(1+r*t)-xu r u s ≤ r*(time+s) at cost
    have spec := switchTime_spec hr E.mass
    change 0 ≤ t ∧ t < 1 ∧ _ at spec
    have d : 0 < 1+r*t := by have := spec.1; positivity
    have Ut : 1/(1+r*t) ≤ 1 := (div_le_one d).2 (by linarith only [mul_nonneg hr.le spec.1])
    have hh1 : h ≤ 1/r := (le_div_iff₀ hr).2 (by nlinarith only [eu,top,Ut])
    have dq : 0 < 2*q := by positivity
    have hq1 := one_div_le_one_div_of_le dq (by linarith only [small.2] : 2*q ≤ r)
    have hV : 1/(2*q) ≤ 1/(1-t) := by
      rw [endv] at ev
      have two : 1/q=2*(1/(2*q)) := by ring
      linarith only [hh1,hq1,ev,two]
    have qt : 1-t ≤ 2*q := (one_div_le_one_div dq (sub_pos.mpr spec.2.1)).mp hV
    have Ubound := one_div_le_one_div_of_le d
      (by nlinarith only [mul_le_mul_of_nonneg_left spec.2.1.le hr.le] : 1+r*t ≤ 1+r)
    have cs : time+s ≤ time+1/v := by dsimp [s]; linarith
    linarith only [cost,Ubound,mul_le_mul_of_nonneg_left cs hr.le,
      mul_le_mul_of_nonneg_left (by linarith only [qt] : 1-2*q ≤ t) hr.le]
  have den : 0 < 1+r*(1/v-0)*u := by have := S.pos; simp; positivity
  have cont : ContinuousAt (fun q : ℝ => r*(1-2*q)+1/(1+r)-xu r u (1/v-q)) 0 := by
    unfold xu; fun_prop (disch := exact den.ne')
  have ev : ∀ᶠ q in 𝓝[>] (0:ℝ), r*(1-2*q)+1/(1+r)-xu r u (1/v-q) ≤ r*(time+1/v) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds bp)] with q hq hi
    exact near q hq hi
  have result := le_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) ev
  have e : xu r u (1/v)=1/L := by unfold xu L; field_simp [S.pos.ne',hv.ne']
  simpa only [mul_zero,sub_zero,mul_one,e] using result

end IntervalSpread.WordFlow
end

-- module PostPole
section
namespace IntervalSpread.WordFlow

noncomputable def xAdvance (r t x : ℝ) := x/(1+r*t*x)

theorem xAdvance_add {r t s x : ℝ} (hr : 0≤r) (ht : 0≤t) (hs : 0 ≤ s) (hx : 0≤x) :
    xAdvance r (t+s) x = xAdvance r s (xAdvance r t x) := by
  have den : 0<1+r*t*x := by positivity
  have den' : 0<1+r*(t+s)*x := by positivity
  have den'' : 0<1+r*s*(x/(1+r*t*x)) := by positivity
  unfold xAdvance
  field_simp
  ring

theorem xAdvance_difference {r t x y : ℝ} (hr : 0≤r) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) :
    xAdvance r t x-xAdvance r t y = (x-y)/((1+r*t*x)*(1+r*t*y)) := by
  have dx : 0<1+r*t*x := by positivity
  have dy : 0<1+r*t*y := by positivity
  unfold xAdvance
  field_simp
  ring

theorem xAdvance_deficit {r t x y e : ℝ} (hr : 0≤r) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y)
    (he : 0≤e) (h : x-e≤y) : xAdvance r t x-e≤xAdvance r t y := by
  have D : 1≤(1+r*t*x)*(1+r*t*y) := one_le_mul_of_one_le_of_one_le
    (by linarith only [mul_nonneg (mul_nonneg hr ht) hx])
    (by linarith only [mul_nonneg (mul_nonneg hr ht) hy])
  have diff := xAdvance_difference hr ht hx hy
  have upper : (x-y)/((1+r*t*x)*(1+r*t*y)) ≤ e := by
    apply (div_le_iff₀ (by linarith only [D])).2
    linarith only [h,mul_le_mul_of_nonneg_left D he]
  linarith only [upper,diff]

/-- A trace on a sheet where both the current and next coordinate are nonnegative.
    Use the coordinate u for the top test and −v for the negative bottom test. -/
inductive NonnegativeTrace (r u : ℝ) : ℝ → ℝ → ℝ → Prop where
  | start (hu : 0≤u) : NonnegativeTrace r u 0 0 u
  | x {h k a} (prev : NonnegativeTrace r u h k a) (t : ℝ) (ht : 0≤t) :
      NonnegativeTrace r u (h+t) k (xAdvance r t a)
  | y {h k a} (prev : NonnegativeTrace r u h k a) (t : ℝ) (ht : 0≤t) (ha : 0≤a-r*t) :
      NonnegativeTrace r u h (k+t) (a-r*t)

theorem post_pole_sort {r u h k a : ℝ} (hr : 0≤r) (path : NonnegativeTrace r u h k a) :
    0≤u ∧ 0≤h ∧ 0≤k ∧ 0≤a ∧ xAdvance r h u-r*k≤a := by
  induction path with
  | start hu => simp [xAdvance,hu]
  | @x h k a prev t ht ih =>
    obtain ⟨hu,hh,hk,ha,lower⟩ := ih
    have hx : 0≤xAdvance r h u := by unfold xAdvance; positivity
    refine ⟨hu,add_nonneg hh ht,hk,by unfold xAdvance; positivity,?_⟩
    rw [xAdvance_add hr hh ht hu]
    exact xAdvance_deficit hr ht hx ha (mul_nonneg hr hk) lower
  | @y h k a prev t ht ha ih =>
    obtain ⟨hu,hh,hk,_,lower⟩ := ih
    exact ⟨hu,hh,add_nonneg hk ht,ha,by linarith only [lower,mul_add r k t]⟩

end IntervalSpread.WordFlow
end

-- module TwoCrossings
section
namespace IntervalSpread.WordFlow
open NLA.Statements.SP08

theorem double_cost_identity {α β b : ℝ} (ha : 0 < α) (hβ : 0 < β) (hb : 0 < b) :
    2*β/b+(2/(1+β/α)-(2-b))/(b/α) =
    (8-b)*(α+β)/8+2*(α-(4-b)*(α+β)/4)^2/(b*(α+β)) := by
  have hs : 0 < α+β := add_pos ha hβ
  have hd : 0 < 1+β/α := by positivity
  field_simp
  ring

end IntervalSpread.WordFlow
end

-- module CrossedTrace
section
namespace IntervalSpread.WordFlow
open NLA.Statements.SP08

/-- A prefix before its first pole, the X travel to that pole, and the remaining
    top-coordinate trace. This predicate does not impose a bottom test after the pole. -/
def CrossedTrace (r total finalU : ℝ) : Prop :=
  ∃ pre u v h k : ℝ, ZeroTrace r pre u v ∧ NonnegativeTrace r (1/(1/u+r/v)) h k finalU ∧
    total=pre+1/v+h+k

theorem crossed_cost {r total U : ℝ} (hr : 0 < r) (tr : CrossedTrace r total U) :
    r+1/(1+r)-U ≤ r*total := by
  obtain ⟨pre,u,v,h,k,Z,T,rfl⟩ := tr
  have S := (zeroTrace_cost hr Z).1
  have before := first_pole_cost hr Z
  let a := 1/(1/u+r/v)
  obtain ⟨ha,hh,hk,hU,sort⟩ := post_pole_sort hr.le T
  change xAdvance r h a-r*k ≤ U at sort
  change 0 ≤ a at ha
  have hl : 1 ≤ 1/u+r/v := by linarith only [hr,S.reciprocal]
  have a1 : a ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hl)).2 hl
  have d : 0 < 1+r*h*a := by positivity
  have move : a-r*h ≤ xAdvance r h a := by
    unfold xAdvance; rw [le_div_iff₀ d]
    have H := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr a1),a1] : a^2 ≤ 1) (mul_nonneg hr.le hh)
    nlinarith only [H,mul_nonneg (sq_nonneg (r*h)) ha]
  change r+1/(1+r)-a ≤ _ at before
  linarith only [sort,move,before,mul_add r (pre+1/v+h) k,mul_add r (pre+1/v) h]

end IntervalSpread.WordFlow
end

-- module MatrixTrace
section
namespace IntervalSpread.WordFlow

/-- Scaled upper and lower resolvent coordinates, together with the number of
    poles crossed. The regularity condition only excludes a pole at a recorded endpoint. -/
inductive TwoStateTrace (r : ℝ) : ℝ → ℕ → ℝ → ℝ → Prop where
  | start : TwoStateTrace r 0 0 1 1
  | x {T c u v} (old : TwoStateTrace r T c u v) (s : ℝ) (hs : 0 ≤ s) (regular : s*v ≠ 1) :
      TwoStateTrace r (T+s) ((if 1<s*v then 1 else 0)+c) (xu r u s) (xv v s)
  | y {T c u v} (old : TwoStateTrace r T c u v) (s : ℝ) (hs : 0 ≤ s) :
      TwoStateTrace r (T+s) c (u-r*s) (v+s)

theorem twoState_top {r T u v : ℝ} {c : ℕ} (hr : 0 < r) (tr : TwoStateTrace r T c u v)
    (budget : r*T<1) : 0 ≤ T ∧ 0 < u ∧ u ≤ 1 ∧ 1-r*T ≤ u := by
  induction tr with
  | start => simp
  | @y T c u v tr s hs ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    obtain ⟨ht,hu,h1,low⟩ := ih old
    exact ⟨add_nonneg ht hs,by nlinarith only [budget,low],by linarith only [h1,mul_nonneg hr.le hs],
      by nlinarith only [low]⟩
  | @x T c u v tr s hs reg ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    obtain ⟨ht,hu,h1,low⟩ := ih old
    have d : 0 < 1+r*s*u := by positivity
    have diff : u-r*s ≤ xu r u s := by
      unfold xu; rw [le_div_iff₀ d]
      have H := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr h1),h1] : u^2 ≤ 1) (mul_nonneg hr.le hs)
      nlinarith only [H,mul_nonneg (sq_nonneg (r*s)) hu.le]
    refine ⟨add_nonneg ht hs,div_pos hu d,(div_le_one d).2 ?_,by nlinarith only [low,diff]⟩
    linarith only [h1,mul_nonneg (mul_nonneg hr.le hs) hu.le]

/-- Recover either an uncrossed trace or a trace explicitly split at the first
    pole. The latter is precisely the hypothesis needed by crossed_pair_loses. -/
theorem twoState_split {r T u v : ℝ} {c : ℕ} (hr : 0 < r) (tr : TwoStateTrace r T c u v)
    (budget : r*T<1) : (c=0 ∧ ZeroTrace r T u v) ∨ (0<c ∧ CrossedTrace r T u) := by
  induction tr with
  | start => exact Or.inl ⟨rfl,.start⟩
  | @y T c u v tr s hs ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    have low := (twoState_top hr tr old).2.2.2
    have pos : 0 < u-r*s := by nlinarith only [low,budget]
    rcases ih old with ⟨z,pr⟩|⟨hit,pre,a,b,h,k,Z,S,e⟩
    · exact Or.inl ⟨z,pr.y s hs pos⟩
    · exact Or.inr ⟨hit,pre,a,b,h,k+s,Z,S.y s hs pos.le,by linarith only [e]⟩
  | @x T c u v tr s hs reg ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    rcases ih old with ⟨z,pr⟩|⟨hit,pre,a,b,h,k,Z,S,e⟩
    · rcases lt_or_gt_of_ne reg with before|after
      · exact Or.inl ⟨by simp [ite_eq_right before.not_gt,z],pr.x s hs before⟩
      · have S := (zeroTrace_cost hr pr).1
        have hv := lt_of_lt_of_le zero_lt_one S.large
        have q := one_div_pos.mpr hv
        have tail := sub_pos.mpr ((div_lt_iff₀ hv).2 after)
        have top : 0 ≤ 1/(1/u+r/v) := by have := S.pos; positivity
        have atpole : xAdvance r (1/v) u=1/(1/u+r/v) := by unfold xAdvance; field_simp [S.pos.ne',hv.ne']
        have split : xu r u s=xAdvance r (s-1/v) (1/(1/u+r/v)) := by
          rw [←atpole,←xAdvance_add hr.le q.le tail.le S.pos.le]
          simp [xu,xAdvance]
        refine Or.inr ⟨by simp [after],T,u,v,s-1/v,0,pr,?_,by ring⟩
        rw [split]; simpa using (NonnegativeTrace.start (r:=r) top).x (s-1/v) tail.le
    · exact Or.inr ⟨by split_ifs <;> omega,pre,a,b,h+s,k,Z,S.x s hs,by linarith only [e]⟩

end IntervalSpread.WordFlow
end

-- module MatrixWord
section
namespace IntervalSpread.WordFlow
open Matrix

/-- Regularity at the word and all its prefixes. -/
def RegularPrefix {n : ℕ} (l b : ℝ) (X : Fin n → Bool) (e : Fin n → ℝ) : Prop :=
  ∀ k (h : k ≤ n), IsUnit (massPencil l b (X ∘ Fin.castLE h) (e ∘ Fin.castLE h)).det

theorem RegularPrefix.full {n : ℕ} {l b : ℝ} {X : Fin n → Bool} {e : Fin n → ℝ}
    (reg : RegularPrefix l b X e) : IsUnit (massPencil l b X e).det := reg n le_rfl

theorem RegularPrefix.init {n : ℕ} {l b : ℝ} {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (reg : RegularPrefix l b X e) : RegularPrefix l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc) :=
  fun k h => reg k (Nat.le_succ_of_le h)

theorem neg_massPencil {n : ℕ} (l b : ℝ) (X : Fin n → Bool) (e : Fin n → ℝ) :
    -(massPencil l (-b) X e)=massPencil (-l) b X e := by simp [massPencil,neg_smul,add_comm]

theorem last_pivot_ne {n : ℕ} (l b : ℝ) (X : Fin (n+1) → Bool) (e : Fin (n+1) → ℝ)
    (reg : RegularPrefix l b X e) (last : X (Fin.last n)=true) :
    l+b*(e (Fin.last n))^2*omega b (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)) (e ∘ Fin.castSucc) ≠ 0 := by
  have d := det_submatrix_equiv_self (lastEquiv n) (massPencil l b X e)
  rw [massPencil_last] at d
  have D := (word_det_step (X (Fin.last n)) l b (e (Fin.last n)) (e ∘ Fin.castSucc)
    (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc))).1
  rw [det_word_update reg.init.full,last] at D
  rw [last,D] at d
  intro z
  apply (isUnit_iff_ne_zero.mp reg.full)
  rw [←d]; simp only [ite_true]
  linear_combination (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det*z

end IntervalSpread.WordFlow
end

-- module WordMassBound
section
namespace IntervalSpread.WordFlow
open Matrix

theorem word_quadratic_bound {n : ℕ} (X : Fin n → Bool) (e v : Fin n → ℝ) :
    |v ⬝ᵥ (massMask X e *ᵥ v)| ≤ (∑ i, (e i)^2)*(∑ i, (v i)^2) := by
  let p := fun i => |e i| *|v i|
  have row (i) : |v i*(massMask X e *ᵥ v) i| ≤ p i*(∑ j, p j) := by
    rw [abs_mul]
    change |v i| *|∑ j, massMask X e i j*v j| ≤ _
    calc _ ≤ |v i| *(∑ j, |massMask X e i j*v j|) :=
           mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
         _ ≤ p i*(∑ j, p j) := by
           rw [Finset.mul_sum,Finset.mul_sum]
           apply Finset.sum_le_sum; intro j _
           cases h : X (max i j) <;> simp [p,massMask,h,abs_mul,mul_left_comm,mul_comm] <;> positivity
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |e i|) (fun i => |v i|)
  calc _ ≤ ∑ i, |v i*(massMask X e *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i, p i*(∑ j,p j) := Finset.sum_le_sum (fun i _ => row i)
       _ = (∑ i,p i)^2 := by rw [←Finset.sum_mul,pow_two]
       _ ≤ _ := by simpa only [p,sq_abs] using H

theorem top_pencil_posDef {n : ℕ} (X : Fin n → Bool) (e : Fin n → ℝ) {α b : ℝ}
    (hb : 0 ≤ b) (large : b*(∑ i,(e i)^2)<α) : (massPencil α b X e).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨massPencil_symm _ _ _ _,?_⟩
  intro x hx
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))
  have sq : x ⬝ᵥ x=∑ i,(x i)^2 := by simp [dotProduct,pow_two]
  have H := neg_abs_le (x ⬝ᵥ massMask X e *ᵥ x)
  have bound := word_quadratic_bound X e x
  have L : -(∑ i,(e i)^2)*(x ⬝ᵥ x) ≤ x ⬝ᵥ massMask X e *ᵥ x := by rw [sq]; linarith
  have high := mul_pos (sub_pos.mpr large) pos
  simp only [star_trivial,massPencil,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  nlinarith only [high,mul_le_mul_of_nonneg_left L hb]

theorem top_pencil_index {n : ℕ} (X : Fin n → Bool) (e : Fin n → ℝ) {α b : ℝ}
    (hb : 0 ≤ b) (large : b*(∑ i,(e i)^2)<α) : negIndex (massPencil α b X e)=0 := by
  by_contra! hn
  obtain ⟨v,hv⟩ := (negIndex_pos_iff _).mp (Nat.zero_lt_of_ne_zero hn)
  have H := (top_pencil_posDef X e hb large).posSemidef.dotProduct_mulVec_nonneg v
  simpa using (not_lt_of_ge H) hv

end IntervalSpread.WordFlow
end

-- module RegularWords
section
namespace IntervalSpread.WordFlow
open Matrix Filter Set
open scoped Topology

theorem cofinite_word_regular {n : ℕ} (X : Fin n → Bool) (e : Fin n → ℝ) (b : ℝ) :
    ∀ᶠ l in cofinite, RegularPrefix l b X e := by
  have H (j : Fin (n+1)) : ∀ᶠ l in cofinite,
      IsUnit (massPencil l b (X ∘ Fin.castLE (Nat.le_of_lt_succ j.isLt)) (e ∘ Fin.castLE (Nat.le_of_lt_succ j.isLt))).det := by
    let h := Nat.le_of_lt_succ j.isLt
    let N := massMask (X ∘ Fin.castLE h) (e ∘ Fin.castLE h)
    filter_upwards [(-(b • N)).finite_real_spectrum.eventually_cofinite_notMem] with l hl
    have U := spectrum.notMem_iff.mp hl
    exact (Matrix.isUnit_iff_isUnit_det _).mp (by
      simpa [massPencil,N,h,Algebra.algebraMap_eq_smul_one] using U)
  filter_upwards [eventually_all.mpr H] with l hl
  intro k hk
  exact hl ⟨k,Nat.lt_succ_of_le hk⟩

/-- One finite exceptional set suffices for every integral word up to a fixed order,
    including all integer exchanges preserving that order. -/
theorem cofinite_all_integer_words (n : ℕ) (b : ℝ) :
    ∀ᶠ l in cofinite, ∀ j : Fin (n+1), ∀ X : Fin j.val → Bool, RegularPrefix l b X (fun _ => 1) := by
  apply eventually_all.mpr
  intro j; apply eventually_all.mpr; intro X
  exact cofinite_word_regular X _ b

theorem top_regular_of_mass {n : ℕ} (X : Fin n → Bool) (e : Fin n → ℝ) {α b : ℝ}
    (hb : 0 ≤ b) (large : b*(∑ i,(e i)^2)<α) : RegularPrefix α b X e := by
  intro k h
  have sum : (∑ i : Fin k, (e (Fin.castLE h i))^2) ≤ ∑ i : Fin n, (e i)^2 := by
    exact Finset.sum_le_sum_of_injOn (Fin.castLE h)
      (fun _ _ _ _ eq => Fin.ext (congrArg (fun i : Fin n => i.val) eq)) (by simp) (by intros; rfl) (by intros; positivity)
  have pos := top_pencil_posDef (X ∘ Fin.castLE h) (e ∘ Fin.castLE h) hb
    ((mul_le_mul_of_nonneg_left sum hb).trans_lt large)
  exact (Matrix.isUnit_iff_isUnit_det _).mp pos.isUnit

end IntervalSpread.WordFlow
end

-- module WordEncoding
section
namespace IntervalSpread.WordFlow
open NLA.Statements.SP08 Matrix

/-- Sort a finite family by its real key, breaking ties by any enumeration. -/
theorem key_enumeration {ι : Type*} [Fintype ι] (key : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (key ∘ e) := by
  classical
  let f : ι → ℝ ×ₗ Fin (Fintype.card ι) := fun i => toLex (key i,Fintype.equivFin ι i)
  have inj : Function.Injective f := by
    intro x y h
    exact (Fintype.equivFin ι).injective (congrArg (fun p => (ofLex p).2) h)
  letI : LinearOrder ι := LinearOrder.lift' f inj
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  exact ⟨e.toEquiv,fun i j h => Prod.Lex.monotone_fst (f (e i)) (f (e j)) (e.monotone h)⟩

def unitMask {n : ℕ} (X : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if X (max i j) then 1 else 0

/-- Permutation from a pair of ordinary words to a given ordered endpoint matrix. -/
theorem ordered_word_encoding {n : ℕ} {b : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (sym : A.IsSymm) (endpt : ∀ i j, A i j=1-b ∨ A i j=1) (words : OrderedWords A) :
    ∃ l m : ℕ, ∃ e : (Fin l ⊕ Fin m) ≃ Fin n, ∃ X : Fin l → Bool, ∃ Y : Fin m → Bool,
      A.submatrix e e=Matrix.of (fun (_ _ : Fin l ⊕ Fin m) => (1:ℝ))-b • fromBlocks (unitMask X) 0 0 (unitMask Y) := by
  classical
  obtain ⟨side,key,cross,within⟩ := words
  let s : Set (Fin n) := {i | side i=true}
  obtain ⟨f,hf⟩ := key_enumeration (fun i : s => key i)
  obtain ⟨g,hg⟩ := key_enumeration (fun i : (sᶜ : Set (Fin n)) => key i)
  let e := (Equiv.sumCongr f g).trans (Equiv.Set.sumCompl s)
  let a := fun i => decide (A i i=1-b)
  have diag (i) : A i i=1-b*(if a i then 1 else 0) := by
    by_cases h : A i i=1-b
    · simp [a,h]
    · simpa [a,h] using (endpt i i).resolve_left h
  have Ssym (i j) : A i j=A j i := sym.apply j i
  have block {k : ℕ} (F : Fin k → Fin n) (const : ∀ i j, side (F i)=side (F j))
      (inc : Monotone (key ∘ F)) (i j : Fin k) :
      A (F i) (F j)=1-b*(unitMask (a ∘ F) i j) := by
    rcases le_total i j with h|h
    · rw [within _ _ (const _ _) (inc h),diag]
      simp [unitMask,max_eq_right h]
    · rw [Ssym,within _ _ (const _ _) (inc h),diag]
      simp [unitMask,max_eq_left h]
  have tog (i) : side (f i)=true := (f i).2
  have off (i) : side (g i)=false := Bool.eq_false_iff.mpr (g i).2
  refine ⟨_,_,e,a ∘ fun i => ↑(f i),a ∘ fun i => ↑(g i),?_⟩
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact block (fun i => f i) (fun i j => (tog i).trans (tog j).symm) hf i j
    | inr j =>
      change A (f i) (g j)=1-b*0
      simpa using cross (f i) (g j) (by rw [tog,off]; decide)
  | inr i =>
    cases j with
    | inl j =>
      change A (g i) (f j)=1-b*0
      simpa using cross (g i) (f j) (by rw [tog,off]; decide)
    | inr j => exact block (fun i => g i) (fun i j => (off i).trans (off j).symm) hg i j

def HasYX {n : ℕ} (X : Fin n → Bool) : Prop :=
  ∃ i j, i < j ∧ X i=false ∧ X j=true

theorem unitMask_hasYX {n : ℕ} {b : ℝ} (hb : b ≠ 0) (X : Fin n → Bool) (i j : Fin n)
    (di : 1-b*unitMask X i i=1) (low : 1-b*unitMask X i j=1-b) : HasYX X := by
  have left : X i=false := by
    cases H : X i
    · rfl
    · simp [unitMask,H] at di; contradiction
  have right : X (max i j)=true := by
    cases H : X (max i j)
    · simp [unitMask,H] at low; exact (hb (by linarith)).elim
    · rfl
  by_cases lt : i < j
  · exact ⟨i,j,lt,left,by simpa [max_eq_right lt.le] using right⟩
  · simp [max_eq_left (le_of_not_gt lt),left] at right

theorem encoded_hasYX {n l m : ℕ} {b : ℝ} (hb : b ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (e : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (enc : A.submatrix e e=Matrix.of (fun (_ _ : Fin l ⊕ Fin m) => (1:ℝ))-
      b • fromBlocks (unitMask X) 0 0 (unitMask Y)) (mixed : ¬ NoMixed (1-b) A) :
    HasYX X ∨ HasYX Y := by
  unfold NoMixed at mixed
  push_neg at mixed
  obtain ⟨i,j,di,edge⟩ := mixed
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change A.submatrix e e i i=1 at di
  change A.submatrix e e i j=1-b at edge
  rw [enc] at di edge
  cases i with
  | inl i =>
    cases j with
    | inl j => exact Or.inl (unitMask_hasYX hb X i j di edge)
    | inr j => change 1-b*0=1-b at edge; simp at edge; exact (hb (by linarith)).elim
  | inr i =>
    cases j with
    | inl j => change 1-b*0=1-b at edge; simp at edge; exact (hb (by linarith)).elim
    | inr j => exact Or.inr (unitMask_hasYX hb Y i j di edge)

end IntervalSpread.WordFlow
end

-- module PairedWords
section
namespace IntervalSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

def pairedMatrix {l m : ℕ} (X : Fin l → Bool) (Y : Fin m → Bool) (e : Fin l → ℝ) (f : Fin m → ℝ) (b : ℝ) :=
  vecMulVec (Sum.elim e f) (Sum.elim e f)-b • fromBlocks (massMask X e) 0 0 (massMask Y f)

theorem encoded_paired {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (enc : A.submatrix E E=Matrix.of (fun (_ _ : Fin l ⊕ Fin m) => (1:ℝ))-
      b • fromBlocks (unitMask X) 0 0 (unitMask Y)) :
    A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b := by
  rw [enc]; ext i j; cases i <;> cases j <;> simp [pairedMatrix,vecMulVec_apply,massMask,unitMask,fromBlocks]

theorem top_pair_test {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool) (e : Fin l → ℝ) (f : Fin m → ℝ)
    (hn : 0<n) (sym : A.IsHermitian) (hb : 0 < b) (enc : A.submatrix E E=pairedMatrix X Y e f b)
    (hX : b*(∑ i,(e i)^2)<α) (hY : b*(∑ i,(f i)^2)<α) :
    α < sSup (spectrum ℝ A) ↔ omega b (massPencil α b X e) e+omega b (massPencil α b Y f) f<2-b := by
  rw [←above_top hn A sym,←negIndex_submatrix E]
  have eq : (algebraMap ℝ _ α-A).submatrix E E=
      fromBlocks (massPencil α b X e) 0 0 (massPencil α b Y f)-vecMulVec (Sum.elim e f) (Sum.elim e f) := by
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) α).submatrix E E - A.submatrix E E = _
    rw [enc,Algebra.algebraMap_eq_smul_one]
    ext i j; cases i <;> cases j <;> simp [massPencil,pairedMatrix,Matrix.submatrix_apply,
      Matrix.one_apply,fromBlocks] <;> ring
  rw [eq]
  exact two_word_top (top_regular_of_mass X e hb.le hX).full (top_regular_of_mass Y f hb.le hY).full
    (massPencil_symm _ _ _ _) (massPencil_symm _ _ _ _) (top_pencil_index X e hb.le hX)
    (top_pencil_index Y f hb.le hY) e f hb

theorem bottom_pair_test {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {β b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool) (e : Fin l → ℝ) (f : Fin m → ℝ)
    (hn : 0<n) (sym : A.IsHermitian) (hb : 0 < b) (enc : A.submatrix E E=pairedMatrix X Y e f b)
    (hX : RegularPrefix (-β) b X e) (hY : RegularPrefix (-β) b Y f) :
    let c := negIndex (massPencil β (-b) X e)+negIndex (massPencil β (-b) Y f)
    sInf (spectrum ℝ A) < -β ↔ 2 ≤ c ∨ (c=1 ∧ 2-b<omega b (massPencil (-β) b X e) e+
      omega b (massPencil (-β) b Y f) f) := by
  dsimp only
  rw [←below_bottom hn A sym,←negIndex_submatrix E]
  have eq : (algebraMap ℝ _ β+A).submatrix E E=
      fromBlocks (massPencil β (-b) X e) 0 0 (massPencil β (-b) Y f)+vecMulVec (Sum.elim e f) (Sum.elim e f) := by
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) β).submatrix E E + A.submatrix E E = _
    rw [enc,Algebra.algebraMap_eq_smul_one]
    ext i j; cases i <;> cases j <;> simp [massPencil,pairedMatrix,Matrix.submatrix_apply,
      Matrix.one_apply,fromBlocks] <;> ring
  have unit {k} (W : Fin k → Bool) (v : Fin k → ℝ) (h : RegularPrefix (-β) b W v) :
      IsUnit (massPencil β (-b) W v).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    have H := (Matrix.isUnit_iff_isUnit_det _).mpr h.full
    simpa [←neg_massPencil] using H.neg
  rw [eq,two_word_bottom (unit X e hX) (unit Y f hY) (massPencil_symm _ _ _ _) (massPencil_symm _ _ _ _) e f hb,
    neg_massPencil,neg_massPencil]

end
end IntervalSpread.WordFlow
end

-- module RealizedWord
section
namespace IntervalSpread.WordFlow
open Matrix
noncomputable section

/-- A state evaluated on a specified weighted word, including regularity of
every prefix and the actual inertia of its lower test pencil. -/
structure RealizedWord {n : ℕ} (α β b : ℝ) (X : Fin n → Bool) (e : Fin n → ℝ)
    (c : ℕ) (u v : ℝ) : Prop where
  top : RegularPrefix α b X e
  bot : RegularPrefix (-β) b X e
  upper : omega b (massPencil α b X e) e=u
  lower : omega b (massPencil (-β) b X e) e=v
  count : negIndex (massPencil β (-b) X e)=c

theorem realized_empty (α β b : ℝ) (X : Fin 0 → Bool) (e : Fin 0 → ℝ) :
    RealizedWord α β b X e 0 1 1 := by
  have empty (l : ℝ) : RegularPrefix l b X e := by
    intro k hk
    have eq : k=0 := by omega
    subst k; simp
  refine ⟨empty _,empty _,by simp [omega,dotProduct],by simp [omega,dotProduct],?_⟩
  by_contra! pos
  obtain ⟨x,hx⟩ := (negIndex_pos_iff _).mp (Nat.zero_lt_of_ne_zero pos)
  simp [dotProduct] at hx

private theorem regular_extend {n : ℕ} {l b : ℝ} {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (old : RegularPrefix l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc))
    (full : IsUnit (massPencil l b X e).det) : RegularPrefix l b X e := by
  intro k hk
  rcases hk.eq_or_lt with h|h
  · subst k; exact full
  · exact old k (Nat.le_of_lt_succ h)

private theorem step_unit {n : ℕ} {l b : ℝ} {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (hl : l≠0) (old : RegularPrefix l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc))
    {w : ℝ} (val : omega b (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)) (e ∘ Fin.castSucc)=w)
    (nz : X (Fin.last n)=true → l+b*(e (Fin.last n))^2*w≠0) :
    RegularPrefix l b X e := by
  apply regular_extend old
  have d := det_submatrix_equiv_self (lastEquiv n) (massPencil l b X e)
  rw [massPencil_last] at d
  have D := (word_det_step (X (Fin.last n)) l b (e (Fin.last n)) (e ∘ Fin.castSucc)
    (massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc))).1
  rw [det_word_update old.full,val] at D
  rw [←d,D,isUnit_iff_ne_zero]
  cases key : X (Fin.last n)
  · simpa using mul_ne_zero hl (isUnit_iff_ne_zero.mp old.full)
  · simp only [ite_true]
    rw [show l*(_ : ℝ)+b*e (Fin.last n)^2*(_*w) =
      (l+b*e (Fin.last n)^2*w)*(massPencil l b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det by ring]
    exact mul_ne_zero (nz key) (isUnit_iff_ne_zero.mp old.full)

theorem realized_step {n : ℕ} {α β b u v : ℝ} {c : ℕ}
    {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (ha : 0<α) (hp : 0<β)
    (old : RealizedWord α β b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc) c u v)
    (top : X (Fin.last n)=true → α+b*(e (Fin.last n))^2*u≠0)
    (bot : X (Fin.last n)=true → -β+b*(e (Fin.last n))^2*v≠0) :
    let s := e (Fin.last n)
    let t := b/β*s^2
    let r := β/α
    RealizedWord α β b X e ((if X (Fin.last n)=true ∧ 1<t*v then 1 else 0)+c)
      (if X (Fin.last n) then xu r u t else u-r*t)
      (if X (Fin.last n) then xv v t else v+t) := by
  have hi := step_unit ha.ne' old.top old.upper top
  have lo := step_unit (neg_ne_zero.mpr hp.ne') old.bot old.lower bot
  have J : IsUnit (massPencil β (-b) (X ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det := by
    rw [←Matrix.isUnit_iff_isUnit_det]
    have H := (Matrix.isUnit_iff_isUnit_det _).mpr old.bot.full
    simpa [←neg_massPencil] using H.neg
  have idx := negIndex_last β b X e hp J
  dsimp only at idx ⊢
  rw [neg_massPencil,old.lower,old.count] at idx
  have a := omega_last α b X e ha.ne' old.top.full hi.full
  have d := omega_last (-β) b X e (neg_ne_zero.mpr hp.ne') old.bot.full lo.full
  dsimp only at a d
  let s := e (Fin.last n)
  have rt : b*s^2/α=β/α*(b/β*s^2) := by field_simp
  have nt : b*s^2/(-β)= -(b/β*s^2) := by field_simp
  have thr : β<b*s^2*v ↔ 1<b/β*s^2*v := by
    rw [show b/β*s^2*v=b*s^2*v/β by ring,lt_div_iff₀ hp,one_mul]
  rw [old.upper,rt] at a
  rw [old.lower,nt] at d
  refine ⟨hi,lo,a,?_,?_⟩
  · simpa [xv,sub_eq_add_neg] using d
  · change negIndex _=(if X (Fin.last n)=true ∧ β<b*s^2*v then 1 else 0)+c at idx
    simp only [thr] at idx
    exact idx

end
end IntervalSpread.WordFlow
end

-- module RunEvaluation
section
namespace IntervalSpread.WordFlow
noncomputable section

theorem realized_x {n : ℕ} {α β b u v t : ℝ} {c : ℕ} {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (ha : 0<α) (hp : 0<β) (hb : 0≤b) (hu : 0≤u)
    (old : RealizedWord α β b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc) c u v)
    (key : X (Fin.last n)=true) (time : b/β*(e (Fin.last n))^2=t) (reg : t*v≠1) :
    RealizedWord α β b X e ((if 1<t*v then 1 else 0)+c) (xu (β/α) u t) (xv v t) := by
  have ht : 0 ≤ b*e (Fin.last n)^2*u := by positivity
  have h := realized_step ha hp old (fun _ => (by linarith : 0<α+b*e (Fin.last n)^2*u).ne')
    (fun _ z => reg (by rw [←time]; field_simp [hp.ne']; linarith))
  simpa only [key,time,ite_true,true_and] using h

theorem realized_y {n : ℕ} {α β b u v t : ℝ} {c : ℕ} {X : Fin (n+1) → Bool} {e : Fin (n+1) → ℝ}
    (ha : 0<α) (hp : 0<β)
    (old : RealizedWord α β b (X ∘ Fin.castSucc) (e ∘ Fin.castSucc) c u v)
    (key : X (Fin.last n)=false) (time : b/β*(e (Fin.last n))^2=t) :
    RealizedWord α β b X e c (u-(β/α)*t) (v+t) := by
  have h := realized_step ha hp old (by simp [key]) (by simp [key])
  simpa [key,time] using h

end
end IntervalSpread.WordFlow
end

-- module IntegerTrace
section
namespace IntervalSpread.WordFlow
open Matrix
noncomputable section

def reverseLetters : {n : ℕ} → (Fin n → Bool) → List Bool
  | 0, _ => []
  | n+1, X => X (Fin.last n) :: reverseLetters (X ∘ Fin.castSucc)

def MixedLetters : List Bool → Prop
  | [] => False
  | a::xs => MixedLetters xs ∨ (a=true ∧ false ∈ xs)

theorem reverseLetters_mem {n : ℕ} (X : Fin n → Bool) (b : Bool) :
    b ∈ reverseLetters X ↔ ∃ i, X i=b := by
  induction n with
  | zero => simp [reverseLetters]
  | succ n ih =>
    rw [reverseLetters,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨Fin.last n,h.symm⟩
      · exact ⟨i.castSucc,h⟩
    · rintro ⟨i,h⟩
      induction i using Fin.lastCases with
      | last => exact Or.inl h.symm
      | cast i => exact Or.inr ⟨i,h⟩

theorem mixedLetters_of_hasYX {n : ℕ} (X : Fin n → Bool) (mix : HasYX X) :
    MixedLetters (reverseLetters X) := by
  induction n with
  | zero => obtain ⟨i,_⟩ := mix; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨i,j,lt,hi,hj⟩ := mix
    rw [reverseLetters,MixedLetters]
    induction j using Fin.lastCases with
    | last =>
      right; refine ⟨hj,(reverseLetters_mem _ _).2 ?_⟩
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ lt).elim
      | cast i => exact ⟨i,hi⟩
    | cast j =>
      left; apply ih
      induction i using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last j).asymm lt).elim
      | cast i => exact ⟨i,j,Fin.castSucc_lt_castSucc_iff.mp lt,hi,hj⟩

/-- Unit-weight trace with the letters retained in reverse chronological
order. The duration of one vertex on the bottom clock is η. -/
inductive IntegerTrace (r η : ℝ) : List Bool → ℕ → ℝ → ℝ → Prop where
  | start : IntegerTrace r η [] 0 1 1
  | x {xs c u v} (old : IntegerTrace r η xs c u v) (reg : η*v≠1) :
      IntegerTrace r η (true::xs) ((if 1<η*v then 1 else 0)+c) (xu r u η) (xv v η)
  | y {xs c u v} (old : IntegerTrace r η xs c u v) :
      IntegerTrace r η (false::xs) c (u-r*η) (v+η)

theorem IntegerTrace.forget {r η u v : ℝ} {xs : List Bool} {c : ℕ} (he : 0≤η)
    (tr : IntegerTrace r η xs c u v) : TwoStateTrace r (η*xs.length) c u v := by
  induction tr with
  | start => simpa using (TwoStateTrace.start (r:=r))
  | x old reg ih => simpa [mul_add] using ih.x η he reg
  | y old ih => simpa [mul_add] using ih.y η he

theorem integer_matrix_trace {n : ℕ} {α β b : ℝ} (ha : 0<α) (hp : 0<β)
    (X : Fin n → Bool) (hi : RegularPrefix α b X (fun _ => 1)) (lo : RegularPrefix (-β) b X (fun _ => 1)) :
    IntegerTrace (β/α) (b/β) (reverseLetters X) (negIndex (massPencil β (-b) X (fun _ => 1)))
      (omega b (massPencil α b X (fun _ => 1)) (fun _ => 1))
      (omega b (massPencil (-β) b X (fun _ => 1)) (fun _ => 1)) := by
  induction n with
  | zero =>
    have emp := realized_empty α β b X (fun _ => 1)
    rw [emp.count,emp.upper,emp.lower]; exact .start
  | succ n ih =>
    let Y := X ∘ Fin.castSucc
    let f : Fin n → ℝ := fun _ => 1
    let u := omega b (massPencil α b Y f) f
    let v := omega b (massPencil (-β) b Y f) f
    let c := negIndex (massPencil β (-b) Y f)
    have old : RealizedWord α β b Y f c u v := ⟨hi.init,lo.init,rfl,rfl,rfl⟩
    have tr : IntegerTrace (β/α) (b/β) (reverseLetters Y) c u v := ih Y hi.init lo.init
    have A := realized_step (X:=X) (e:=fun _ => 1) ha hp old
      (fun h => last_pivot_ne _ _ _ _ hi h) (fun h => last_pivot_ne _ _ _ _ lo h)
    rw [A.count,A.upper,A.lower,reverseLetters]
    cases key : X (Fin.last n)
    · simpa using tr.y
    · have nz := last_pivot_ne (-β) b X (fun _ => 1) lo key
      change -β+b*1^2*v≠0 at nz
      have reg : b/β*v≠1 := by
        intro h; apply nz; field_simp [hp.ne'] at h; linarith
      simpa using tr.x reg

end
end IntervalSpread.WordFlow
end

-- module PostPoleTail
section
namespace IntervalSpread.WordFlow

/-- A suffix with arbitrary initial state and nonnegative top coordinate throughout. -/
inductive RunTail (r U V : ℝ) : ℝ → ℕ → ℝ → ℝ → Prop where
  | start : RunTail r U V 0 0 U V
  | x {T c u v} (old : RunTail r U V T c u v) (s : ℝ) (hs : 0 ≤ s) (regular : s*v ≠ 1) :
      RunTail r U V (T+s) ((if 1<s*v then 1 else 0)+c) (xu r u s) (xv v s)
  | y {T c u v} (old : RunTail r U V T c u v) (s : ℝ) (hs : 0 ≤ s) (ok : 0 ≤ u-r*s) :
      RunTail r U V (T+s) c (u-r*s) (v+s)

private theorem pureY_top {r s u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u-r*s ≤ xu r u s := by
  have d : 0 < 1+r*s*u := by positivity
  unfold xu; rw [le_div_iff₀ d]
  have sq := mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu1),hu1] : u^2 ≤ 1) (mul_nonneg hr hs)
  nlinarith only [sq,mul_nonneg (sq_nonneg (r*s)) hu]

/-- Once v is nonnegative, switching all later time to Y matches every target
    at most one, including paths that cross an additional pole. -/
private theorem positive_x_cap {v s k : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hk : min 1 v ≤ k) (_reg : s*v ≠ 1) :
    if 1<s*v then 1 ≤ k+s else 0 ≤ xv v s ∧ min 1 (xv v s) ≤ k+s := by
  by_cases done : 1 ≤ k+s
  · split_ifs with cross
    · exact done
    · exact ⟨div_nonneg hv (sub_nonneg.mpr (le_of_not_gt cross)),(min_le_left _ _).trans done⟩
  have kv : k < 1 := by linarith only [lt_of_not_ge done,hs]
  have vk : v ≤ k := by
    rcases le_total 1 v with h|h
    · rw [min_eq_left h] at hk; linarith
    · simpa [min_eq_right h] using hk
  have v1 : v < 1 := vk.trans_lt kv
  have ss : s < 1 := by linarith only [lt_of_not_ge done,hv,vk]
  have pre : s*v < 1 := (mul_le_of_le_one_right hs v1.le).trans_lt ss
  rw [ite_eq_right pre.not_gt]
  refine ⟨div_nonneg hv (sub_nonneg.mpr pre.le),(min_le_right _ _).trans ?_⟩
  unfold xv; rw [div_le_iff₀ (sub_pos.mpr pre)]
  have prod : v*(k+s) ≤ 1 := by
    have ek : 0 ≤ k+s := add_nonneg (hv.trans vk) hs
    calc v*(k+s) ≤ 1*(k+s) := mul_le_mul_of_nonneg_right v1.le ek
         _ ≤ 1 := by linarith only [lt_of_not_ge done]
  nlinarith only [mul_le_mul_of_nonneg_left prod hs,vk]

/-- Sorting until v reaches zero and then using only Y. The alternatives distinguish
    the prefix on which sorting is still exact from the suffix on which the target is capped. -/
private theorem tail_sort_aux {r U V T u v : ℝ} {c : ℕ} (hr : 0 < r) (hU : 0 ≤ U)
    (h1 : U ≤ 1) (hV : V ≤ 0) (path : RunTail r U V T c u v) :
    0 ≤ u ∧ u ≤ 1 ∧ ∃ h k : ℝ, 0 ≤ h ∧ 0 ≤ k ∧ h+k=T ∧
      ( (c=0 ∧ v ≤ 0 ∧ NonnegativeTrace r U h k u ∧ NonnegativeTrace 1 (-V) h k (-v)) ∨
        (xAdvance r h U-r*k ≤ u ∧
          (if c=0 then 0 ≤ v ∧ min 1 v ≤ -(xAdvance 1 h (-V))+k else 1 ≤ -(xAdvance 1 h (-V))+k)) ) := by
  induction path with
  | start =>
    exact ⟨hU,h1,0,0,le_rfl,le_rfl,by ring,Or.inl ⟨rfl,hV,.start hU,.start (neg_nonneg.mpr hV)⟩⟩
  | @x T c u v old s hs reg ih =>
    obtain ⟨hu,hu1,h,k,hh,hk,total,mode⟩ := ih
    have d : 0 < 1+r*s*u := by positivity
    refine ⟨div_nonneg hu d.le,(div_le_one d).2 (by linarith only [hu1,mul_nonneg (mul_nonneg hr.le hs) hu]),?_⟩
    rcases mode with ⟨zero,vneg,top,bot⟩ | ⟨top,bot⟩
    · have cross : ¬1<s*v := by linarith only [mul_nonpos_of_nonneg_of_nonpos hs vneg]
      have eq : -xv v s=xAdvance 1 s (-v) := by simp [xv,xAdvance,sub_eq_add_neg,div_eq_mul_inv]
      refine ⟨h+s,k,add_nonneg hh hs,hk,by linarith only [total],Or.inl ⟨by simp [cross,zero],
        div_nonpos_of_nonpos_of_nonneg vneg (sub_nonneg.mpr (le_of_not_gt cross)),top.x s hs,?_⟩⟩
      rw [eq]; exact bot.x s hs
    · refine ⟨h,k+s,hh,add_nonneg hk hs,by linarith only [total],Or.inr ⟨?_,?_⟩⟩
      · linarith only [top,pureY_top hr.le hs hu hu1,mul_add r k s]
      by_cases z : c=0
      · simp only [z,ite_true] at bot
        have b := positive_x_cap bot.1 hs bot.2 reg
        by_cases cross : 1<s*v <;> simpa [cross,z,add_assoc] using b
      · split_ifs at bot ⊢ <;> first | omega | linarith
  | @y T c u v old s hs ok ih =>
    obtain ⟨hu,hu1,h,k,hh,hk,total,mode⟩ := ih
    refine ⟨ok,by linarith only [hu1,mul_nonneg hr.le hs],h,k+s,hh,add_nonneg hk hs,by linarith only [total],?_⟩
    rcases mode with ⟨zero,vneg,top,bot⟩ | ⟨top,bot⟩
    · by_cases neg : v+s ≤ 0
      · refine Or.inl ⟨zero,neg,top.y s hs ok,?_⟩
        convert bot.y s hs (by linarith only [neg]) using 1; ring
      · have saved := (post_pole_sort hr.le top).2.2.2.2
        have Vsaved := (post_pole_sort zero_le_one bot).2.2.2.2
        refine Or.inr ⟨by linarith only [saved,mul_add r k s],?_⟩
        simp only [zero,ite_true]
        exact ⟨(lt_of_not_ge neg).le,(min_le_right _ _).trans (by linarith only [Vsaved])⟩
    · refine Or.inr ⟨by linarith only [top,mul_add r k s],?_⟩
      split_ifs at bot ⊢ with z
      · refine ⟨add_nonneg bot.1 hs,?_⟩
        rcases le_total 1 v with le|le
        · rw [min_eq_left le] at bot
          exact (min_le_left _ _).trans (by linarith only [bot.2,hs])
        · rw [min_eq_right le] at bot
          exact (min_le_right _ _).trans (by linarith only [bot.2])
      · linarith only [bot,hs]

theorem tail_sort {r U V T u v goal : ℝ} {c : ℕ} (hr : 0 < r) (hU : 0 ≤ U)
    (h1 : U ≤ 1) (hV : V ≤ 0) (path : RunTail r U V T c u v)
    (hg : goal ≤ 1) (reached : 0<c ∨ goal ≤ v) :
    ∃ h k : ℝ, 0 ≤ h ∧ 0 ≤ k ∧ h+k=T ∧ xAdvance r h U-r*k ≤ u ∧
      goal ≤ -(xAdvance 1 h (-V))+k := by
  obtain ⟨_,_,h,k,hh,hk,total,mode⟩ := tail_sort_aux hr hU h1 hV path
  refine ⟨h,k,hh,hk,total,?_⟩
  rcases mode with ⟨z,vneg,top,bot⟩ | ⟨top,bot⟩
  · have a := (post_pole_sort hr.le top).2.2.2.2
    have b := (post_pole_sort zero_le_one bot).2.2.2.2
    have ok := reached.resolve_left (by omega)
    exact ⟨a,by linarith only [ok,b]⟩
  · refine ⟨top,?_⟩
    split_ifs at bot with z
    · exact (le_min hg (reached.resolve_left (by omega))).trans bot.2
    · exact hg.trans bot

end IntervalSpread.WordFlow
end

-- module CrossingGap
section
namespace IntervalSpread

/-- Translating both positive denominators by the same nonnegative amount
reduces their reciprocal difference. -/
theorem crossing_reciprocal_gap {A B c : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hc : 0 ≤ c) :
    0 ≤ 1 / (A + c) - 1 / (B + c) ∧
      1 / (A + c) - 1 / (B + c) ≤ 1 / A - 1 / B := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hAc : 0 < A + c := by positivity
  have hBc : 0 < B + c := by positivity
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hAc (by linarith))
  · rw [div_sub_div _ _ hAc.ne' hBc.ne', div_sub_div _ _ hA.ne' hB.ne']
    simp only [one_mul, mul_one, add_sub_add_right_eq_sub]
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hAB) (mul_pos hA hB)
    exact mul_le_mul (by linarith) (by linarith) hB.le hAc.le

end IntervalSpread
end

-- module FirstCrossing
section
namespace IntervalSpread.WordFlow

/-- Split a regular word immediately after the X step containing its first pole.
The suffix retains both coordinates and its exact count of later crossings. -/
theorem first_crossing_split {r T u v : ℝ} {c : ℕ} (hr : 0 < r)
    (tr : TwoStateTrace r T c u v) (budget : r*T<1) :
    (c=0 ∧ ZeroTrace r T u v) ∨
    ∃ pre a b q S, ∃ j : ℕ, ZeroTrace r pre a b ∧ 0<q ∧
      RunTail r (1/(1/a+r/b+r*q)) (-(1/q)) S j u v ∧
      c=j+1 ∧ T=pre+1/b+q+S := by
  induction tr with
  | start => exact Or.inl ⟨rfl,.start⟩
  | @y T c u v tr s hs ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    have low := (twoState_top hr tr old).2.2.2
    have pos : 0 < u-r*s := by nlinarith only [low,budget]
    rcases ih old with ⟨z,pr⟩|⟨pre,a,b,q,S,j,pr,hq,tail,hc,ht⟩
    · exact Or.inl ⟨z,pr.y s hs pos⟩
    · exact Or.inr ⟨pre,a,b,q,S+s,j,pr,hq,tail.y s hs pos.le,hc,by linarith only [ht]⟩
  | @x T c u v tr s hs reg ih =>
    have old : r*T<1 := by nlinarith only [budget,mul_nonneg hr.le hs]
    rcases ih old with ⟨z,pr⟩|⟨pre,a,b,q,S,j,pr,hq,tail,hc,ht⟩
    · rcases lt_or_gt_of_ne reg with before|after
      · exact Or.inl ⟨by simp [ite_eq_right before.not_gt,z],pr.x s hs before⟩
      · have shape := (zeroTrace_cost hr pr).1
        have hv := lt_of_lt_of_le zero_lt_one shape.large
        have hq : 0<s-1/v := sub_pos.mpr ((div_lt_iff₀ hv).2 after)
        have top : xu r u s=1/(1/u+r/v+r*(s-1/v)) := by
          unfold xu
          have hu := shape.pos
          apply (div_eq_div_iff (by positivity) (by positivity)).2
          field_simp [hu.ne',hv.ne']; ring
        have bot : xv v s= -(1/(s-1/v)) := by
          unfold xv
          rw [←neg_div]
          apply (div_eq_div_iff (sub_ne_zero.mpr reg.symm) hq.ne').2
          field_simp [hv.ne']; ring
        refine Or.inr ⟨T,u,v,s-1/v,0,0,pr,hq,?_,by simp [after,z],by ring⟩
        rw [top,bot]
        exact .start
    · exact Or.inr ⟨pre,a,b,q,S+s,_,pr,hq,tail.x s hs reg,by omega,by linarith only [ht]⟩

/-- A crossed word can be replaced by X for duration 1+Q and then Y for K.
It attains the top bound and every requested bottom corner at most one. -/
theorem crossed_word_compress {r T u v goal : ℝ} {c : ℕ} (hr : 0<r)
    (tr : TwoStateTrace r T c u v) (budget : r*T<1) (hit : 0<c)
    (cap : goal≤1) (reach : 1<c ∨ goal≤v) :
    ∃ Q K : ℝ, 0<Q ∧ 0≤K ∧ 1+Q+K≤T ∧
      1/(1+r*(1+Q))-r*K≤u ∧ goal≤ -(1/Q)+K := by
  rcases first_crossing_split hr tr budget with ⟨z,_⟩|⟨pre,a,b,q,S,j,Z,hq,tail,hc,ht⟩
  · omega
  let L := 1/a+r/b
  have shape := (zeroTrace_cost hr Z).1
  have hl : 1+r ≤ L := shape.reciprocal
  have h0 : 0<1+r := by linarith
  have hL : 0<L := h0.trans_le hl
  have d : 0<L+r*q := by positivity
  have top1 : 1/(L+r*q)≤1 := (div_le_one d).2 (by linarith only [hl,hr,mul_pos hr hq])
  obtain ⟨h,k,hh,hk,hS,top,bot⟩ := tail_sort hr (one_div_pos.mpr d).le top1
    (neg_nonpos.mpr (one_div_pos.mpr hq).le) tail cap
    (reach.imp_left (by omega))
  let Q := q+h
  have hQ : 0<Q := add_pos_of_pos_of_nonneg hq hh
  let g := 1/(1+r+r*Q)-1/(L+r*Q)
  have gap : 0≤g ∧ g≤1/(1+r)-1/L :=
    IntervalSpread.crossing_reciprocal_gap h0 hl (mul_pos hr hQ).le
  have xu_eq : xAdvance r h (1/(L+r*q))=1/(L+r*Q) := by
    unfold xAdvance Q
    field_simp [d.ne']; ring
  have xv_eq : xAdvance 1 h (- -(1/q))=1/Q := by
    unfold xAdvance Q
    rw [neg_neg]
    field_simp [hq.ne']
  change xAdvance r h (1/(L+r*q))-r*k≤u at top
  rw [xu_eq] at top
  rw [xv_eq] at bot
  have before := first_pole_cost hr Z
  change r+1/(1+r)-1/L ≤ r*(pre+1/b) at before
  have pay : g/r≤pre+1/b-1 := (div_le_iff₀ hr).2 (by nlinarith only [gap.2,before])
  refine ⟨Q,k+g/r,hQ,add_nonneg hk (div_nonneg gap.1 hr.le),?_,?_,?_⟩
  · dsimp [Q]; linarith only [pay,hS,ht]
  · rw [mul_add r k (g/r),show r*(g/r)=g by field_simp,show 1+r*(1+Q)=1+r+r*Q by ring]
    dsimp [g]; linarith only [top]
  · linarith only [bot,div_nonneg gap.1 hr.le]

end IntervalSpread.WordFlow
end
