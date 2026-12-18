import SP08Tail.Generated.FaceCover
import SP08Tail.Reduction

/-!
The four-face quartic analysis: the quartic gap and its shifts, the chart expression with its scaling and
normalization, the Taylor, parity and cube tests, and the catalogue's range signs. The last section adds
the helpers that check a consecutive block of the catalogue in one kernel reduction.
-/

-- module FarInteriorCoverage
section
namespace IntervalSpread.Certificate

theorem single_cover_0 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h1 : z ≤ w) (h2 : z ≤ c/57) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,z⟩ := by
  let v : Fin 5 → ℝ := ![x/57,z/57,w/57,c/57,1/57]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx0) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverSingle.covers0 v ok
  convert H using 1
  simp only [FarCoverSingle.target0,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem single_cover_1 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h0 : w ≤ z) (h2 : w ≤ c/57) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,w⟩ := by
  let v : Fin 5 → ℝ := ![x/57,z/57,w/57,c/57,1/57]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx1) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx1,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverSingle.covers1 v ok
  convert H using 1
  simp only [FarCoverSingle.target1,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem single_cover_2 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) (_hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h0 : c/57 ≤ z) (h1 : c/57 ≤ w) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,c/57⟩ := by
  let v : Fin 5 → ℝ := ![x/57,z/57,w/57,c/57,1/57]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx2) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx2,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverSingle.covers2 v ok
  convert H using 1
  simp only [FarCoverSingle.target2,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_0 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h1 : z ≤ w) (h2 : z ≤ c/21) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,z⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx0) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverMargin.covers0 v ok
  convert H using 1
  simp only [FarCoverMargin.target0,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_1 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h0 : w ≤ z) (h2 : w ≤ c/21) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,w⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx1) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx1,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverMargin.covers1 v ok
  convert H using 1
  simp only [FarCoverMargin.target1,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_2 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) (_hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 193/50 ≤ c) (hhi : c ≤ 4) (h0 : c/21 ≤ z) (h1 : c/21 ≤ w) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,c/21⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx2) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx2,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (norm_num [v,Form.eval]; linarith)
  have H := FarCoverMargin.covers2 v ok
  convert H using 1
  simp only [FarCoverMargin.target2,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

end IntervalSpread.Certificate
end

-- module FourFacePolynomial
section
namespace IntervalSpread.FourFace

noncomputable section

def c1 (_single : Bool) (x y z w h : ℝ) : ℝ :=
  - x * h + x + y + z - w * h + w

def c2 (single : Bool) (x y z w h : ℝ) : ℝ :=
  if single then
    - x * y * h - x * z * h - y * w * h - z * w * h^2 + z * w * h
  else
    - x * y * h - x * z * h + x * w * h^2 - 2 * x * w * h - y * w * h - z * w * h^2 + z * w * h

def c3 (single : Bool) (x y z w h : ℝ) : ℝ :=
  if single then
    x * z * w * h^3 - x * z * w * h^2 - y * z * w * h^2
  else
    x * y * w * h^2 + x * z * w * h^3 - 2 * x * z * w * h^2 - y * z * w * h^2

def c4 (_single : Bool) (x y z w h : ℝ) : ℝ :=
  x * y * z * w * h^3

def pencil (single : Bool) (l x y z w h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m := if single then 1-h else 1
  !![l-(1-h)*x, -x, -x, -m*x;
     -y, l-y, -y, -y;
     -z, -z, l-z, -(1-h)*z;
     -m*w, -w, -(1-h)*w, l-(1-h)*w]

def quartic (single : Bool) (x y z w h l : ℝ) : ℝ :=
  l^4 - c1 single x y z w h*l^3 + c2 single x y z w h*l^2
    - c3 single x y z w h*l + c4 single x y z w h

theorem pencil_det (single : Bool) (l x y z w h : ℝ) :
    (pencil single l x y z w h).det = quartic single x y z w h l := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  cases single <;> norm_num [pencil, Fin.succAbove, quartic, c1,c2,c3,c4] <;> ring

end
end IntervalSpread.FourFace
end

-- module FourFaceSpectrum
section
namespace IntervalSpread.FourFace
open Matrix
noncomputable section

def massRow (x y p z w : ℝ) : Fin 6 → ℝ := ![x,y,p,z,w,0]

def rowMatrix (x y p z w b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => massRow x y p z w i * (1-b*fiveMask i j)

theorem row_charpoly {x y p z w b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (fiveQuotient x y p z w b).charpoly = (rowMatrix x y p z w b).charpoly := by
  classical
  let e := fiveMassVector x y p z w
  let D := diagonal e
  let B : Matrix (Fin 6) (Fin 6) ℝ := fun i j => e i * (1-b*fiveMask i j)
  have he (i : Fin 6) : e i * e i = massRow x y p z w i := by
    fin_cases i <;> simp [e, fiveMassVector,massRow,←sq,Real.sq_sqrt,hx,hy,hp,hz,hw]
  have hL : fiveQuotient x y p z w b = B * D := by
    ext i j
    rw [show (B * D) i j = ∑ k, B i k * D k j from Matrix.mul_apply]
    simp [B,D,e,fiveQuotient,Matrix.diagonal_apply,mul_ite]
  have hR : rowMatrix x y p z w b = D * B := by
    ext i j
    rw [show (D * B) i j = ∑ k, D i k * B k j from Matrix.mul_apply]
    simp [B,D,rowMatrix,Matrix.diagonal_apply,ite_mul,←mul_assoc,he]
  rw [hL,hR,Matrix.charpoly_mul_comm]

private theorem peel {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (h : ∀ j, j ≠ i → M i j = 0) :
    M.det = M i i * (M.submatrix i.succAbove i.succAbove).det := by
  rw [Matrix.det_succ_row M i, Finset.sum_eq_single i]
  · simp [←Nat.two_mul,pow_mul]
  · intro j _ hji
    simp [h j hji]
  · simp

def rowPencil (l x y p z w b : ℝ) := Matrix.scalar (Fin 6) l - rowMatrix x y p z w b

theorem remove_last (l x y p z w b : ℝ) :
    (rowPencil l x y p z w b).det =
      l * ((rowPencil l x y p z w b).submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det := by
  rw [peel _ 5]
  · simp [rowPencil,rowMatrix,massRow,Matrix.scalar_apply]
  · intro j h
    simp [rowPencil,rowMatrix,massRow,Matrix.scalar_apply,Ne.symm h]

theorem pair_eval {x y z w b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (l : ℝ) :
    (fiveQuotient x y 0 z w b).charpoly.eval l = l^2 * quartic false x y z w b l := by
  rw [row_charpoly hx hy le_rfl hz hw,Matrix.eval_charpoly]
  change (rowPencil l x y 0 z w b).det = _
  rw [remove_last]
  let M := (rowPencil l x y 0 z w b).submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove
  change l * M.det = _
  have hr (j : Fin 5) (hj : j ≠ 2) : M 2 j = 0 := by
    fin_cases j <;> norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
      Matrix.scalar_apply,Matrix.diagonal_apply] at *
  have hd : M 2 2 = l := by
    norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
      Matrix.scalar_apply,Matrix.diagonal_apply]
  have hm : M.submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove =
      pencil false l x y z w b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
        Matrix.scalar_apply,Matrix.diagonal_apply,pencil,fiveMask,Equiv.swap_apply_def] <;> ring
  rw [peel M 2 hr, hd, hm, pencil_det]
  ring

theorem single_eval {x y z w b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (l : ℝ) :
    (fiveQuotient 0 y x z w b).charpoly.eval l = l^2 * quartic true x y z w b l := by
  rw [row_charpoly le_rfl hy hx hz hw,Matrix.eval_charpoly]
  change (rowPencil l 0 y x z w b).det = _
  rw [remove_last]
  let M := (rowPencil l 0 y x z w b).submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove
  change l * M.det = _
  have hr (j : Fin 5) (hj : j ≠ 0) : M 0 j = 0 := by
    fin_cases j <;> norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
      Matrix.scalar_apply,Matrix.diagonal_apply] at *
  have hd : M 0 0 = l := by
    norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
      Matrix.scalar_apply,Matrix.diagonal_apply]
  have hm : M.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove =
      (pencil true l x y z w b).submatrix (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M,rowPencil,rowMatrix,massRow,submatrix_apply,Fin.succAbove,
        Matrix.scalar_apply,Matrix.diagonal_apply,pencil,fiveMask,Equiv.swap_apply_def] <;> ring
  rw [peel M 0 hr, hd, hm, Matrix.det_submatrix_equiv_self, pencil_det]
  ring

end
end IntervalSpread.FourFace
end

-- module QuarticGap
section
namespace IntervalSpread
namespace QuarticGap

noncomputable def coeff0 (a b c d : ℝ) : ℝ :=
  - 27 * a^4 * d^2 + 18 * a^3 * b * c * d - 4 * a^3 * c^3 - 4 * a^2 * b^3 * d + a^2 * b^2 * c^2 + 144 * a^2 * b * d^2 - 6 * a^2 * c^2 * d - 80 * a * b^2 * c * d + 18 * a * b * c^3 - 192 * a * c * d^2 + 16 * b^4 * d - 4 * b^3 * c^2 - 128 * b^2 * d^2 + 144 * b * c^2 * d - 27 * c^4 + 256 * d^3

noncomputable def coeff1 (a b c d : ℝ) : ℝ :=
  - 9 * a^4 * c^2 + 6 * a^3 * b^2 * c + 18 * a^3 * c * d - a^2 * b^4 - 6 * a^2 * b^2 * d + 42 * a^2 * b * c^2 + 72 * a^2 * d^2 - 26 * a * b^3 * c - 120 * a * b * c * d - 54 * a * c^3 + 4 * b^5 + 32 * b^3 * d + 18 * b^2 * c^2 - 192 * b * d^2 + 216 * c^2 * d

noncomputable def coeff2 (a b c d : ℝ) : ℝ :=
  - 6 * a^5 * c + 2 * a^4 * b^2 + 6 * a^4 * d + 38 * a^3 * b * c - 12 * a^2 * b^3 - 32 * a^2 * b * d - 25 * a^2 * c^2 - 54 * a * b^2 * c + 56 * a * c * d + 17 * b^4 + 24 * b^2 * d + 48 * b * c^2 - 112 * d^2

noncomputable def coeff3 (a b c d : ℝ) : ℝ :=
  - a^6 + 8 * a^4 * b + 8 * a^3 * c - 24 * a^2 * b^2 - 6 * a^2 * d - 30 * a * b * c + 28 * b^3 + 16 * b * d + 26 * c^2

noncomputable def coeff4 (a b c d : ℝ) : ℝ :=
  3 * a^4 - 16 * a^2 * b - 2 * a * c + 22 * b^2 + 8 * d

noncomputable def coeff5 (a b _c _d : ℝ) : ℝ :=
  - 3 * a^2 + 8 * b

noncomputable def coeff6 (_a _b _c _d : ℝ) : ℝ :=
  1

noncomputable def eval (a b c d t : ℝ) : ℝ :=
  coeff0 a b c d + t * (coeff1 a b c d + t * (coeff2 a b c d + t * (coeff3 a b c d + t * (coeff4 a b c d + t * (coeff5 a b c d + t * (coeff6 a b c d))))))

set_option maxHeartbeats 2000000 in
theorem eval_factor (s p e f : ℝ) :
    eval (s + e) (p + s*e + f) (s*f + p*e) (p*f) (s^2 - 4*p) = 0 := by
  unfold eval coeff0 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

theorem eval_of_roots {a b c d r t : ℝ} (hrt : r ≠ t)
    (hr : r^4 - a*r^3 + b*r^2 - c*r + d = 0)
    (ht : t^4 - a*t^3 + b*t^2 - c*t + d = 0) :
    eval a b c d ((r-t)^2) = 0 := by
  let e := a - (r+t)
  let f := b - r*t - (r+t)*e
  have ha : a = (r+t) + e := by dsimp [e]; ring
  have hb : b = r*t + (r+t)*e + f := by dsimp [f]; ring
  have hprod : (r-t) * (c - ((r+t)*f + (r*t)*e)) = 0 := by
    dsimp [f,e]
    linear_combination ht - hr
  have hc : c = (r+t)*f + (r*t)*e :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hrt))
  have hd : d = r*t*f := by
    dsimp [f,e] at hc ⊢
    linear_combination hr + r*hc
  have hgap : (r-t)^2 = (r+t)^2 - 4*(r*t) := by ring
  calc
    eval a b c d ((r-t)^2) =
        eval ((r+t)+e) (r*t+(r+t)*e+f) ((r+t)*f+(r*t)*e) (r*t*f)
          ((r+t)^2-4*(r*t)) := by
            rw [← ha, ← hb, ← hc, ← hd, ← hgap]
    _ = 0 := eval_factor _ _ _ _

end QuarticGap
end IntervalSpread
end

-- module QuarticGapShift
section
namespace IntervalSpread.QuarticGap

noncomputable def shift0 (a b c d S : ℝ) : ℝ :=
  coeff0 a b c d + coeff1 a b c d * S + coeff2 a b c d * S^2 + coeff3 a b c d * S^3 + coeff4 a b c d * S^4 + coeff5 a b c d * S^5 + coeff6 a b c d * S^6

noncomputable def shift1 (a b c d S : ℝ) : ℝ :=
  coeff1 a b c d + 2 * coeff2 a b c d * S + 3 * coeff3 a b c d * S^2 + 4 * coeff4 a b c d * S^3 + 5 * coeff5 a b c d * S^4 + 6 * coeff6 a b c d * S^5

noncomputable def shift2 (a b c d S : ℝ) : ℝ :=
  coeff2 a b c d + 3 * coeff3 a b c d * S + 6 * coeff4 a b c d * S^2 + 10 * coeff5 a b c d * S^3 + 15 * coeff6 a b c d * S^4

noncomputable def shift3 (a b c d S : ℝ) : ℝ :=
  coeff3 a b c d + 4 * coeff4 a b c d * S + 10 * coeff5 a b c d * S^2 + 20 * coeff6 a b c d * S^3

noncomputable def shift4 (a b c d S : ℝ) : ℝ :=
  coeff4 a b c d + 5 * coeff5 a b c d * S + 15 * coeff6 a b c d * S^2

noncomputable def shift5 (a b c d S : ℝ) : ℝ :=
  coeff5 a b c d + 6 * coeff6 a b c d * S

theorem eval_shift (a b c d S t : ℝ) :
    eval a b c d (S+t) =
      shift0 a b c d S + t * (shift1 a b c d S + t * (shift2 a b c d S + t * (shift3 a b c d S + t * (shift4 a b c d S + t * (shift5 a b c d S + t * (1)))))) := by
  unfold eval shift0 shift1 shift2 shift3 shift4 shift5 coeff6
  ring

theorem sq_sub_le_of_shift {a b c d S r u : ℝ}
    (hr : r^4 - a*r^3 + b*r^2 - c*r + d = 0)
    (hu : u^4 - a*u^3 + b*u^2 - c*u + d = 0)
    (hS : 0 ≤ S)
    (h0 : 0 ≤ shift0 a b c d S)
    (h1 : 0 ≤ shift1 a b c d S)
    (h2 : 0 ≤ shift2 a b c d S)
    (h3 : 0 ≤ shift3 a b c d S)
    (h4 : 0 ≤ shift4 a b c d S)
    (h5 : 0 ≤ shift5 a b c d S)
    : (r-u)^2 ≤ S := by
  by_contra! h
  have hru : r ≠ u := by rintro rfl; simp at h; linarith
  have ht : 0 < (r-u)^2 - S := sub_pos.mpr h
  have hz := eval_of_roots hru hr hu
  have he := eval_shift a b c d S ((r-u)^2-S)
  rw [show S + ((r-u)^2-S) = (r-u)^2 by ring, hz] at he
  apply (ne_of_lt ?_) he
  positivity

end IntervalSpread.QuarticGap
end

-- module FourFaceExtremes
section
namespace IntervalSpread.FourFace
open Matrix NLA.Statements.SP08 SP08
noncomputable section

/-- The two faces have a common pair of test coordinates: the isolated Y and
the leading X of whichever word contains that mass. -/
def faceMatrix (s : Bool) (x y z w b : ℝ) :=
  if s then fiveQuotient 0 y x z w b else fiveQuotient x y 0 z w b

theorem face_eval (s : Bool) {x y z w b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (l : ℝ) :
    (faceMatrix s x y z w b).charpoly.eval l = l^2 * quartic s x y z w b l := by
  cases s
  · exact pair_eval hx hy hz hw _
  · exact single_eval hx hy hz hw _

theorem face_extreme_roots (s : Bool) {x y z w b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hb : 0 < b) :
    let A := faceMatrix s x y z w b
    quartic s x y z w b (sInf (spectrum ℝ A)) = 0 ∧
      quartic s x y z w b (sSup (spectrum ℝ A)) = 0 := by
  let A := faceMatrix s x y z w b
  let l := sInf (spectrum ℝ A)
  let h := sSup (spectrum ℝ A)
  have hA : A.IsHermitian := by
    cases s <;> exact fiveQuotient_symm _ _ _ _ _ _
  obtain ⟨hl,hh⟩ := spectrum_extremes (by decide : 0 < 6) hA
  have product_zero (t : ℝ) (ht : t ∈ spectrum ℝ A) : t^2 * quartic s x y z w b t = 0 := by
    rw [← face_eval s hx hy hz hw, ← Polynomial.IsRoot.def]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp ht
  change quartic s x y z w b l = 0 ∧ quartic s x y z w b h = 0
  have root (t : ℝ) (ht : t ∈ spectrum ℝ A) (H : t ≠ 0 ∨ x=0 ∨ y=0) :
      quartic s x y z w b t = 0 := by
    by_cases ht0 : t = 0
    · rcases H with ne | h0 | h0
      · exact (ne ht0).elim
      · simp [quartic,c4,ht0,h0]
      · simp [quartic,c4,ht0,h0]
    · exact (mul_eq_zero.mp (product_zero t ht)).resolve_left (pow_ne_zero _ ht0)
  by_cases h0 : x=0
  · exact ⟨root _ hl (Or.inr (Or.inl h0)),root _ hh (Or.inr (Or.inl h0))⟩
  by_cases h1 : y=0
  · exact ⟨root _ hl (Or.inr (Or.inr h1)),root _ hh (Or.inr (Or.inr h1))⟩
  have xp := lt_of_le_of_ne hx (Ne.symm h0)
  have yp := lt_of_le_of_ne hy (Ne.symm h1)
  let v : Fin 6 → ℝ := ![if s then 0 else Real.sqrt y, -Real.sqrt x,
    if s then Real.sqrt y else 0, 0, 0, 0]
  let u : Fin 6 → ℝ := Pi.single 1 1
  have qv : quadratic A v = -b*x*y := by
    cases s <;> simp [A,faceMatrix,quadratic,v,fiveQuotient,fiveMask,fiveMassVector,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
      nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
        congrArg₂ (· * ·) (Real.sq_sqrt hx) (Real.sq_sqrt hy),
        congrArg (fun a : ℝ => b*a) (congrArg₂ (· * ·) (Real.sq_sqrt hx) (Real.sq_sqrt hy))]
  have qu : quadratic A u = y := by
    cases s <;> simp [A,faceMatrix,quadratic,u,fiveQuotient,fiveMask,fiveMassVector,←sq,Real.sq_sqrt hy]
  have nl : l ≠ 0 := by
    intro he
    have H := (rayleigh_bounds hA v).1
    change l * _ ≤ _ at H
    rw [he,zero_mul,qv] at H
    exact (not_le_of_gt (by nlinarith only [mul_pos (mul_pos hb xp) yp] : -b*x*y < 0)) H
  have nh : h ≠ 0 := by
    intro he
    have H := (rayleigh_bounds hA u).2
    change _ ≤ h * _ at H
    rw [he,zero_mul,qu] at H
    exact (not_le_of_gt yp) H
  exact ⟨root _ hl (Or.inl nl),root _ hh (Or.inl nh)⟩

/-- Nonnegative Taylor coefficients give a squared spread bound on either four-mass face,
including all zero-mass boundary cases. -/
theorem spread_sq_le_of_shift (s : Bool) {x y z w b S : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hb : 0 < b) (hS : 0 ≤ S)
    (h0 : 0 ≤ QuarticGap.shift0 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    (h1 : 0 ≤ QuarticGap.shift1 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    (h2 : 0 ≤ QuarticGap.shift2 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    (h3 : 0 ≤ QuarticGap.shift3 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    (h4 : 0 ≤ QuarticGap.shift4 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    (h5 : 0 ≤ QuarticGap.shift5 (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b) (c4 s x y z w b) S)
    : (spread (faceMatrix s x y z w b))^2 ≤ S := by
  obtain ⟨hl,hh⟩ := face_extreme_roots s hx hy hz hw hb
  exact QuarticGap.sq_sub_le_of_shift hh hl hS h0 h1 h2 h3 h4 h5

end
end IntervalSpread.FourFace
end

-- module FarChartExpression
section
namespace IntervalSpread.Certificate
open Expression

def farCoeff0 (a1 a2 a3 a4 : Expression) : Expression :=
  - 27 * a1^4 * a4^2 + 18 * a1^3 * a2 * a3 * a4 - 4 * a1^3 * a3^3 - 4 * a1^2 * a2^3 * a4 + a1^2 * a2^2 * a3^2 + 144 * a1^2 * a2 * a4^2 - 6 * a1^2 * a3^2 * a4 - 80 * a1 * a2^2 * a3 * a4 + 18 * a1 * a2 * a3^3 - 192 * a1 * a3 * a4^2 + 16 * a2^4 * a4 - 4 * a2^3 * a3^2 - 128 * a2^2 * a4^2 + 144 * a2 * a3^2 * a4 - 27 * a3^4 + 256 * a4^3

def farCoeff1 (a1 a2 a3 a4 : Expression) : Expression :=
  - 9 * a1^4 * a3^2 + 6 * a1^3 * a2^2 * a3 + 18 * a1^3 * a3 * a4 - a1^2 * a2^4 - 6 * a1^2 * a2^2 * a4 + 42 * a1^2 * a2 * a3^2 + 72 * a1^2 * a4^2 - 26 * a1 * a2^3 * a3 - 120 * a1 * a2 * a3 * a4 - 54 * a1 * a3^3 + 4 * a2^5 + 32 * a2^3 * a4 + 18 * a2^2 * a3^2 - 192 * a2 * a4^2 + 216 * a3^2 * a4

def farCoeff2 (a1 a2 a3 a4 : Expression) : Expression :=
  - 6 * a1^5 * a3 + 2 * a1^4 * a2^2 + 6 * a1^4 * a4 + 38 * a1^3 * a2 * a3 - 12 * a1^2 * a2^3 - 32 * a1^2 * a2 * a4 - 25 * a1^2 * a3^2 - 54 * a1 * a2^2 * a3 + 56 * a1 * a3 * a4 + 17 * a2^4 + 24 * a2^2 * a4 + 48 * a2 * a3^2 - 112 * a4^2

def farCoeff3 (a1 a2 a3 a4 : Expression) : Expression :=
  - a1^6 + 8 * a1^4 * a2 + 8 * a1^3 * a3 - 24 * a1^2 * a2^2 - 6 * a1^2 * a4 - 30 * a1 * a2 * a3 + 28 * a2^3 + 16 * a2 * a4 + 26 * a3^2

def farCoeff4 (a1 a2 a3 a4 : Expression) : Expression :=
  3 * a1^4 - 16 * a1^2 * a2 - 2 * a1 * a3 + 22 * a2^2 + 8 * a4

def farCoeff5 (a1 a2 _a3 _a4 : Expression) : Expression :=
  - 3 * a1^2 + 8 * a2

def farCoeff6 (_a1 _a2 _a3 _a4 : Expression) : Expression :=
  1

def farShift (a1 a2 a3 a4 S : Expression) (j : Nat) : Expression :=
  match j with
  | 0 => (farCoeff0 a1 a2 a3 a4) + (farCoeff1 a1 a2 a3 a4) * S^1 + (farCoeff2 a1 a2 a3 a4) * S^2 + (farCoeff3 a1 a2 a3 a4) * S^3 + (farCoeff4 a1 a2 a3 a4) * S^4 + (farCoeff5 a1 a2 a3 a4) * S^5 + (farCoeff6 a1 a2 a3 a4) * S^6
  | 1 => (farCoeff1 a1 a2 a3 a4) + 2 * (farCoeff2 a1 a2 a3 a4) * S^1 + 3 * (farCoeff3 a1 a2 a3 a4) * S^2 + 4 * (farCoeff4 a1 a2 a3 a4) * S^3 + 5 * (farCoeff5 a1 a2 a3 a4) * S^4 + 6 * (farCoeff6 a1 a2 a3 a4) * S^5
  | 2 => (farCoeff2 a1 a2 a3 a4) + 3 * (farCoeff3 a1 a2 a3 a4) * S^1 + 6 * (farCoeff4 a1 a2 a3 a4) * S^2 + 10 * (farCoeff5 a1 a2 a3 a4) * S^3 + 15 * (farCoeff6 a1 a2 a3 a4) * S^4
  | 3 => (farCoeff3 a1 a2 a3 a4) + 4 * (farCoeff4 a1 a2 a3 a4) * S^1 + 10 * (farCoeff5 a1 a2 a3 a4) * S^2 + 20 * (farCoeff6 a1 a2 a3 a4) * S^3
  | 4 => (farCoeff4 a1 a2 a3 a4) + 5 * (farCoeff5 a1 a2 a3 a4) * S^1 + 15 * (farCoeff6 a1 a2 a3 a4) * S^2
  | 5 => (farCoeff5 a1 a2 a3 a4) + 6 * (farCoeff6 a1 a2 a3 a4) * S^1
  | _ => 1

def farRaw (single edgeCap : Bool) (x y z w D delta : Expression) (j : Nat) : Expression :=
  let c := x+y+z+w
  let h := 4*D-c
  let unit := if edgeCap then D else 1
  let S := if edgeCap then 1600*c*D^5-101*h^2*c*D*delta^2 else 1600*c*D^3-101*h*c*delta^2
  let a1 := (20 : Expression)*unit^1*(- x * h + x * D + y * D + z * D - w * h + w * D)
  let a2 := (400 : Expression)*unit^2*(if single then - x * y * h * D - x * z * h * D - y * w * h * D - z * w * h^2 + z * w * h * D else - x * y * h * D - x * z * h * D + x * w * h^2 - 2 * x * w * h * D - y * w * h * D - z * w * h^2 + z * w * h * D)
  let a3 := (8000 : Expression)*unit^3*(if single then x * z * w * h^3 - x * z * w * h^2 * D - y * z * w * h^2 * D else x * y * w * h^2 * D + x * z * w * h^3 - 2 * x * z * w * h^2 * D - y * z * w * h^2 * D)
  let a4 := (160000 : Expression)*unit^4*(x * y * z * w * h^3 * D)
  farShift a1 a2 a3 a4 S j

end IntervalSpread.Certificate
end

-- module QuarticGapScale
section
namespace IntervalSpread.QuarticGap

theorem shift0_scale (m a b c d S : ℝ) :
    shift0 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^12 * shift0 a b c d S := by
  unfold shift0 coeff0 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

theorem shift1_scale (m a b c d S : ℝ) :
    shift1 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^10 * shift1 a b c d S := by
  unfold shift1 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

theorem shift2_scale (m a b c d S : ℝ) :
    shift2 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^8 * shift2 a b c d S := by
  unfold shift2 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

theorem shift3_scale (m a b c d S : ℝ) :
    shift3 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^6 * shift3 a b c d S := by
  unfold shift3 coeff3 coeff4 coeff5 coeff6
  ring

theorem shift4_scale (m a b c d S : ℝ) :
    shift4 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^4 * shift4 a b c d S := by
  unfold shift4 coeff4 coeff5 coeff6
  ring

theorem shift5_scale (m a b c d S : ℝ) :
    shift5 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^2 * shift5 a b c d S := by
  unfold shift5 coeff5 coeff6
  ring

end IntervalSpread.QuarticGap
end

-- module FarChartScale
section
namespace IntervalSpread.Certificate
open Expression
noncomputable section

def farA1 (_single : Bool) (x y z w h D : ℝ) : ℝ :=
  - x * h + x * D + y * D + z * D - w * h + w * D

def farA2 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  if single then - x * y * h * D - x * z * h * D - y * w * h * D - z * w * h^2 + z * w * h * D else - x * y * h * D - x * z * h * D + x * w * h^2 - 2 * x * w * h * D - y * w * h * D - z * w * h^2 + z * w * h * D

def farA3 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  if single then x * z * w * h^3 - x * z * w * h^2 * D - y * z * w * h^2 * D else x * y * w * h^2 * D + x * z * w * h^3 - 2 * x * z * w * h^2 * D - y * z * w * h^2 * D

def farA4 (_single : Bool) (x y z w h D : ℝ) : ℝ :=
  x * y * z * w * h^3 * D

def farS (edge : Bool) (c h D δ : ℝ) : ℝ :=
  if edge then 1600*c*D^5-101*h^2*c*D*δ^2 else 1600*c*D^3-101*h*c*δ^2

end
end IntervalSpread.Certificate
end

-- module FarChartEval
section
namespace IntervalSpread.Certificate
open Expression
noncomputable section

@[local simp] private theorem farLit1 (v : Fin 4 → ℝ) : (1:Expression).value v = (1:ℝ) := by
  change ((1 : ℕ) : ℝ) = (1 : ℝ)
  norm_num
@[local simp] private theorem farLit2 (v : Fin 4 → ℝ) : (2:Expression).value v = (2:ℝ) := by
  change ((2 : ℕ) : ℝ) = (2 : ℝ)
  norm_num
@[local simp] private theorem farLit3 (v : Fin 4 → ℝ) : (3:Expression).value v = (3:ℝ) := by
  change ((3 : ℕ) : ℝ) = (3 : ℝ)
  norm_num
@[local simp] private theorem farLit4 (v : Fin 4 → ℝ) : (4:Expression).value v = (4:ℝ) := by
  change ((4 : ℕ) : ℝ) = (4 : ℝ)
  norm_num
@[local simp] private theorem farLit5 (v : Fin 4 → ℝ) : (5:Expression).value v = (5:ℝ) := by
  change ((5 : ℕ) : ℝ) = (5 : ℝ)
  norm_num
@[local simp] private theorem farLit6 (v : Fin 4 → ℝ) : (6:Expression).value v = (6:ℝ) := by
  change ((6 : ℕ) : ℝ) = (6 : ℝ)
  norm_num
@[local simp] private theorem farLit8 (v : Fin 4 → ℝ) : (8:Expression).value v = (8:ℝ) := by
  change ((8 : ℕ) : ℝ) = (8 : ℝ)
  norm_num
@[local simp] private theorem farLit9 (v : Fin 4 → ℝ) : (9:Expression).value v = (9:ℝ) := by
  change ((9 : ℕ) : ℝ) = (9 : ℝ)
  norm_num
@[local simp] private theorem farLit10 (v : Fin 4 → ℝ) : (10:Expression).value v = (10:ℝ) := by
  change ((10 : ℕ) : ℝ) = (10 : ℝ)
  norm_num
@[local simp] private theorem farLit12 (v : Fin 4 → ℝ) : (12:Expression).value v = (12:ℝ) := by
  change ((12 : ℕ) : ℝ) = (12 : ℝ)
  norm_num
@[local simp] private theorem farLit15 (v : Fin 4 → ℝ) : (15:Expression).value v = (15:ℝ) := by
  change ((15 : ℕ) : ℝ) = (15 : ℝ)
  norm_num
@[local simp] private theorem farLit16 (v : Fin 4 → ℝ) : (16:Expression).value v = (16:ℝ) := by
  change ((16 : ℕ) : ℝ) = (16 : ℝ)
  norm_num
@[local simp] private theorem farLit17 (v : Fin 4 → ℝ) : (17:Expression).value v = (17:ℝ) := by
  change ((17 : ℕ) : ℝ) = (17 : ℝ)
  norm_num
@[local simp] private theorem farLit18 (v : Fin 4 → ℝ) : (18:Expression).value v = (18:ℝ) := by
  change ((18 : ℕ) : ℝ) = (18 : ℝ)
  norm_num
@[local simp] private theorem farLit20 (v : Fin 4 → ℝ) : (20:Expression).value v = (20:ℝ) := by
  change ((20 : ℕ) : ℝ) = (20 : ℝ)
  norm_num
@[local simp] private theorem farLit22 (v : Fin 4 → ℝ) : (22:Expression).value v = (22:ℝ) := by
  change ((22 : ℕ) : ℝ) = (22 : ℝ)
  norm_num
@[local simp] private theorem farLit24 (v : Fin 4 → ℝ) : (24:Expression).value v = (24:ℝ) := by
  change ((24 : ℕ) : ℝ) = (24 : ℝ)
  norm_num
@[local simp] private theorem farLit25 (v : Fin 4 → ℝ) : (25:Expression).value v = (25:ℝ) := by
  change ((25 : ℕ) : ℝ) = (25 : ℝ)
  norm_num
@[local simp] private theorem farLit26 (v : Fin 4 → ℝ) : (26:Expression).value v = (26:ℝ) := by
  change ((26 : ℕ) : ℝ) = (26 : ℝ)
  norm_num
@[local simp] private theorem farLit27 (v : Fin 4 → ℝ) : (27:Expression).value v = (27:ℝ) := by
  change ((27 : ℕ) : ℝ) = (27 : ℝ)
  norm_num
@[local simp] private theorem farLit28 (v : Fin 4 → ℝ) : (28:Expression).value v = (28:ℝ) := by
  change ((28 : ℕ) : ℝ) = (28 : ℝ)
  norm_num
@[local simp] private theorem farLit30 (v : Fin 4 → ℝ) : (30:Expression).value v = (30:ℝ) := by
  change ((30 : ℕ) : ℝ) = (30 : ℝ)
  norm_num
@[local simp] private theorem farLit32 (v : Fin 4 → ℝ) : (32:Expression).value v = (32:ℝ) := by
  change ((32 : ℕ) : ℝ) = (32 : ℝ)
  norm_num
@[local simp] private theorem farLit38 (v : Fin 4 → ℝ) : (38:Expression).value v = (38:ℝ) := by
  change ((38 : ℕ) : ℝ) = (38 : ℝ)
  norm_num
@[local simp] private theorem farLit42 (v : Fin 4 → ℝ) : (42:Expression).value v = (42:ℝ) := by
  change ((42 : ℕ) : ℝ) = (42 : ℝ)
  norm_num
@[local simp] private theorem farLit48 (v : Fin 4 → ℝ) : (48:Expression).value v = (48:ℝ) := by
  change ((48 : ℕ) : ℝ) = (48 : ℝ)
  norm_num
@[local simp] private theorem farLit54 (v : Fin 4 → ℝ) : (54:Expression).value v = (54:ℝ) := by
  change ((54 : ℕ) : ℝ) = (54 : ℝ)
  norm_num
@[local simp] private theorem farLit56 (v : Fin 4 → ℝ) : (56:Expression).value v = (56:ℝ) := by
  change ((56 : ℕ) : ℝ) = (56 : ℝ)
  norm_num
@[local simp] private theorem farLit72 (v : Fin 4 → ℝ) : (72:Expression).value v = (72:ℝ) := by
  change ((72 : ℕ) : ℝ) = (72 : ℝ)
  norm_num
@[local simp] private theorem farLit80 (v : Fin 4 → ℝ) : (80:Expression).value v = (80:ℝ) := by
  change ((80 : ℕ) : ℝ) = (80 : ℝ)
  norm_num
@[local simp] private theorem farLit101 (v : Fin 4 → ℝ) : (101:Expression).value v = (101:ℝ) := by
  change ((101 : ℕ) : ℝ) = (101 : ℝ)
  norm_num
@[local simp] private theorem farLit112 (v : Fin 4 → ℝ) : (112:Expression).value v = (112:ℝ) := by
  change ((112 : ℕ) : ℝ) = (112 : ℝ)
  norm_num
@[local simp] private theorem farLit120 (v : Fin 4 → ℝ) : (120:Expression).value v = (120:ℝ) := by
  change ((120 : ℕ) : ℝ) = (120 : ℝ)
  norm_num
@[local simp] private theorem farLit128 (v : Fin 4 → ℝ) : (128:Expression).value v = (128:ℝ) := by
  change ((128 : ℕ) : ℝ) = (128 : ℝ)
  norm_num
@[local simp] private theorem farLit144 (v : Fin 4 → ℝ) : (144:Expression).value v = (144:ℝ) := by
  change ((144 : ℕ) : ℝ) = (144 : ℝ)
  norm_num
@[local simp] private theorem farLit192 (v : Fin 4 → ℝ) : (192:Expression).value v = (192:ℝ) := by
  change ((192 : ℕ) : ℝ) = (192 : ℝ)
  norm_num
@[local simp] private theorem farLit216 (v : Fin 4 → ℝ) : (216:Expression).value v = (216:ℝ) := by
  change ((216 : ℕ) : ℝ) = (216 : ℝ)
  norm_num
@[local simp] private theorem farLit256 (v : Fin 4 → ℝ) : (256:Expression).value v = (256:ℝ) := by
  change ((256 : ℕ) : ℝ) = (256 : ℝ)
  norm_num
@[local simp] private theorem farLit400 (v : Fin 4 → ℝ) : (400:Expression).value v = (400:ℝ) := by
  change ((400 : ℕ) : ℝ) = (400 : ℝ)
  norm_num
@[local simp] private theorem farLit1600 (v : Fin 4 → ℝ) : (1600:Expression).value v = (1600:ℝ) := by
  change ((1600 : ℕ) : ℝ) = (1600 : ℝ)
  norm_num
@[local simp] private theorem farLit8000 (v : Fin 4 → ℝ) : (8000:Expression).value v = (8000:ℝ) := by
  change ((8000 : ℕ) : ℝ) = (8000 : ℝ)
  norm_num
@[local simp] private theorem farLit160000 (v : Fin 4 → ℝ) : (160000:Expression).value v = (160000:ℝ) := by
  change ((160000 : ℕ) : ℝ) = (160000 : ℝ)
  norm_num

def farShiftValue (a b c d S : ℝ) (j : Nat) : ℝ :=
  match j with
  | 0 => QuarticGap.shift0 a b c d S
  | 1 => QuarticGap.shift1 a b c d S
  | 2 => QuarticGap.shift2 a b c d S
  | 3 => QuarticGap.shift3 a b c d S
  | 4 => QuarticGap.shift4 a b c d S
  | 5 => QuarticGap.shift5 a b c d S
  | _ => 1

@[simp] theorem farCoeff0_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff0 a b c d).value v = QuarticGap.coeff0 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff0,QuarticGap.coeff0]

@[simp] theorem farCoeff1_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff1 a b c d).value v = QuarticGap.coeff1 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff1,QuarticGap.coeff1]

@[simp] theorem farCoeff2_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff2 a b c d).value v = QuarticGap.coeff2 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff2,QuarticGap.coeff2]

@[simp] theorem farCoeff3_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff3 a b c d).value v = QuarticGap.coeff3 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff3,QuarticGap.coeff3]

@[simp] theorem farCoeff4_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff4 a b c d).value v = QuarticGap.coeff4 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff4,QuarticGap.coeff4]

@[simp] theorem farCoeff5_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff5 a b c d).value v = QuarticGap.coeff5 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff5,QuarticGap.coeff5]

@[simp] theorem farCoeff6_value (v : Fin 4 → ℝ) (a b c d : Expression) :
    (farCoeff6 a b c d).value v = QuarticGap.coeff6 (a.value v) (b.value v) (c.value v) (d.value v) := by
  simp [farCoeff6,QuarticGap.coeff6]

theorem farShift_value (v : Fin 4 → ℝ) (a b c d S : Expression) (j : Nat) :
    (farShift a b c d S j).value v =
      farShiftValue (a.value v) (b.value v) (c.value v) (d.value v) (S.value v) j := by
  match j with
  | 0 => simp [farShift,farShiftValue,QuarticGap.shift0]
  | 1 => simp [farShift,farShiftValue,QuarticGap.shift1]
  | 2 => simp [farShift,farShiftValue,QuarticGap.shift2]
  | 3 => simp [farShift,farShiftValue,QuarticGap.shift3]
  | 4 => simp [farShift,farShiftValue,QuarticGap.shift4]
  | 5 => simp [farShift,farShiftValue,QuarticGap.shift5]
  | _+6 => simp [farShift,farShiftValue]

theorem farRaw_value (v : Fin 4 → ℝ) (single edge : Bool)
    (x y z w D δ : Expression) (j : Nat) :
    let c := x.value v+y.value v+z.value v+w.value v
    let h := 4*D.value v-c
    let u := if edge then D.value v else 1
    (farRaw single edge x y z w D δ j).value v =
      farShiftValue
        (20*u^1*farA1 single (x.value v) (y.value v) (z.value v) (w.value v) h (D.value v))
        (400*u^2*farA2 single (x.value v) (y.value v) (z.value v) (w.value v) h (D.value v))
        (8000*u^3*farA3 single (x.value v) (y.value v) (z.value v) (w.value v) h (D.value v))
        (160000*u^4*farA4 single (x.value v) (y.value v) (z.value v) (w.value v) h (D.value v))
        (farS edge c h (D.value v) (δ.value v)) j := by
  cases single <;> cases edge <;>
    simp [farRaw,farShift_value,farA1,farA2,farA3,farA4,farS]

end
end IntervalSpread.Certificate
end

-- module FarChartNormalize
section
namespace IntervalSpread.Certificate
open Expression FourFace
noncomputable section

theorem farShiftValue_scale (m a b c d S : ℝ) (j : Fin 6) :
    farShiftValue (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) j =
      m^(12-2*(j:ℕ))*farShiftValue a b c d S j := by
  fin_cases j
  · exact QuarticGap.shift0_scale m a b c d S
  · exact QuarticGap.shift1_scale m a b c d S
  · exact QuarticGap.shift2_scale m a b c d S
  · exact QuarticGap.shift3_scale m a b c d S
  · exact QuarticGap.shift4_scale m a b c d S
  · exact QuarticGap.shift5_scale m a b c d S

end
end IntervalSpread.Certificate
end

-- module FarLevelPositive
section
namespace IntervalSpread.WordFlow

theorem faceLevel_nonneg {M b D : ℝ} (hb : 0 < b) (hB : b < 7/50)
    (hD : D ≤ M^2) : 0 ≤ faceLevel M b D := by
  have hc : 0 < 4-b := by linarith
  have hp : 0 ≤ (101/400:ℝ)*b*(4-b) := by positivity
  have hq : (101/400:ℝ)*b*(4-b) ≤ 1 := by
    nlinarith only [hB, sq_nonneg b]
  have hpen : (101/400:ℝ)*b*(4-b)*D ≤ M^2 := calc
    _ ≤ (101/400:ℝ)*b*(4-b)*M^2 := mul_le_mul_of_nonneg_left hD hp
    _ ≤ 1*M^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg M)
    _ = _ := one_mul _
  have hbase : M^2 ≤ 4*M^2/(4-b) := (le_div_iff₀ hc).2 (by
    nlinarith only [mul_nonneg (sq_nonneg M) hb.le])
  exact sub_nonneg.mpr (hpen.trans hbase)

end IntervalSpread.WordFlow
end

-- module FarMassSigns
section
namespace IntervalSpread.FourFace
open Certificate WordFlow
noncomputable section

def ShiftSigns (s : Bool) (x y z w b S : ℝ) : Prop :=
  ∀ j : Fin 6, 0 ≤ farShiftValue (c1 s x y z w b) (c2 s x y z w b)
    (c3 s x y z w b) (c4 s x y z w b) S j

theorem spread_sq_of_signs (s : Bool) {x y z w b S : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (hb : 0<b) (hS : 0≤S)
    (signs : ShiftSigns s x y z w b S) :
    (NLA.Statements.SP08.spread (faceMatrix s x y z w b))^2 ≤ S :=
  spread_sq_le_of_shift s hx hy hz hw hb hS (signs 0) (signs 1) (signs 2)
    (signs 3) (signs 4) (signs 5)

theorem c1_mass_scale (s : Bool) (q x y z w b : ℝ) :
    c1 s (q*x) (q*y) (q*z) (q*w) b = q*c1 s x y z w b := by
  cases s <;> simp [c1] <;> ring

theorem c2_mass_scale (s : Bool) (q x y z w b : ℝ) :
    c2 s (q*x) (q*y) (q*z) (q*w) b = q^2*c2 s x y z w b := by
  cases s <;> simp [c2] <;> ring

theorem c3_mass_scale (s : Bool) (q x y z w b : ℝ) :
    c3 s (q*x) (q*y) (q*z) (q*w) b = q^3*c3 s x y z w b := by
  cases s <;> simp [c3] <;> ring

theorem c4_mass_scale (s : Bool) (q x y z w b : ℝ) :
    c4 s (q*x) (q*y) (q*z) (q*w) b = q^4*c4 s x y z w b := by
  cases s <;> simp [c4] <;> ring

theorem faceLevel_scale (q M b D : ℝ) :
    faceLevel (q*M) b (q^2*D) = q^2*faceLevel M b D := by
  unfold faceLevel
  ring

end
end IntervalSpread.FourFace
end

-- module FarNormalizedBounds
section
namespace IntervalSpread.FourFace
open Certificate WordFlow NLA.Statements.SP08
noncomputable section

inductive FarFamily where
  | single | margin | edge | cap

namespace FarFamily

def singleFace : FarFamily → Bool
  | .single => true
  | _ => false

def applies : FarFamily → ℝ → ℝ → ℝ → ℝ → Prop
  | .edge, M,x,z,w => M/10≤x ∧ z≤M/21 ∧ w≤M/10
  | .cap, M,x,z,w => M/10≤x ∧ z≤M/21 ∧ M/10≤w
  | _,_,_,_,_ => True

def deficit : FarFamily → ℝ → ℝ → ℝ → ℝ → ℝ
  | .single, M,_b,z,w => (min z (min w (M/57)))^2
  | .margin, M,_b,z,w => (min z (min w (M/21)))^2
  | .edge, M,_b,_z,w => (min w (M/21))^2
  | .cap, M,b,_z,_w => b*(M/21)^2

private theorem min_scale {q : ℝ} (hq : 0≤q) (x y : ℝ) :
    min (q*x) (q*y) = q*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hq)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hq)]

theorem deficit_scale (f : FarFamily) {q : ℝ} (hq : 0≤q) (M b z w : ℝ) :
    f.deficit (q*M) b (q*z) (q*w) = q^2*f.deficit M b z w := by
  cases f <;> simp only [deficit,mul_div_assoc,min_scale hq] <;> ring

theorem applies_scale (f : FarFamily) {q M x z w : ℝ} (hq : 0≤q)
    (h : f.applies M x z w) : f.applies (q*M) (q*x) (q*z) (q*w) := by
  cases f <;> simp only [applies,mul_div_assoc] at h ⊢
  all_goals first | trivial | exact ⟨mul_le_mul_of_nonneg_left h.1 hq,
    mul_le_mul_of_nonneg_left h.2.1 hq,mul_le_mul_of_nonneg_left h.2.2 hq⟩

theorem deficit_le (f : FarFamily) {M b z w : ℝ} (hM : 0≤M) (hb : b≤1)
    (hz : 0≤z) (hw : 0≤w) : f.deficit M b z w ≤ M^2 := by
  have short (a c : ℝ) (ha : 0≤a) (hc : a≤M) (h : c≤a) (h0 : 0≤c) : c^2≤M^2 :=
    pow_le_pow_left₀ h0 (h.trans hc) 2
  cases f with
  | single =>
    exact short (M/57) _ (by positivity) (by linarith)
      ((min_le_right _ _).trans (min_le_right _ _)) (le_min hz (le_min hw (by positivity)))
  | margin =>
    exact short (M/21) _ (by positivity) (by linarith)
      ((min_le_right _ _).trans (min_le_right _ _)) (le_min hz (le_min hw (by positivity)))
  | edge =>
    exact short (M/21) _ (by positivity) (by linarith) (min_le_right _ _) (le_min hw (by positivity))
  | cap =>
    calc
      b*(M/21)^2 ≤ 1*(M/21)^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ ≤ M^2 := by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end FarFamily

def NormalizedFarSigns (b : ℝ) : Prop :=
  ∀ (f : FarFamily) (x y z w : ℝ), 0≤x → 0≤y → 0≤z → 0≤w → x+y+z+w=4-b →
    f.applies (4-b) x z w → ShiftSigns f.singleFace x y z w b
      (faceLevel (4-b) b (f.deficit (4-b) b z w))

private theorem signs_descend (s : Bool) {q x y z w b S : ℝ} (hq : 0<q)
    (up : ShiftSigns s (q*x) (q*y) (q*z) (q*w) b (q^2*S)) : ShiftSigns s x y z w b S := by
  intro j
  have H := up j
  rw [c1_mass_scale,c2_mass_scale,c3_mass_scale,c4_mass_scale,farShiftValue_scale] at H
  exact nonneg_of_mul_nonneg_right H (pow_pos hq _)

theorem normalized_signs_bound {b : ℝ} (hb : 0<b) (hB : b<7/50) (H : NormalizedFarSigns b)
    (f : FarFamily) {M x y z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+z+w=M) (app : f.applies M x z w) :
    (spread (faceMatrix f.singleFace x y z w b))^2 ≤ faceLevel M b (f.deficit M b z w) := by
  have hM : 0≤M := by linarith
  apply spread_sq_of_signs _ hx hy hz hw hb (faceLevel_nonneg hb hB (f.deficit_le hM (by linarith) hz hw))
  rcases eq_or_lt_of_le hM with zero|pos
  · have ex : x=0 := by linarith
    have ey : y=0 := by linarith
    have ez : z=0 := by linarith
    have ew : w=0 := by linarith
    subst x; subst y; subst z; subst w; subst M
    intro j
    cases f <;> fin_cases j <;>
      norm_num [FarFamily.singleFace,FarFamily.deficit,faceLevel,farShiftValue,c1,c2,c3,c4,
        QuarticGap.shift0,QuarticGap.shift1,QuarticGap.shift2,QuarticGap.shift3,
        QuarticGap.shift4,QuarticGap.shift5,QuarticGap.coeff0,QuarticGap.coeff1,
        QuarticGap.coeff2,QuarticGap.coeff3,QuarticGap.coeff4,QuarticGap.coeff5,QuarticGap.coeff6]
  · let q := (4-b)/M
    have qp : 0<q := div_pos (by linarith) pos
    have qm : q*M=4-b := div_mul_cancel₀ _ pos.ne'
    have hmass : q*x+q*y+q*z+q*w=4-b := by rw [←qm,←mass]; ring
    have h := H f _ _ _ _ (mul_nonneg qp.le hx) (mul_nonneg qp.le hy)
      (mul_nonneg qp.le hz) (mul_nonneg qp.le hw) hmass (qm ▸ f.applies_scale qp.le app)
    apply signs_descend _ qp
    simpa only [←qm,f.deficit_scale qp.le,faceLevel_scale] using h

theorem far_faces_of_normalized {b : ℝ} (hb : 0<b) (hB : b<7/50) (H : NormalizedFarSigns b) :
    FarFaceBounds b := by
  intro x y z w M hx hy hz hw mass
  have bound (f : FarFamily) := normalized_signs_bound hb hB H f hx hy hz hw mass
  exact ⟨bound .single trivial,bound .margin trivial,
    fun h₁ h₂ h₃ => bound .edge ⟨h₁,h₂,h₃⟩,fun h₁ h₂ h₃ => bound .cap ⟨h₁,h₂,h₃⟩⟩

end
end IntervalSpread.FourFace
end

-- module FarFamilyCover
section
namespace IntervalSpread.FourFace.FarFamily
open Certificate
noncomputable section

def catalogue : FarFamily → Array (MassData ChartRow)
  | .single => FarCoverSingle.charts
  | .margin => FarCoverMargin.charts
  | .edge => FarCoverEdge.smallCharts
  | .cap => FarCoverEdge.capCharts

def radius : FarFamily → ℝ → ℝ → ℝ → ℝ
  | .single,M,z,w => min z (min w (M/57))
  | .margin,M,z,w => min z (min w (M/21))
  | .edge,M,_,w => min w (M/21)
  | .cap,M,_,_ => M/21

def extraFactor : FarFamily → Bool
  | .cap => true
  | _ => false

theorem deficit_eq (f : FarFamily) (M b z w : ℝ) :
    f.deficit M b z w = (f.radius M z w)^2 * (if f.extraFactor then b else 1) := by
  cases f <;> first | exact (mul_one _).symm | exact mul_comm _ _

private theorem select_min {P : ℝ → Prop} (x y z : ℝ)
    (a : x≤y → x≤z → P x) (b : y≤x → y≤z → P y) (c : z≤x → z≤y → P z) :
    P (min x (min y z)) := by
  rcases le_total y z with hy|hz
  · rw [min_eq_left hy]
    rcases le_total x y with h|h
    · simpa only [min_eq_left h] using a h (h.trans hy)
    · simpa only [min_eq_right h] using b h hy
  · rw [min_eq_right hz]
    rcases le_total x z with h|h
    · simpa only [min_eq_left h] using a (h.trans hz) h
    · simpa only [min_eq_right h] using c h hz

theorem represents_radius (f : FarFamily) {x y z w c : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=c)
    (low : 193/50≤c) (high : c≤4) (guard : f.applies c x z w) :
    Represents f.catalogue ⟨x,y,z,w,1,f.radius c z w⟩ := by
  cases f with
  | single =>
    exact select_min (P:=fun δ => Represents FarCoverSingle.charts ⟨x,y,z,w,1,δ⟩) z w (c/57)
      (single_cover_0 hx hy hz hw mass low high) (single_cover_1 hx hy hz hw mass low high)
      (single_cover_2 hx hy hz hw mass low high)
  | margin =>
    exact select_min (P:=fun δ => Represents FarCoverMargin.charts ⟨x,y,z,w,1,δ⟩) z w (c/21)
      (margin_cover_0 hx hy hz hw mass low high) (margin_cover_1 hx hy hz hw mass low high)
      (margin_cover_2 hx hy hz hw mass low high)
  | edge =>
    rcases guard with ⟨a,b,d⟩
    rcases le_total w (c/21) with e|e
    · simpa only [radius,catalogue,min_eq_left e] using
        restricted_edge_cover_0 hx hy hz hw mass low high a b e
    · simpa only [radius,catalogue,min_eq_right e] using
        restricted_edge_cover_1 hx hy hz hw mass low high a b e d
  | cap => exact restricted_edge_cover_2 hx hy hz hw mass low high guard.1 guard.2.1 guard.2.2

end
end IntervalSpread.FourFace.FarFamily
end

-- module FarChartIndex
section
namespace IntervalSpread.Certificate
open FourFace

def defaultChart : MassData ChartRow :=
  let zero : ChartRow := ⟨0,0,0,0,0⟩
  ⟨zero,zero,zero,zero,zero,zero⟩

def catalogueLookup : FarFamily → ChartLookup (MassData ChartRow)
  | .single => FarCoverSingle.chartsIndex
  | .margin => FarCoverMargin.chartsIndex
  | .edge => FarCoverEdge.smallIndex
  | .cap => FarCoverEdge.capIndex

theorem catalogueLookup_correct (f : FarFamily) (i : ℕ) :
    (catalogueLookup f).get i=f.catalogue[i]? := by
  have ok : (catalogueLookup f).valid=true := by
    cases f with
    | single => exact FarCoverSingle.chartsIndex_valid
    | margin => exact FarCoverMargin.chartsIndex_valid
    | edge => exact FarCoverEdge.smallIndex_valid
    | cap => exact FarCoverEdge.capIndex_valid
  have eq : (catalogueLookup f).rows=f.catalogue := by
    cases f with
    | single => exact FarCoverSingle.chartsIndex_rows
    | margin => exact FarCoverMargin.chartsIndex_rows
    | edge => exact FarCoverEdge.smallIndex_rows
    | cap => exact FarCoverEdge.capIndex_rows
  rw [← eq]
  exact ((catalogueLookup f).correct ok).2 i

def chartAt (f : FarFamily) (i : ℕ) : MassData ChartRow :=
  ((catalogueLookup f).get i).getD defaultChart

theorem chartAt_get (f : FarFamily) (i : ℕ) :
    chartAt f i=(f.catalogue[i]?).getD defaultChart := by
  rw [chartAt,catalogueLookup_correct]

end IntervalSpread.Certificate
end

-- module FarConeValue
section
namespace IntervalSpread.Certificate
open Expression FourFace WordFlow
noncomputable section

/-- The six columns in a far chart encode x,y,z,w,the homogenizing denominator,δ. -/
def farReal (s edge : Bool) (x y z w D δ : ℝ) (j : Fin 6) : ℝ :=
  let c := x+y+z+w
  let h := 4*D-c
  let u := if edge then D else 1
  farShiftValue
    (20*u^1*farA1 s x y z w h D)
    (400*u^2*farA2 s x y z w h D)
    (8000*u^3*farA3 s x y z w h D)
    (160000*u^4*farA4 s x y z w h D)
    (farS edge c h D δ) j

def farRowExpr (s edge : Bool) (r : MassData ChartRow) (j : Fin 6) : Expression :=
  let m := r.map (ChartRow.affine Expression.variableAt)
  farRaw s edge m.x m.y m.p m.z m.w m.gap j

theorem farRowExpr_value (s edge : Bool) (r : MassData ChartRow) (v : Fin 4 → ℝ) (j : Fin 6) :
    let m := r.map (ChartRow.atPoint v)
    (farRowExpr s edge r j).value v = farReal s edge m.x m.y m.p m.z m.w m.gap j := by
  simp only [farRowExpr,MassData.map,farReal,farRaw_value,row_value]

theorem farReal_one (s edge : Bool) (x y z w δ b : ℝ) (mass : x+y+z+w=4-b)
    (j : Fin 6) : farReal s edge x y z w 1 δ j =
      (20:ℝ)^(12-2*(j:ℕ))*farShiftValue (c1 s x y z w b) (c2 s x y z w b)
        (c3 s x y z w b) (c4 s x y z w b)
        (4*(4-b)-(101/400)*b*(4-b)*δ^2*(if edge then b else 1)) j := by
  unfold farReal
  rw [mass,←farShiftValue_scale]
  cases edge <;> cases s <;>
    simp [farA1,farA2,farA3,farA4,farS,c1,c2,c3,c4] <;> ring

theorem farReal_hom (s edge : Bool) (q x y z w D δ : ℝ) (j : Fin 6) :
    farReal s edge (q*x) (q*y) (q*z) (q*w) (q*D) (q*δ) j =
      (if edge then q^3 else q^2)^(12-2*(j:ℕ))*farReal s edge x y z w D δ j := by
  unfold farReal
  rw [←farShiftValue_scale]
  cases s <;> cases edge <;>
    simp [farA1,farA2,farA3,farA4,farS] <;> ring

end
end IntervalSpread.Certificate
end

-- module FarConeContinuous
section
namespace IntervalSpread.Certificate
open FourFace
noncomputable section

@[fun_prop] private theorem contGapCoeff0 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff0 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff0
  fun_prop

@[fun_prop] private theorem contGapCoeff1 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff1 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff1
  fun_prop

@[fun_prop] private theorem contGapCoeff2 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff2 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff2
  fun_prop

@[fun_prop] private theorem contGapCoeff3 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff3 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff3
  fun_prop

@[fun_prop] private theorem contGapCoeff4 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff4 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff4
  fun_prop

@[fun_prop] private theorem contGapCoeff5 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (_hc : Continuous c) (_hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff5 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff5
  fun_prop

@[fun_prop] private theorem contGapCoeff6 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (_ha : Continuous a) (_hb : Continuous b) (_hc : Continuous c) (_hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff6 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff6
  fun_prop

@[fun_prop] theorem contFarShift {T : Type*} [TopologicalSpace T]
    (a b c d S : T → ℝ) (j : Fin 6) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hS : Continuous S) :
    Continuous (fun t => farShiftValue (a t) (b t) (c t) (d t) (S t) j) := by
  fin_cases j <;> simp only [farShiftValue,QuarticGap.shift0,QuarticGap.shift1,
    QuarticGap.shift2,QuarticGap.shift3,QuarticGap.shift4,QuarticGap.shift5] <;> fun_prop

theorem contFarReal {T : Type*} [TopologicalSpace T] (s edge : Bool)
    (x y z w D δ : T → ℝ) (j : Fin 6)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (hw : Continuous w)
    (hD : Continuous D) (hδ : Continuous δ) :
    Continuous (fun t => farReal s edge (x t) (y t) (z t) (w t) (D t) (δ t) j) := by
  cases s <;> cases edge <;> simp only [farReal,farA1,farA2,farA3,farA4,farS,
    Bool.false_eq_true,ite_false,ite_true] <;> apply contFarShift <;> fun_prop

end
end IntervalSpread.Certificate
end

-- module FarFifthShift
section
namespace IntervalSpread.FourFace
open WordFlow
noncomputable section

theorem faceLevel_ge_mass_sq {M b D : ℝ} (hb : 0<b) (hB : b<1)
    (hD : D≤(M/21)^2) : M^2 ≤ faceLevel M b D := by
  have hc : 0<4-b := by linarith
  have hc4 : (4-b)^2 ≤ 16 := by
    have h : (4-b)^2 ≤ (4:ℝ)^2 := pow_le_pow_left₀ hc.le (by linarith) 2
    norm_num at h ⊢; exact h
  have hprod : (4-b)^2*D ≤ 16*(M/21)^2 :=
    (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc4 (sq_nonneg _))
  have hp : 0≤b*(M^2-(101/400)*(4-b)^2*D) :=
    mul_nonneg hb.le (by nlinarith only [hprod,sq_nonneg M])
  unfold faceLevel
  rw [le_sub_iff_add_le,le_div_iff₀ hc]
  nlinarith only [hp]

theorem shift5_face_nonneg (s : Bool) {x y z w M b S : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=M)
    (hb : 0<b) (hB : b<7/50) (hS : M^2≤S) :
    0 ≤ QuarticGap.shift5 (c1 s x y z w b) (c2 s x y z w b)
      (c3 s x y z w b) (c4 s x y z w b) S := by
  have h1 : 0≤1-b := by linarith
  have eq1 : c1 s x y z w b = (1-b)*(x+w)+y+z := by cases s <;> simp [c1] <;> ring
  have lo : 0 ≤ c1 s x y z w b := by rw [eq1]; positivity
  have hi : c1 s x y z w b ≤ M := by
    rw [eq1,←mass]; nlinarith only [mul_nonneg hb.le (add_nonneg hx hw)]
  have sq := pow_le_pow_left₀ lo hi 2
  have decomposition : c2 s x y z w b + b*M^2 =
      b*(x^2+y^2+z^2+w^2+x*y+x*z+y*w+2*y*z+2*z*w) +
      b*(1-b)*z*w + (if s then 2*b*x*w else b^2*x*w) := by
    rw [←mass]; cases s <;> simp [c2] <;> ring
  have h2 : 0≤c2 s x y z w b+b*M^2 := by
    rw [decomposition]; split <;> positivity
  have pos : 0≤(3-8*b)*M^2 := mul_nonneg (by linarith) (sq_nonneg _)
  unfold QuarticGap.shift5 QuarticGap.coeff5 QuarticGap.coeff6
  nlinarith only [hS,sq,h2,pos]

end
end IntervalSpread.FourFace
end

-- module FarFourthShift
section
namespace IntervalSpread.FourFace
noncomputable section

theorem shift4_face_nonneg (s : Bool) {x y z w M b S : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=M)
    (hb : 0<b) (hB : b<7/50) (hS : M^2≤S) :
    0 ≤ QuarticGap.shift4 (c1 s x y z w b) (c2 s x y z w b)
      (c3 s x y z w b) (c4 s x y z w b) S := by
  let a := c1 s x y z w b
  let c := c2 s x y z w b
  let d := c3 s x y z w b
  let e := c4 s x y z w b
  have hM : 0≤M := by linarith
  have h1 : 0≤1-b := by linarith
  have eq1 : a = (1-b)*(x+w)+y+z := by cases s <;> simp [a,c1] <;> ring
  have ha : 0≤a := by rw [eq1]; positivity
  have haM : a≤M := by rw [eq1,←mass]; nlinarith only [mul_nonneg hb.le (add_nonneg hx hw)]
  have haS := (pow_le_pow_left₀ ha haM 2).trans hS
  have hSp : 0≤S := (sq_nonneg M).trans hS
  have cbase : 0 ≤ c+b*(x*(M-x)+w*(M-w)) := by
    have id : c+b*(x*(M-x)+w*(M-w)) = b*(1-b)*z*w + b*w*z +
        (if s then 2*b*x*w else b^2*x*w) := by
      rw [←mass]; cases s <;> simp [c,c2] <;> ring
    rw [id]; split <;> positivity
  have hc : -(b*S/2)≤c := by
    nlinarith only [cbase, mul_nonneg hb.le (sq_nonneg (M-2*x)),
      mul_nonneg hb.le (sq_nonneg (M-2*w)),mul_le_mul_of_nonneg_left hS hb.le]
  have hxyz : x*y*w ≤ M^3 := by
    calc
      x*y*w ≤ M*M*M := mul_le_mul (mul_le_mul (by linarith : x≤M)
        (by linarith : y≤M) hy hM) (by linarith : w≤M) hw (mul_nonneg hM hM)
      _ = _ := by ring
  have hd : d ≤ b^2*M^3 := by
    have H : d ≤ b^2*x*y*w := by
      have id : b^2*x*y*w-d = b^2*x*z*w*(1-b)+b^2*y*z*w +
          (if s then b^2*x*y*w else b^2*x*z*w) := by cases s <;> simp [d,c3] <;> ring
      have pos : 0≤b^2*x*y*w-d := by rw [id]; split <;> positivity
      linarith
    nlinarith only [H,mul_le_mul_of_nonneg_left hxyz (sq_nonneg b)]
  have he : 0≤e := by cases s <;> simp [e,c4] <;> positivity
  have hcross : a*d ≤ b^2*S^2 := calc
    _ ≤ a*(b^2*M^3) := mul_le_mul_of_nonneg_left hd ha
    _ ≤ M*(b^2*M^3) := mul_le_mul_of_nonneg_right haM (by positivity)
    _ = b^2*(M^2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg M) hS 2) (sq_nonneg b)
  have hbnd : (40*S-16*a^2)*c ≥ -20*b*S^2 := by
    have hp : 0≤40*S-16*a^2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hp,mul_nonneg (sq_nonneg a) (mul_nonneg hb.le hSp)]
  have pbase : 0 ≤ (S-a^2)*(12*S-3*a^2) :=
    mul_nonneg (by linarith) (by linarith)
  have remain : 0≤(3-20*b-2*b^2)*S^2 := by
    have t := mul_self_le_mul_self hb.le (le_of_lt hB)
    exact mul_nonneg (by nlinarith only [hB,t]) (sq_nonneg S)
  change 0≤QuarticGap.shift4 a c d e S
  unfold QuarticGap.shift4 QuarticGap.coeff4 QuarticGap.coeff5 QuarticGap.coeff6
  nlinarith only [pbase,hbnd,hcross,he,sq_nonneg c,remain]

end
end IntervalSpread.FourFace
end

-- module FarHighShifts
section
namespace IntervalSpread.FourFace
open WordFlow Certificate
noncomputable section

theorem FarFamily.deficit_cap {M b z w : ℝ} (f : FarFamily) (hM : 0≤M) (hb : b≤1)
    (hz : 0≤z) (hw : 0≤w) : f.deficit M b z w ≤ (M/21)^2 := by
  cases f with
  | single =>
    apply pow_le_pow_left₀ (le_min hz (le_min hw (by positivity)))
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith : M/57≤M/21)
  | margin =>
    exact pow_le_pow_left₀ (le_min hz (le_min hw (by positivity)))
      ((min_le_right _ _).trans (min_le_right _ _)) _
  | edge => exact pow_le_pow_left₀ (le_min hw (by positivity)) (min_le_right _ _) _
  | cap =>
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (one_mul _)

theorem far_high_checks (f : FarFamily) {x y z w M b : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=M) (hb : 0<b) (hB : b<7/50)
    (j : Fin 6) (hi : 4≤(j:ℕ)) :
    0 ≤ farShiftValue (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
      (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
      (faceLevel M b (f.deficit M b z w)) j := by
  have hS := faceLevel_ge_mass_sq hb (by linarith : b<1)
    (f.deficit_cap (by linarith : 0≤M) (by linarith : b≤1) hz hw)
  have hj : j=4 ∨ j=5 := by omega
  rcases hj with rfl|rfl
  · exact shift4_face_nonneg _ hx hy hz hw mass hb hB hS
  · exact shift5_face_nonneg _ hx hy hz hw mass hb hB hS

end
end IntervalSpread.FourFace
end

-- module FarThirdBox
section
namespace IntervalSpread.QuarticGap
noncomputable section
private def boxRow0 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(31328032500*v^0*(1-v)^2 + 62343935000*v^1*(1-v)^1 + 31328032500*v^2*(1-v)^0) +
  u^1*(1-u)^2*(120555660000*v^0*(1-v)^2 + 239531805000*v^1*(1-v)^1 + 119912535000*v^2*(1-v)^0) +
  u^2*(1-u)^1*(149577222500*v^0*(1-v)^2 + 296931805000*v^1*(1-v)^1 + 148290972500*v^2*(1-v)^0) +
  u^3*(1-u)^0*(60387110625*v^0*(1-v)^2 + 119818966250*v^1*(1-v)^1 + 59743985625*v^2*(1-v)^0)
private def boxRow1 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(161117945000*v^0*(1-v)^2 + 321563610000*v^1*(1-v)^1 + 162318445000*v^2*(1-v)^0) +
  u^1*(1-u)^2*(744124441250*v^0*(1-v)^2 + 1479890830000*v^1*(1-v)^1 + 741384728750*v^2*(1-v)^0) +
  u^2*(1-u)^1*(1039002110000*v^0*(1-v)^2 + 2063304955000*v^1*(1-v)^1 + 1029921185000*v^2*(1-v)^0) +
  u^3*(1-u)^0*(456670895000*v^0*(1-v)^2 + 906328297500*v^1*(1-v)^1 + 451530182500*v^2*(1-v)^0)
private def boxRow2 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(332642752500*v^0*(1-v)^2 + 666534025000*v^1*(1-v)^1 + 338573222500*v^2*(1-v)^0) +
  u^1*(1-u)^2*(1882827526250*v^0*(1-v)^2 + 3747701575000*v^1*(1-v)^1 + 1878919898750*v^2*(1-v)^0) +
  u^2*(1-u)^1*(2939150600000*v^0*(1-v)^2 + 5838648685000*v^1*(1-v)^1 + 2913543935000*v^2*(1-v)^0) +
  u^3*(1-u)^0*(1393580248125*v^0*(1-v)^2 + 2766709978750*v^1*(1-v)^1 + 1377811680625*v^2*(1-v)^0)
private def boxRow3 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(346644932800*v^0*(1-v)^2 + 698750700000*v^1*(1-v)^1 + 358348367200*v^2*(1-v)^0) +
  u^1*(1-u)^2*(2500904080900*v^0*(1-v)^2 + 4981944140000*v^1*(1-v)^1 + 2499767859100*v^2*(1-v)^0) +
  u^2*(1-u)^1*(4352266898400*v^0*(1-v)^2 + 8648423250000*v^1*(1-v)^1 + 4314884151600*v^2*(1-v)^0) +
  u^3*(1-u)^0*(2212863937800*v^0*(1-v)^2 + 4394942185000*v^1*(1-v)^1 + 2188320847200*v^2*(1-v)^0)
private def boxRow4 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(185397270900*v^0*(1-v)^2 + 377645075000*v^1*(1-v)^1 + 196929754100*v^2*(1-v)^0) +
  u^1*(1-u)^2*(1839032114100*v^0*(1-v)^2 + 3666305227800*v^1*(1-v)^1 + 1841318963700*v^2*(1-v)^0) +
  u^2*(1-u)^1*(3568542695500*v^0*(1-v)^2 + 7093015790600*v^1*(1-v)^1 + 3538518945100*v^2*(1-v)^0) +
  u^3*(1-u)^0*(1937979961675*v^0*(1-v)^2 + 3850499856550*v^1*(1-v)^1 + 1917201844875*v^2*(1-v)^0)
private def boxRow5 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(43805862000*v^0*(1-v)^2 + 91412987200*v^1*(1-v)^1 + 49479905200*v^2*(1-v)^0) +
  u^1*(1-u)^2*(709377205650*v^0*(1-v)^2 + 1415327738400*v^1*(1-v)^1 + 711568872750*v^2*(1-v)^0) +
  u^2*(1-u)^1*(1539356687800*v^0*(1-v)^2 + 3060456240200*v^1*(1-v)^1 + 1526717892400*v^2*(1-v)^0) +
  u^3*(1-u)^0*(890667375400*v^0*(1-v)^2 + 1770305551500*v^1*(1-v)^1 + 881510956100*v^2*(1-v)^0)
private def boxRow6 (u v : ℝ) : ℝ :=
  u^0*(1-u)^3*(2200448602*v^0*(1-v)^2 + 5203791604*v^1*(1-v)^1 + 3315473002*v^2*(1-v)^0) +
  u^1*(1-u)^2*(111989721556*v^0*(1-v)^2 + 223622688812*v^1*(1-v)^1 + 112569357256*v^2*(1-v)^0) +
  u^2*(1-u)^1*(273354472306*v^0*(1-v)^2 + 543586752812*v^1*(1-v)^1 + 271168670506*v^2*(1-v)^0) +
  u^3*(1-u)^0*(168254652477*v^0*(1-v)^2 + 334546761854*v^1*(1-v)^1 + 166604239377*v^2*(1-v)^0)

theorem shift3_unit_box {t u v : ℝ} (ht : 0≤t) (hT : t≤1)
    (hu : 0≤u) (hU : u≤1) (hv : 0≤v) (hV : v≤1) :
    let a := 1-(7/50)*t
    let c := -(1-a)+(1-a+7/200)*u
    let d := (49/5000)*(2*v-1)
    0 ≤ shift3 a c d 0 1 := by
  have t' := sub_nonneg.mpr hT
  have u' := sub_nonneg.mpr hU
  have v' := sub_nonneg.mpr hV
  have B0 : 0≤boxRow0 u v := by unfold boxRow0; positivity
  have B1 : 0≤boxRow1 u v := by unfold boxRow1; positivity
  have B2 : 0≤boxRow2 u v := by unfold boxRow2; positivity
  have B3 : 0≤boxRow3 u v := by unfold boxRow3; positivity
  have B4 : 0≤boxRow4 u v := by unfold boxRow4; positivity
  have B5 : 0≤boxRow5 u v := by unfold boxRow5; positivity
  have B6 : 0≤boxRow6 u v := by unfold boxRow6; positivity
  have pos : 0 ≤ t^0*(1-t)^6*boxRow0 u v + t^1*(1-t)^5*boxRow1 u v + t^2*(1-t)^4*boxRow2 u v + t^3*(1-t)^3*boxRow3 u v + t^4*(1-t)^2*boxRow4 u v + t^5*(1-t)^1*boxRow5 u v + t^6*(1-t)^0*boxRow6 u v := by positivity
  dsimp only
  apply nonneg_of_mul_nonneg_right (a:=(31250000000:ℝ)) _ (by norm_num)
  convert pos using 1
  unfold shift3 coeff3 coeff4 coeff5 coeff6 boxRow0 boxRow1 boxRow2 boxRow3 boxRow4 boxRow5 boxRow6
  ring

end
end IntervalSpread.QuarticGap
end

-- module FarThirdShift
section
namespace IntervalSpread.FourFace
noncomputable section

theorem shift3_unit_masses (s : Bool) {x y z w b S : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=1)
    (hb : 0<b) (hB : b<7/50) (hS : 1≤S) :
    0≤QuarticGap.shift3 (c1 s x y z w b) (c2 s x y z w b)
      (c3 s x y z w b) (c4 s x y z w b) S := by
  let a := c1 s x y z w b
  let c := c2 s x y z w b
  let d := c3 s x y z w b
  let e := c4 s x y z w b
  have h1 : 0≤1-b := by linarith
  have expr : a = 1-b*(x+w) := by rw [←mass]; cases s <;> simp [a,c1] <;> ring
  have loss : 0≤1-a := by rw [expr]; nlinarith only [mul_nonneg hb.le (add_nonneg hx hw)]
  have loss' : 1-a≤7/50 := by rw [expr]; nlinarith only [mul_nonneg hb.le (by linarith : 0≤1-(x+w)),hB]
  have pair (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (h : p+q≤1) : p*q≤1/4 := by
    nlinarith only [sq_nonneg (p-q),pow_le_pow_left₀ (add_nonneg hp hq) h 2]
  have zw := pair z w hz hw (by linarith)
  have xy := pair x y hx hy (by linarith)
  have small : - (1-a) ≤ c := by
    have eq : c+b*(x+w)*(x+y+z+w) = b*(x^2+w^2+z*w)+b*(1-b)*z*w+
        (if s then 2*b*x*w else b^2*x*w) := by cases s <;> simp [c,c2] <;> ring
    have pos : 0≤c+b*(x+w)*(x+y+z+w) := by rw [eq]; split <;> positivity
    rw [mass,mul_one] at pos
    rw [expr]; linarith
  have large : c≤7/200 := by
    have eq : b*z*w-c=b*(x*y+x*z+y*w)+b^2*z*w+(if s then 0 else b*(2-b)*x*w) := by
      cases s <;> simp [c,c2] <;> ring
    have h2 : 0≤2-b := by linarith
    have pos : 0≤b*z*w-c := by rw [eq]; split <;> positivity
    nlinarith only [pos,mul_le_mul_of_nonneg_left zw hb.le,hB]
  have b2 := pow_le_pow_left₀ hb.le hB.le 2
  have dlo : -(49/5000)≤d := by
    have eq : d+b^2*(2*x+y)*z*w =
        (if s then b^2*(1+b)*x*z*w else b^3*x*z*w+b^2*x*y*w) := by
      cases s <;> simp [d,c3] <;> ring
    have pos : 0≤d+b^2*(2*x+y)*z*w := by rw [eq]; split <;> positivity
    have bounded := mul_le_mul (by linarith : 2*x+y≤2) zw (mul_nonneg hz hw) (by norm_num : (0:ℝ)≤2)
    nlinarith only [pos,mul_le_mul_of_nonneg_left bounded (sq_nonneg b),b2]
  have dhi : d≤49/5000 := by
    have eq : b^2*x*y*w-d=b^2*(1-b)*x*z*w+b^2*y*z*w+(if s then b^2*x*y*w else b^2*x*z*w) := by
      cases s <;> simp [d,c3] <;> ring
    have pos : 0≤b^2*x*y*w-d := by rw [eq]; split <;> positivity
    have xyw := mul_le_mul xy (by linarith : w≤1) hw (by norm_num : (0:ℝ)≤1/4)
    nlinarith only [pos,mul_le_mul_of_nonneg_left xyw (sq_nonneg b),b2]
  let t := (1-a)*(50/7)
  let u := (c+(1-a))/(1-a+7/200)
  let v := (d*(5000/49)+1)/2
  have denom : 0<1-a+7/200 := by linarith
  have result := QuarticGap.shift3_unit_box (t:=t) (u:=u) (v:=v)
    (by dsimp [t]; positivity) (by dsimp [t]; linarith)
    (div_nonneg (by linarith) denom.le) ((div_le_one denom).2 (by linarith))
    (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  have eqA : 1-(7/50)*t=a := by dsimp [t]; ring
  have eqC : -(1-a)+(1-a+7/200)*u=c := by dsimp [u]; field_simp; ring
  have eqD : (49/5000)*(2*v-1)=d := by dsimp [v]; ring
  dsimp only at result
  rw [eqA,eqC,eqD] at result
  have he : 0≤e := by cases s <;> simp [e,c4] <;> positivity
  have aa : a^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ (by linarith : 0≤a) (by linarith : a≤1) 2]
  have step : 0≤(32-6*a^2+16*c)*e := mul_nonneg (by linarith) he
  have atOne : 0≤QuarticGap.shift3 a c d e 1 := by
    unfold QuarticGap.shift3 QuarticGap.coeff3 QuarticGap.coeff4 QuarticGap.coeff5 QuarticGap.coeff6 at result ⊢
    nlinarith only [result,step]
  have h4 := shift4_face_nonneg s hx hy hz hw mass hb hB (by norm_num : (1:ℝ)^2≤1)
  have h5 := shift5_face_nonneg s hx hy hz hw mass hb hB (by norm_num : (1:ℝ)^2≤1)
  change 0≤QuarticGap.shift4 a c d e 1 at h4
  change 0≤QuarticGap.shift5 a c d e 1 at h5
  have delta : 0≤S-1 := by linarith
  change 0≤QuarticGap.shift3 a c d e S
  have eq : QuarticGap.shift3 a c d e S = QuarticGap.shift3 a c d e 1+
      4*QuarticGap.shift4 a c d e 1*(S-1)+10*QuarticGap.shift5 a c d e 1*(S-1)^2+
      20*(S-1)^3 := by
    unfold QuarticGap.shift3 QuarticGap.shift4 QuarticGap.shift5 QuarticGap.coeff6
    ring
  rw [eq]; positivity

end
end IntervalSpread.FourFace
end

-- module FarThirdScale
section
namespace IntervalSpread.FourFace
noncomputable section

theorem shift3_positive_mass (s : Bool) {x y z w M b S : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=M)
    (hM : 0<M) (hb : 0<b) (hB : b<7/50) (hS : M^2≤S) :
    0≤QuarticGap.shift3 (c1 s x y z w b) (c2 s x y z w b)
      (c3 s x y z w b) (c4 s x y z w b) S := by
  have m2 : 0<M^2 := sq_pos_of_pos hM
  have hunit : x/M+y/M+z/M+w/M=1 := by
    rw [← add_div, ← add_div, ← add_div, mass, div_self hM.ne']
  have h := shift3_unit_masses s (div_nonneg hx hM.le) (div_nonneg hy hM.le)
    (div_nonneg hz hM.le) (div_nonneg hw hM.le) hunit hb hB ((one_le_div m2).2 hS)
  have scaled := mul_nonneg (pow_nonneg hM.le 6) h
  have scale_id (v : ℝ) : M*(v/M)=v := by field_simp
  have S_id : M^2*(S/M^2)=S := by field_simp
  rw [← scale_id x, ← scale_id y, ← scale_id z, ← scale_id w, ← S_id,
    c1_mass_scale,c2_mass_scale,c3_mass_scale,c4_mass_scale,QuarticGap.shift3_scale]
  exact scaled

end
end IntervalSpread.FourFace
end

-- module FarLowObligation
section
namespace IntervalSpread.FourFace
open WordFlow Certificate

def LowFaceSigns (b : ℝ) : Prop :=
  ∀ (f : FarFamily) (x y z w : ℝ), 0≤x → 0≤y → 0≤z → 0≤w → x+y+z+w=4-b →
    f.applies (4-b) x z w → ∀ j : Fin 6, (j:ℕ)<3 →
    0≤farShiftValue (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
      (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
      (faceLevel (4-b) b (f.deficit (4-b) b z w)) j

theorem far_faces_of_low_signs {b : ℝ} (hb : 0<b) (hB : b<7/50) (checks : LowFaceSigns b) :
    FarFaceBounds b := by
  apply far_faces_of_normalized hb hB
  intro f x y z w hx hy hz hw mass guard j
  rcases lt_or_ge (j:ℕ) 3 with h|h
  · exact checks f x y z w hx hy hz hw mass guard j h
  · rcases eq_or_lt_of_le h with eq|hi
    · have hj : j=3 := Fin.ext eq.symm
      subst j
      have hM : 0<4-b := by linarith
      have hS := faceLevel_ge_mass_sq hb (by linarith : b<1)
        (f.deficit_cap hM.le (by linarith : b≤1) hz hw)
      exact shift3_positive_mass _ hx hy hz hw mass hM hb hB hS
    · exact far_high_checks f hx hy hz hw mass hb hB j hi

end IntervalSpread.FourFace
end

-- module FarConeTransfer
section
namespace IntervalSpread.Certificate
open FourFace WordFlow Filter Topology
noncomputable section

private def varyFirst (l : FiveTuple ℝ) (t : ℝ) : FiveTuple ℝ := ⟨t,l.b,l.c,l.d,l.e⟩

private theorem far_hom_row (l : FiveTuple ℝ) {t : ℝ} (ht : 0<t) (r : ChartRow) :
    r.hom (varyFirst l t) =
      t*r.atPoint ![l.b/t,l.c/t,l.d/t,l.e/t] := by
  simp [ChartRow.hom,ChartRow.atPoint,varyFirst]
  field_simp

theorem far_on_cone (r : MassData ChartRow) (s edge : Bool) (j : Fin 6)
    (h : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤(farRowExpr s edge r j).value v)
    (l : FiveTuple ℝ) (hl : ConeWeights l) :
    let m := r.map (ChartRow.hom l)
    0 ≤ farReal s edge m.x m.y m.p m.z m.w m.gap j := by
  let U (t : ℝ) := r.map (ChartRow.hom (varyFirst l t))
  let F (t : ℝ) := farReal s edge (U t).x (U t).y (U t).p (U t).z (U t).w (U t).gap j
  have hc : Continuous F := by
    unfold F
    apply contFarReal <;> simp only [U,MassData.map,ChartRow.hom,varyFirst] <;> fun_prop
  have pos (t : ℝ) (ht : 0<t) : 0≤F t := by
    let v : Fin 4 → ℝ := ![l.b/t,l.c/t,l.d/t,l.e/t]
    have hv (i : Fin 4) : 0≤v i := by
      obtain ⟨_,b,c,d,e⟩ := hl
      fin_cases i <;> simp [v] <;> positivity
    have base := h v hv
    rw [farRowExpr_value] at base
    dsimp only [MassData.map] at base
    dsimp only [F,U,MassData.map]
    simp only [far_hom_row l ht]
    rw [farReal_hom]
    apply mul_nonneg _ base
    cases edge <;> simp <;> positivity
  have closed : ∀ t ∈ Set.Ici (0:ℝ), 0≤F t := by
    intro t ht
    have hmem : t ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi]
    exact (closure_minimal (fun x hx => pos x hx) (isClosed_le continuous_const hc)) hmem
  have result := closed l.a hl.1
  have eq : varyFirst l l.a=l := by cases l; rfl
  simpa only [F,U,eq] using result

theorem sign_of_chart {b : ℝ} (hb : 0<b) (hB : b<7/50)
    (f : FarFamily) {x y z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+z+w=4-b) (guard : f.applies (4-b) x z w) (j : Fin 6)
    (checks : ∀ (i : Fin f.catalogue.size) (v : Fin 4 → ℝ), (∀ k,0≤v k) →
      0≤(farRowExpr f.singleFace f.extraFactor f.catalogue[i] j).value v) :
    0≤farShiftValue (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
      (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
      (faceLevel (4-b) b (f.deficit (4-b) b z w)) j := by
  obtain ⟨i,l,hl,eq⟩ := f.represents_radius hx hy hz hw mass (by linarith) (by linarith) guard
  have H := far_on_cone _ _ _ j (checks i) l hl
  change 0 ≤ (fun m : MassData ℝ => farReal f.singleFace f.extraFactor
    m.x m.y m.p m.z m.w m.gap j) (f.catalogue[i].map (ChartRow.hom l)) at H
  rw [eq] at H
  change 0 ≤ farReal _ _ x y z w 1 (f.radius (4-b) z w) j at H
  rw [farReal_one _ _ _ _ _ _ _ _ mass] at H
  have hc : 4-b≠0 := by linarith
  have level : faceLevel (4-b) b (f.deficit (4-b) b z w) =
      4*(4-b) - (101/400)*b*(4-b)*(f.radius (4-b) z w)^2*(if f.extraFactor then b else 1) := by
    rw [faceLevel,FarFamily.deficit_eq]
    field_simp [hc]

  rw [level]
  exact nonneg_of_mul_nonneg_right H (by positivity)

end
end IntervalSpread.Certificate
end

-- module FarUniversalExpression
section
namespace IntervalSpread.Certificate
open Expression FourFace WordFlow
noncomputable section

def universalRaw (s : Bool) (x y z w B D C : Expression) (j : Fin 6) : Expression :=
  let a1 := ((.number 420 : Expression)*C)^1*(- x * B + x * D + y * D + z * D - w * B + w * D)
  let a2 := ((.number 420 : Expression)*C)^2*(if s then - x * y * B * D - x * z * B * D - y * w * B * D - z * w * B^2 + z * w * B * D else - x * y * B * D - x * z * B * D + x * w * B^2 - 2 * x * w * B * D - y * w * B * D - z * w * B^2 + z * w * B * D)
  let a3 := ((.number 420 : Expression)*C)^3*(if s then x * z * w * B^3 - x * z * w * B^2 * D - y * z * w * B^2 * D else x * y * w * B^2 * D + x * z * w * B^3 - 2 * x * z * w * B^2 * D - y * z * w * B^2 * D)
  let a4 := ((.number 420 : Expression)*C)^4*(x * y * z * w * B^3 * D)
  let S := (4*(.number 420 : Expression)^2*D^3*C-101*B*C^3)*(x+y+z+w)^2
  farShift a1 a2 a3 a4 S j

def universalTest (s : Bool) (j : Fin 6) : Expression :=
  let t := Expression.variableAt 3
  universalRaw s 1 (.variableAt 0) (.variableAt 1) (.variableAt 2)
    (7*t) (50*(1+t)) (200+193*t) j

theorem universalRaw_value (s : Bool) (x y z w B D C : Expression) (j : Fin 6) (v : Fin 4 → ℝ) :
    (universalRaw s x y z w B D C j).value v =
    let X := x.value v
    let Y := y.value v
    let Z := z.value v
    let W := w.value v
    let h := B.value v
    let d := D.value v
    let c := C.value v
    farShiftValue ((420*c)^1*farA1 s X Y Z W h d)
      ((420*c)^2*farA2 s X Y Z W h d) ((420*c)^3*farA3 s X Y Z W h d)
      ((420*c)^4*farA4 s X Y Z W h d)
      ((4*420^2*d^3*c-101*h*c^3)*(X+Y+Z+W)^2) j := by
  cases s <;>
    simp [universalRaw, farShift_value,farA1,farA2,farA3,farA4,Expression.value]

end
end IntervalSpread.Certificate
end

-- module FarUniversalTransfer
section
namespace IntervalSpread.Certificate
open FourFace WordFlow Filter Topology
noncomputable section

private theorem universalScale (s : Bool) (x y z w b D : ℝ) (hc : 4-b≠0) (j : Fin 6) :
    let h := b*D
    let C := (4-b)*D
    let M := x+y+z+w
    farShiftValue ((420*C)^1*farA1 s x y z w h D)
      ((420*C)^2*farA2 s x y z w h D) ((420*C)^3*farA3 s x y z w h D)
      ((420*C)^4*farA4 s x y z w h D) ((4*420^2*D^3*C-101*h*C^3)*M^2) j =
      (420*C*D)^(12-2*(j:ℕ))*farShiftValue (c1 s x y z w b) (c2 s x y z w b)
        (c3 s x y z w b) (c4 s x y z w b) (faceLevel M b ((M/21)^2)) j := by
  dsimp only
  rw [← farShiftValue_scale]
  congr 1
  all_goals first
    | (cases s <;> simp [farA1,farA2,farA3,farA4,c1,c2,c3,c4] <;> ring)
    | skip
  all_goals unfold faceLevel; field_simp [hc]; ring

private theorem specialized_value (s : Bool) (j : Fin 6) (y z w t : ℝ) :
    (universalTest s j).value ![y,z,w,t] =
      let C := 200+193*t
      let D := 50*(1+t)
      farShiftValue ((420*C)^1*farA1 s 1 y z w (7*t) D)
        ((420*C)^2*farA2 s 1 y z w (7*t) D)
        ((420*C)^3*farA3 s 1 y z w (7*t) D) ((420*C)^4*farA4 s 1 y z w (7*t) D)
        ((4*420^2*D^3*C-101*(7*t)*C^3)*(1+y+z+w)^2) j := by
  unfold universalTest
  rw [universalRaw_value]
  dsimp only
  congr 1 <;> simp [Expression.value]

private theorem universal_one (s : Bool) (j : Fin 6)
    (pass : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤(universalTest s j).value v)
    {y z w b : ℝ} (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (hb : 0<b) (hB : b<7/50) :
    let M := 1+y+z+w
    0≤farShiftValue (c1 s 1 y z w b) (c2 s 1 y z w b) (c3 s 1 y z w b)
      (c4 s 1 y z w b) (faceLevel M b ((M/21)^2)) j := by
  let t := 50*b/(7-50*b)
  let D := 50*(1+t)
  have den : 0<7-50*b := by linarith
  have ht : 0≤t := div_nonneg (by positivity) den.le
  have hD : 0<D := by dsimp [D]; positivity
  have hC : 0<4-b := by linarith
  have eb : 7*t=b*D := by dsimp [t,D]; field_simp; ring
  have ec : 200+193*t=(4-b)*D := by dsimp [D] at eb ⊢; linarith
  have hv (i : Fin 4) : 0≤ (![y,z,w,t] : Fin 4 → ℝ) i := by
    fin_cases i
    · exact hy
    · exact hz
    · exact hw
    · exact ht
  have H := pass ![y,z,w,t] hv
  have K := specialized_value s j y z w t
  dsimp only at K
  rw [K,eb,ec] at H
  have id := universalScale s 1 y z w b D hC.ne' j
  exact nonneg_of_mul_nonneg_right (id ▸ H) (by positivity)

theorem universal_bound (s : Bool) (j : Fin 6)
    (pass : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤(universalTest s j).value v)
    {x y z w b : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (hb : 0<b) (hB : b<7/50) :
    let M := x+y+z+w
    0≤farShiftValue (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b)
      (c4 s x y z w b) (faceLevel M b ((M/21)^2)) j := by
  let F (a : ℝ) := farShiftValue (c1 s a y z w b) (c2 s a y z w b)
    (c3 s a y z w b) (c4 s a y z w b)
    (faceLevel (a+y+z+w) b (((a+y+z+w)/21)^2)) j
  have hc : Continuous F := by
    unfold F
    apply contFarShift <;> cases s <;> simp [c1,c2,c3,c4,faceLevel] <;> fun_prop
  have positive (a : ℝ) (ha : 0<a) : 0≤F a := by
    have H := universal_one s j pass (div_nonneg hy ha.le) (div_nonneg hz ha.le)
      (div_nonneg hw ha.le) hb hB
    have scaled := mul_nonneg (pow_nonneg ha.le (12-2*(j:ℕ))) H
    rw [← farShiftValue_scale, ← c1_mass_scale, ← c2_mass_scale, ← c3_mass_scale,
      ← c4_mass_scale, ← faceLevel_scale] at scaled
    have cancel (r : ℝ) : a*(r/a)=r := by field_simp
    have sum_id : a*(1+y/a+z/a+w/a)=a+y+z+w := by field_simp
    have gap_id : a^2*((1+y/a+z/a+w/a)/21)^2=((a+y+z+w)/21)^2 := by
      rw [←sum_id]; ring
    simpa only [mul_one,cancel,sum_id,gap_id] using scaled
  have hmem : x ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi]
  exact (closure_minimal (fun a ha => positive a ha) (isClosed_le continuous_const hc)) hmem

end
end IntervalSpread.Certificate
end

-- module FarUniversalTaylor
section
namespace IntervalSpread.QuarticGap

theorem lower_two_shift {a b c d T S : ℝ} (h : T≤S)
    (h1 : 0 ≤ shift1 a b c d T) (h2 : 0 ≤ shift2 a b c d T)
    (h3 : 0 ≤ shift3 a b c d T) (h4 : 0 ≤ shift4 a b c d T)
    (h5 : 0 ≤ shift5 a b c d T) : 0 ≤ shift1 a b c d S ∧ 0 ≤ shift2 a b c d S := by
  have dt : 0≤S-T := sub_nonneg.mpr h
  have a1 : shift1 a b c d S = shift1 a b c d T+
      2*shift2 a b c d T*(S-T)+3*shift3 a b c d T*(S-T)^2+
      4*shift4 a b c d T*(S-T)^3+5*shift5 a b c d T*(S-T)^4+6*(S-T)^5 := by
    unfold shift1 shift2 shift3 shift4 shift5 coeff6
    ring
  have a2 : shift2 a b c d S = shift2 a b c d T+
      3*shift3 a b c d T*(S-T)+6*shift4 a b c d T*(S-T)^2+
      10*shift5 a b c d T*(S-T)^3+15*(S-T)^4 := by
    unfold shift2 shift3 shift4 shift5 coeff6
    ring
  rw [a1,a2]
  constructor <;> positivity

end IntervalSpread.QuarticGap

namespace IntervalSpread.FourFace
open WordFlow Certificate
noncomputable section

theorem two_shifts_family (f : FarFamily) {x y z w M b : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=M)
    (hM : 0<M) (hb : 0<b) (hB : b<7/50)
    (checks : ∀ j : Fin 6, j=1 ∨ j=2 →
      0≤farShiftValue (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
        (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
        (faceLevel M b ((M/21)^2)) j) (j : Fin 6) (hj : j=1 ∨ j=2) :
    0≤farShiftValue (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
      (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
      (faceLevel M b (f.deficit M b z w)) j := by
  have cap := f.deficit_cap hM.le (by linarith : b≤1) hz hw
  have small := faceLevel_ge_mass_sq hb (by linarith : b<1) (le_refl ((M/21)^2))
  have cmp : faceLevel M b ((M/21)^2) ≤ faceLevel M b (f.deficit M b z w) := by
    have pos : 0≤(101/400:ℝ)*b*(4-b) := by
      have : 0≤4-b := by linarith
      positivity
    unfold faceLevel
    linarith only [mul_le_mul_of_nonneg_left cap pos]
  have out := QuarticGap.lower_two_shift cmp (checks 1 (Or.inl rfl)) (checks 2 (Or.inr rfl))
    (shift3_positive_mass _ hx hy hz hw mass hM hb hB small)
    (shift4_face_nonneg _ hx hy hz hw mass hb hB small)
    (shift5_face_nonneg _ hx hy hz hw mass hb hB small)
  rcases hj with rfl|rfl
  · exact out.1
  · exact out.2

end
end IntervalSpread.FourFace
end

-- module ParitySamples
section
namespace IntervalSpread.Certificate.Expression

def parityLeaf : List (Fin 4 × Bool) → Expression → Expression
  | [],e => e
  | (i,b)::is,e =>
      let pair := parityParts i (parityLeaf is e)
      if b then pair.2 else pair.1

/-- The integer roots at the four packed coordinates are independent of the row. -/
def paritySample (roots : Fin 4 → ℤ) : List (Fin 4 × Bool) → Expression → (Fin 4 → ℤ) → ℤ
  | [],e,v => e.value v
  | (i,b)::is,e,v =>
    let r := roots i
    let pos := paritySample roots is e (Function.update v i r)
    let neg := paritySample roots is e (Function.update v i (-r))
    if b then (pos-neg)/(2*r) else (pos+neg)/2

def SampleValid (roots : Fin 4 → ℤ) : List (Fin 4 × Bool) → (Fin 4 → ℤ) → Prop
  | [],_ => True
  | (i,_)::is,v => v i=(roots i)^2 ∧ roots i≠0 ∧
    SampleValid roots is (Function.update v i (roots i)) ∧
    SampleValid roots is (Function.update v i (-(roots i)))

theorem paritySample_eq (roots : Fin 4 → ℤ) (indices : List (Fin 4 × Bool)) (e : Expression)
    (v : Fin 4 → ℤ) (valid : SampleValid roots indices v) :
    paritySample roots indices e v=(parityLeaf indices e).value v := by
  induction indices generalizing v with
  | nil => rfl
  | cons p is ih =>
    rcases p with ⟨i,b⟩
    rcases valid with ⟨hi,ne,pos,neg⟩
    have eq : Function.update v i ((roots i)^2)=v := by rw [←hi]; exact Function.update_eq_self i v
    simp only [paritySample,ih _ pos,ih _ neg,parityLeaf]
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      rw [←parity_eval_even,eq]
      exact Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)
    · simp only [ite_true]
      rw [←parity_eval_odd,eq]
      exact Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) ne)

theorem parityLeaf_majorant (indices : List (Fin 4 × Bool)) (e : Expression) :
    (parityLeaf indices e).majorant ≤ e.majorant := by
  induction indices with
  | nil => rfl
  | cons p is ih =>
    rcases p with ⟨i,b⟩
    have sum := parity_majorant i (parityLeaf is e)
    cases b <;> simp only [parityLeaf,Bool.false_eq_true,ite_false,ite_true] <;> omega

end IntervalSpread.Certificate.Expression
end

-- module FourParity
section
namespace IntervalSpread.Certificate.Expression

def parityChoice (i : Fin 4) (b : Bool) (e : Expression) :=
  if b then (parityParts i e).2 else (parityParts i e).1

private theorem part_degree_bound (w : Fin 4 → ℕ) (i : Fin 4) (b : Bool) (e : Expression) :
    weightedDeg (Function.update w i (w i+w i)) (parityChoice i b e) ≤ weightedDeg w e := by
  have h := parity_degree w i e
  cases b
  · rcases h.1 with hz|hd
    · simp [parityChoice,hz,weightedDeg]
    · simpa [parityChoice] using hd
  · rcases h.2 with hz|hd
    · simp [parityChoice,hz,weightedDeg]
    · simp only [parityChoice,ite_true]; omega

theorem weightedDeg_const (k : ℕ) (e : Expression) :
    weightedDeg (fun _ => k) e = k*e.degree := by
  induction e with
  | number n => simp [weightedDeg,degree]
  | variableAt i => simp [weightedDeg,degree]
  | neg a ha => exact ha
  | mul a b ha hb => simp only [weightedDeg,degree,ha,hb,Nat.mul_add]
  | add a b ha hb =>
    simp only [weightedDeg,degree,ha,hb]
    rcases le_total a.degree b.degree with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]

def fourIndices (a b c d : Bool) : List (Fin 4 × Bool) := [(3,d),(2,c),(1,b),(0,a)]

theorem degree_four_parts (a b c d : Bool) (e : Expression) :
    2*(parityLeaf (fourIndices a b c d) e).degree ≤ e.degree := by
  let w0 : Fin 4 → ℕ := fun _ => 1
  let w1 := Function.update w0 0 2
  let w2 := Function.update w1 1 2
  let w3 := Function.update w2 2 2
  let w4 := Function.update w3 3 2
  let f0 := parityChoice 0 a e
  let f1 := parityChoice 1 b f0
  let f2 := parityChoice 2 c f1
  let f3 := parityChoice 3 d f2
  have h0 : weightedDeg w1 f0 ≤ weightedDeg w0 e := part_degree_bound w0 0 a e
  have h1 : weightedDeg w2 f1 ≤ weightedDeg w1 f0 := part_degree_bound w1 1 b f0
  have h2 : weightedDeg w3 f2 ≤ weightedDeg w2 f1 := part_degree_bound w2 2 c f1
  have h3 : weightedDeg w4 f3 ≤ weightedDeg w3 f2 := part_degree_bound w3 3 d f2
  have w4eq : w4=fun _ => 2 := by funext i; fin_cases i <;> rfl
  have H := h3.trans (h2.trans (h1.trans h0))
  rw [w4eq,weightedDeg_const] at H
  change 2*f3.degree ≤ e.degree
  simpa only [w0,weightedDeg_const,one_mul] using H

private theorem choice_nonneg (i : Fin 4) (e : Expression)
    (H : ∀ b (v : Fin 4 → ℝ), (∀ j, 0≤v j) → 0≤(parityChoice i b e).value v)
    (v : Fin 4 → ℝ) (hv : ∀ j,0≤v j) : 0≤e.value v :=
  nonneg_of_parity i e (fun w hw => ⟨H false w hw,H true w hw⟩) v hv

theorem four_parts_nonneg (e : Expression)
    (H : ∀ a b c d (v : Fin 4 → ℝ), (∀ j,0≤v j) →
      0≤(parityLeaf (fourIndices a b c d) e).value v)
    (v : Fin 4 → ℝ) (hv : ∀ j,0≤v j) : 0≤e.value v := by
  apply choice_nonneg 0 e _ v hv
  intro a
  apply choice_nonneg 1
  intro b
  apply choice_nonneg 2
  intro c
  apply choice_nonneg 3
  exact H a b c

end IntervalSpread.Certificate.Expression
end

-- module FarParityWeight
section
namespace IntervalSpread.Certificate.Expression
open IntervalSpread.Certificate

def parityWeightRoot (W : Fin 4 → ℕ) (k : ℕ) (i : Fin 4) : ℤ := ((2:ℤ)^k)^(W i)

def parityWeightTest (e : Expression) (W : Fin 4 → ℕ) (k n : ℕ) (a b c d : Bool) : Bool :=
  let r := parityWeightRoot W k
  let value := paritySample r (fourIndices a b c d) e (fun i => r i^2)
  let g := guardMask (2*k-1) n
  decide ((((g:ℤ)+value).toNat &&& g)=g)

theorem weightedDeg_bound (w : Fin 4 → ℕ) (M : ℕ) (hw : ∀ i, w i≤M) (e : Expression) :
    weightedDeg w e ≤ M*e.degree := by
  induction e with
  | number n => simp [weightedDeg,degree]
  | variableAt i => simpa [weightedDeg,degree] using hw i
  | neg a h => exact h
  | mul a b ha hb => simpa only [weightedDeg,degree,Nat.mul_add] using Nat.add_le_add ha hb
  | add a b ha hb =>
    exact max_le (ha.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (hb.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

theorem parityWeight_sound (e : Expression) (W : Fin 4 → ℕ) (M h k : ℕ)
    (sep : Separates W h) (hw : ∀ i, W i≤M) (hd : e.degree<2*(h+1)) (hk : 0<k)
    (hb : e.majorant<2^(2*k-1)) (tests : ∀ a b c d, parityWeightTest e W k (M*h+1) a b c d=true)
    (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤e.value v := by
  apply four_parts_nonneg e _ v hv
  intro a b c d u hu
  let ix := fourIndices a b c d
  have bound : (parityLeaf ix e).degree≤h := by
    have t := degree_four_parts a b c d e
    change 2*(parityLeaf ix e).degree≤e.degree at t
    omega
  apply weight_certified sep bound ((parityLeaf_majorant ix e).trans_lt hb)
    (Nat.lt_succ_of_le ((weightedDeg_bound W M hw _).trans (Nat.mul_le_mul_left M bound))) _ u hu
  have e1 : (2*k-1)+1=k*2 := by omega
  have eq : (fun i : Fin 4 => ((2:ℤ)^((2*k-1)+1))^(W i)) =
      fun i => parityWeightRoot W k i^2 := by
    funext i
    simp only [parityWeightRoot,e1,←pow_mul]
    congr 1
    ring
  let r := parityWeightRoot W k
  have ne (i : Fin 4) : r i≠0 := by dsimp [r,parityWeightRoot]; positivity
  have valid : SampleValid r (fourIndices a b c d) (fun i => r i^2) := by
    norm_num [fourIndices,SampleValid,Function.update,ne]
  have ht := tests a b c d
  dsimp only [parityWeightTest] at ht
  rw [paritySample_eq _ _ _ _ valid] at ht
  simpa only [weightMask,eq,ix] using ht

end IntervalSpread.Certificate.Expression
end

-- module FarCubeSamples
section
namespace IntervalSpread.Certificate.Expression

def pairValues {α : Type} (f : Bool → α) : α × α := (f false, f true)
def boolAt {α : Type} (p : α × α) (b : Bool) : α := if b then p.2 else p.1

private theorem at_pair {α : Type} (f : Bool → α) (b : Bool) : boolAt (pairValues f) b=f b := by
  cases b <;> rfl

abbrev CubeValues := ((((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) ×
  (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))))

def cubeOf (f : Bool → Bool → Bool → Bool → ℤ) : CubeValues :=
  pairValues fun d => pairValues fun c => pairValues fun b => pairValues fun a => f d c b a

def cubeAt (t : CubeValues) (d c b a : Bool) : ℤ := boolAt (boolAt (boolAt (boolAt t d) c) b) a

private theorem cubeAt_of (f : Bool → Bool → Bool → Bool → ℤ) (d c b a : Bool) :
    cubeAt (cubeOf f) d c b a = f d c b a := by simp only [cubeAt,cubeOf,at_pair]

def signRoot (r : ℤ) (s : Bool) : ℤ := if s then -r else r
def splitSample (r : ℤ) (s : Bool) (p n : ℤ) : ℤ := if s then (p-n)/(2*r) else (p+n)/2

def fullCube (e : Expression) (r : Fin 4 → ℤ) : CubeValues :=
  let t := cubeOf fun d c b a => e.value
    (Function.update (Function.update (Function.update (Function.update (fun i => r i^2)
      3 (signRoot (r 3) d)) 2 (signRoot (r 2) c)) 1 (signRoot (r 1) b)) 0 (signRoot (r 0) a))
  let x := cubeOf fun d c b a => splitSample (r 0) a (cubeAt t d c b false) (cubeAt t d c b true)
  let y := cubeOf fun d c b a => splitSample (r 1) b (cubeAt x d c false a) (cubeAt x d c true a)
  let z := cubeOf fun d c b a => splitSample (r 2) c (cubeAt y d false b a) (cubeAt y d true b a)
  cubeOf fun d c b a => splitSample (r 3) d (cubeAt z false c b a) (cubeAt z true c b a)

theorem fullCube_eq (e : Expression) (r : Fin 4 → ℤ) (a b c d : Bool) :
    cubeAt (fullCube e r) d c b a = paritySample r (fourIndices a b c d) e (fun i => r i^2) := by
  simp only [fullCube,cubeAt_of,splitSample,signRoot,Bool.false_eq_true,ite_false,ite_true,fourIndices,paritySample]

def cubePass (e : Expression) (W : Fin 4 → ℕ) (k n : ℕ) : Bool :=
  let t := fullCube e (parityWeightRoot W k)
  let g := guardMask (2*k-1) n
  decide (∀ a b c d : Bool, (((g:ℤ)+cubeAt t d c b a).toNat &&& g)=g)

theorem cubePass_tests {e : Expression} {W k n} (pass : cubePass e W k n=true) :
    ∀ a b c d, parityWeightTest e W k n a b c d=true := by
  intro a b c d
  apply decide_eq_true
  simpa only [fullCube_eq] using of_decide_eq_true pass a b c d

end IntervalSpread.Certificate.Expression
end

-- module FarUniversalCompact
section
namespace IntervalSpread.Certificate
open Expression

theorem compactSingle1 (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤(universalTest true 1).value v := by
  let e := universalTest true 1
  let k := e.majorant.log2/2+2
  exact parityWeight_sound e ![1,73,1164,1257] 1257 15 k four_sep_15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (cubePass_tests (by decide +kernel)) v hv

theorem compactSingle2 (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤(universalTest true 2).value v := by
  let e := universalTest true 2
  let k := e.majorant.log2/2+2
  exact parityWeight_sound e ![1,78,795,840] 840 13 k four_sep_13 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (cubePass_tests (by decide +kernel)) v hv

theorem compactDouble1 (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤(universalTest false 1).value v := by
  let e := universalTest false 1
  let k := e.majorant.log2/2+2
  exact parityWeight_sound e ![1,73,1164,1257] 1257 15 k four_sep_15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (cubePass_tests (by decide +kernel)) v hv

theorem compactDouble2 (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤(universalTest false 2).value v := by
  let e := universalTest false 2
  let k := e.majorant.log2/2+2
  exact parityWeight_sound e ![1,78,795,840] 840 13 k four_sep_13 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (cubePass_tests (by decide +kernel)) v hv
end IntervalSpread.Certificate
end

-- module FarConstantObligation
section
namespace IntervalSpread.Certificate
open FourFace WordFlow
noncomputable section

def FarConstantChartSigns : Prop :=
  ∀ (f : FarFamily) (i : Fin f.catalogue.size) (v : Fin 4 → ℝ), (∀ k,0≤v k) →
    0≤(farRowExpr f.singleFace f.extraFactor f.catalogue[i] 0).value v

theorem universal_first_two (s : Bool) (j : Fin 6) (hj : j=1 ∨ j=2)
    {x y z w b : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (hb : 0<b) (hB : b<7/50) :
    let M := x+y+z+w
    0≤farShiftValue (c1 s x y z w b) (c2 s x y z w b) (c3 s x y z w b)
      (c4 s x y z w b) (faceLevel M b ((M/21)^2)) j := by
  apply universal_bound s j _ hx hy hz hw hb hB
  cases s <;> rcases hj with rfl|rfl
  · exact compactDouble1
  · exact compactDouble2
  · exact compactSingle1
  · exact compactSingle2

theorem far_low_of_constant {b : ℝ} (hb : 0<b) (hB : b<7/50)
    (checks : FarConstantChartSigns) : LowFaceSigns b := by
  intro f x y z w hx hy hz hw mass guard j hj
  by_cases zero : j=0
  · subst j
    exact sign_of_chart hb hB f hx hy hz hw mass guard 0 (checks f)
  · have small : j=1 ∨ j=2 := by omega
    apply two_shifts_family f hx hy hz hw mass (by linarith) hb hB _ j small
    intro k hk
    have H := universal_first_two f.singleFace k hk hx hy hz hw hb hB
    dsimp only at H
    rwa [mass] at H

end
end IntervalSpread.Certificate
end

-- module FarRangeSigns
section
namespace IntervalSpread.Certificate
open FourFace

def RangeSigns (f : FarFamily) (a b : ℕ) : Prop :=
  ∀ (i : Fin f.catalogue.size), a ≤ (i:ℕ) → (i:ℕ)<b →
    ∀ (v : Fin 4 → ℝ), (∀ k,0≤v k) → 0≤(farRowExpr f.singleFace f.extraFactor f.catalogue[i] 0).value v

theorem joinRange {f a b c} (left : RangeSigns f a b) (right : RangeSigns f b c) : RangeSigns f a c := by
  intro i lo hi
  rcases lt_or_ge (i:ℕ) b with h|h
  · exact left i lo h
  · exact right i h hi

def cutoff (s m e c : ℕ) : FarFamily → ℕ
  | .single => s
  | .margin => m
  | .edge => e
  | .cap => c

def tailSigns (s m e c : ℕ) : Prop :=
  ∀ (f : FarFamily) (i : Fin f.catalogue.size),
    cutoff s m e c f ≤ (i:ℕ) →
    ∀ (v : Fin 4 → ℝ), (∀ k,0≤v k) → 0≤(farRowExpr f.singleFace f.extraFactor f.catalogue[i] 0).value v

theorem constants_of_prefixes {s m e c : ℕ} (hs : RangeSigns .single 0 s) (hm : RangeSigns .margin 0 m)
    (he : RangeSigns .edge 0 e) (hc : RangeSigns .cap 0 c) (rest : tailSigns s m e c) : FarConstantChartSigns := by
  have pref (f : FarFamily) : RangeSigns f 0 (cutoff s m e c f) := by
    cases f with
    | single => exact hs
    | margin => exact hm
    | edge => exact he
    | cap => exact hc
  intro f i
  exact (lt_or_ge (i:ℕ) (cutoff s m e c f)).elim (pref f i (Nat.zero_le _)) (rest f i)

end IntervalSpread.Certificate
end

-- module FarCatalogueSizes
section
namespace IntervalSpread.Certificate
open FourFace

theorem catalogue_tail_empty : tailSigns 116 192 96 84 := by
  intro f i h
  have bad := i.isLt
  cases f with
  | single =>
    have sz : FarFamily.single.catalogue.size=116 := by decide +kernel
    have upper := Nat.lt_of_lt_of_le bad sz.le
    change 116≤(i:ℕ) at h
    omega
  | margin =>
    have sz : FarFamily.margin.catalogue.size=192 := by decide +kernel
    have upper := Nat.lt_of_lt_of_le bad sz.le
    change 192≤(i:ℕ) at h
    omega
  | edge =>
    have sz : FarFamily.edge.catalogue.size=96 := by decide +kernel
    have upper := Nat.lt_of_lt_of_le bad sz.le
    change 96≤(i:ℕ) at h
    omega
  | cap =>
    have sz : FarFamily.cap.catalogue.size=84 := by decide +kernel
    have upper := Nat.lt_of_lt_of_le bad sz.le
    change 84≤(i:ℕ) at h
    omega

end IntervalSpread.Certificate
end

-- module FarResolvent
section
namespace IntervalSpread.Certificate
open Expression
noncomputable section

theorem resolvent_identity (a b c d S : ℝ) :
    let k := a*c-4*d
    let l := (4*b-a^2)*d-c^2
    let t := S+b
    let v := 2*t
    let u := t^2-a^2*S-4*k
    let i := v^2+3*u-3*b*v+9*k
    let j := (v-3*b)*u+9*l
    i*(u*i-v*j)-3*j^2 = 9*QuarticGap.shift0 a b c d S := by
  dsimp only
  unfold QuarticGap.shift0 QuarticGap.coeff0 QuarticGap.coeff1 QuarticGap.coeff2
    QuarticGap.coeff3 QuarticGap.coeff4 QuarticGap.coeff5 QuarticGap.coeff6
  ring

end
end IntervalSpread.Certificate
end

-- module FarReducedNorm
section
namespace IntervalSpread.Certificate
noncomputable section

def cubicNorm (B k l u v p : ℝ) : ℝ :=
  let vs := v+p*B
  let us := u-p*k
  u*(us*(us+vs*B)+vs*(vs*k+p*l))+p*l*(v*(us+vs*B)+p*(vs*k+p*l))-vs*l*(v*vs-p*us)

def quadraticResult (b k l u v : ℝ) : ℝ :=
  let i := v^2+3*u-3*b*v+9*k
  let j := (v-3*b)*u+9*l
  i*(u*i-v*j)-3*j^2

private theorem result_scale (q b k l u v : ℝ) :
    quadraticResult (q*b) (q^2*k) (q^3*l) (q^2*u) (q*v) = q^6*quadraticResult b k l u v := by
  unfold quadraticResult; ring

private theorem result_reduced (h B k l u v : ℝ) :
    quadraticResult (h*B) (h^2*k) (h^3*l) (h*u) v=9*h^3*cubicNorm B k l u v (-3*h) := by
  unfold quadraticResult cubicNorm; ring

def scaledNorm (q h a B C E S H : ℝ) : ℝ :=
  let k := q^2*(a*C-4*h*E)
  let l := q^3*((4*h*B-a^2)*E-h*C^2)
  let b := q*B
  let u := S*(H+2*b)+h*(b^2-4*k)
  cubicNorm b k l u (2*(S+h*b)) (-3*h)

theorem shift0_norm (q h a B C E S H : ℝ) (eqn : S-q*a^2=h*H) :
    QuarticGap.shift0 (q*a) (q^2*h*B) (q^3*h^2*C) (q^4*h^3*E) (q*S) =
      q^6*h^3*scaledNorm q h a B C E S H := by
  let k := q^2*(a*C-4*h*E)
  let l := q^3*((4*h*B-a^2)*E-h*C^2)
  let b := q*B
  let v := 2*(S+h*b)
  let u := S*(H+2*b)+h*(b^2-4*k)
  have kEq : (q*a)*(q^3*h^2*C)-4*(q^4*h^3*E) = q^2*(h^2*k) := by dsimp [k]; ring
  have lEq : (4*(q^2*h*B)-(q*a)^2)*(q^4*h^3*E)-(q^3*h^2*C)^2=q^3*(h^3*l) := by dsimp [l]; ring
  have vEq : 2*(q*S+q^2*h*B)=q*v := by dsimp [v,b]; ring
  have bEq : q^2*h*B=q*(h*b) := by dsimp [b]; ring
  have uEq : (q*S+q^2*h*B)^2-(q*a)^2*(q*S)-4*(q^2*(h^2*k))=q^2*(h*u) := by
    dsimp [u,b]
    linear_combination q^2*S*eqn
  have res := resolvent_identity (q*a) (q^2*h*B) (q^3*h^2*C) (q^4*h^3*E) (q*S)
  change quadraticResult _ _ _ _ _ = _ at res
  rw [kEq,lEq,uEq,vEq,bEq,result_scale,result_reduced] at res
  change _ = q^6*h^3*cubicNorm b k l u v (-3*h)
  rw [bEq]
  linear_combination -(1/9 : ℝ)*res

end
end IntervalSpread.Certificate
end

-- module FarSignChecks
section
namespace IntervalSpread.Certificate
open Expression

/-- Each split separates even and odd powers of one coordinate. -/
def farMask : List (Fin 4) → Expression → Bool
  | [],e => e.shortMask (e.degree+1) (e.majorant.log2+1)
  | i::is,e =>
    let (even,odd) := parityParts i e
    farMask is even && farMask is odd

theorem farMask_sound (indices : List (Fin 4)) (e : Expression) (h : farMask indices e=true)
    (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤e.value v := by
  induction indices generalizing e v with
  | nil =>
    exact compressed_mask_certified (Nat.lt_succ_self _) Nat.lt_log2_self h v hv
  | cons i is ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact nonneg_of_parity i e (fun w hw => ⟨ih _ a _ hw,ih _ b _ hw⟩) v hv

end IntervalSpread.Certificate
end

-- module FarPrimitive
section
namespace IntervalSpread.Certificate
open Expression FourFace
noncomputable section

def cubicNormExpr (B k l u v p : Expression) : Expression :=
  let vs := v+p*B
  let us := u-p*k
  u*(us*(us+vs*B)+vs*(vs*k+p*l))+p*l*(v*(us+vs*B)+p*(vs*k+p*l))-vs*l*(v*vs-p*us)

theorem cubicNorm_value (B k l u v p : Expression) (z : Fin 4 → ℝ) :
    (cubicNormExpr B k l u v p).value z =
    cubicNorm (B.value z) (k.value z) (l.value z) (u.value z) (v.value z) (p.value z) := by
  simp [cubicNormExpr,cubicNorm]

def scaledNormExpr (q h a B C E S H : Expression) : Expression :=
  let k := q^2*(a*C-4*h*E)
  let l := q^3*((4*h*B-a^2)*E-h*C^2)
  let b := q*B
  let u := S*(H+2*b)+h*(b^2-4*k)
  cubicNormExpr b k l u (2*(S+h*b)) (-3*h)

theorem scaledNorm_value (q h a B C E S H : Expression) (z : Fin 4 → ℝ) :
    (scaledNormExpr q h a B C E S H).value z =
    scaledNorm (q.value z) (h.value z) (a.value z) (B.value z) (C.value z) (E.value z)
      (S.value z) (H.value z) := by
  simp [scaledNormExpr,scaledNorm,cubicNorm_value,Expression.value]

def primitiveRaw (single cap : Bool) (x y z w D g : Expression) : Expression :=
  let c := x+y+z+w
  let h := 4*D-c
  let q := if cap then D else 1
  let v0 := if cap then h else 1
  let a := 20*(D*c-h*(x+w))
  let B := 400*(-(x*y+x*z+y*w)*D+z*w*(D-h)+(if single then 0 else x*w*(h-2*D)))
  let C := 8000*w*(x*z*h-y*z*D+(if single then -(x*z*D) else x*(y-2*z)*D))
  let E := 160000*x*y*z*w*D
  let H := q*400*(D^2*c+2*D*c*(x+w)-h*(x+w)^2)-101*v0*c*g^2
  let S := 1600*c*D^3*q-101*h*v0*c*g^2
  scaledNormExpr q h a B C E S H

def primitiveReal (single cap : Bool) (x y z w D g : ℝ) : ℝ :=
  let c := x+y+z+w
  let h := 4*D-c
  let q := if cap then D else 1
  let v0 := if cap then h else 1
  let a := 20*(D*c-h*(x+w))
  let B := 400*(-(x*y+x*z+y*w)*D+z*w*(D-h)+(if single then 0 else x*w*(h-2*D)))
  let C := 8000*w*(x*z*h-y*z*D+(if single then -(x*z*D) else x*(y-2*z)*D))
  let E := 160000*x*y*z*w*D
  let H := q*400*(D^2*c+2*D*c*(x+w)-h*(x+w)^2)-101*v0*c*g^2
  let S := 1600*c*D^3*q-101*h*v0*c*g^2
  scaledNorm q h a B C E S H

theorem primitiveRaw_value (s cap : Bool) (x y z w D g : Expression) (v : Fin 4 → ℝ) :
    (primitiveRaw s cap x y z w D g).value v =
      primitiveReal s cap (x.value v) (y.value v) (z.value v) (w.value v) (D.value v) (g.value v) := by
  cases s <;> cases cap <;> simp [primitiveRaw,primitiveReal,scaledNorm_value,Expression.value]

theorem primitive_identity (s cap : Bool) (x y z w D g : ℝ) :
    farReal s cap x y z w D g 0 = (if cap then D else 1)^6*(4*D-(x+y+z+w))^3*
      primitiveReal s cap x y z w D g := by
  let c := x+y+z+w
  let h := 4*D-c
  let q := if cap then D else 1
  let v0 := if cap then h else 1
  let a := 20*(D*c-h*(x+w))
  let B := 400*(-(x*y+x*z+y*w)*D+z*w*(D-h)+(if s then 0 else x*w*(h-2*D)))
  let C := 8000*w*(x*z*h-y*z*D+(if s then -(x*z*D) else x*(y-2*z)*D))
  let E := 160000*x*y*z*w*D
  let H := q*400*(D^2*c+2*D*c*(x+w)-h*(x+w)^2)-101*v0*c*g^2
  let S := 1600*c*D^3*q-101*h*v0*c*g^2
  have loss : S-q*a^2=h*H := by dsimp [S,H,a,h]; ring
  have e1 : 20*q^1*farA1 s x y z w h D=q*a := by dsimp [a,farA1,c]; ring
  have e2 : 400*q^2*farA2 s x y z w h D=q^2*h*B := by
    cases s <;> simp [B,farA2] <;> ring
  have e3 : 8000*q^3*farA3 s x y z w h D=q^3*h^2*C := by
    cases s <;> simp [C,farA3] <;> ring
  have e4 : 160000*q^4*farA4 s x y z w h D=q^4*h^3*E := by dsimp [E,farA4]; ring
  have es : farS cap c h D g=q*S := by cases cap <;> simp [farS,S,q,v0] <;> ring
  change QuarticGap.shift0 _ _ _ _ (farS cap c h D g) = q^6*h^3*scaledNorm q h a B C E S H
  rw [e1,e2,e3,e4,es]
  exact shift0_norm _ _ _ _ _ _ _ _ loss

def primitiveRow (s cap : Bool) (r : MassData ChartRow) : Expression :=
  let m := r.map (ChartRow.affine Expression.variableAt)
  primitiveRaw s cap m.x m.y m.p m.z m.w m.gap

def rowB (r : MassData ChartRow) : Expression :=
  let m := r.map (ChartRow.affine Expression.variableAt)
  4*m.w-(m.x+m.y+m.p+m.z)

theorem farRow_of_primitive (s cap : Bool) (r : MassData ChartRow)
    (ok : farMask [] (rowB r)=true)
    (check : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤(primitiveRow s cap r).value v)
    (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤(farRowExpr s cap r 0).value v := by
  have b := farMask_sound [] _ ok v hv
  have p := check v hv
  simp [rowB,MassData.map,row_value,Expression.value] at b
  simp only [primitiveRow,MassData.map,primitiveRaw_value,row_value] at p
  rw [farRowExpr_value,primitive_identity]
  apply mul_nonneg _ p
  exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr b) _)

end
end IntervalSpread.Certificate
end

-- module FarScalarBatch
section
namespace IntervalSpread.Certificate
open Expression FourFace

def scalarCell (s cap : Bool) (r : MassData ChartRow) : Bool :=
  let e := primitiveRow s cap r
  let W : Fin 4 → ℕ := ![1,297,3054,3212]
  let k := e.majorant.log2 / 2 + 2
  farMask [] (rowB r) &&
    (decide (e.degree≤21 ∧ 0<k ∧ e.majorant<2^(2*k-1) ∧ weightedDeg W e<2*33727) &&
    twoScalarMask e W k 33727)

theorem scalarCell_range (f : FarFamily) (i : ℕ) (ok : scalarCell f.singleFace f.extraFactor (chartAt f i)=true) :
    RangeSigns f i (i+1) := by
  intro j lo hi v hv
  have eq : (j:ℕ)=i := by omega
  subst i
  have same : chartAt f (j:ℕ)=f.catalogue[j] := by simp [chartAt_get,j.isLt]
  rw [←same]
  obtain ⟨bd,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨deg,pos,size,len⟩ := of_decide_eq_true bounds
  apply farRow_of_primitive _ _ _ bd _ v hv
  exact twoScalar_sound four_sep_21 deg pos size len test

end IntervalSpread.Certificate
end

-- module FarCapScalar + batch range helpers (installed from r9 speed trial)

-- module FarCapScalar
section
namespace IntervalSpread.Certificate
open Expression FourFace

def capCell (s cap : Bool) (r : MassData ChartRow) : Bool :=
  let e := primitiveRow s cap r
  let k := e.majorant.log2/2+2
  farMask [] (rowB r) &&
    (decide (e.degree<2*(13+1) ∧ 0<k ∧ e.majorant<2^(2*k-1)) &&
     decide (∀ a b c d : Bool, parityWeightTest e ![1,78,795,840] k (840*13+1) a b c d=true))

theorem capCell_range (f : FarFamily) (i : ℕ) (ok : capCell f.singleFace f.extraFactor (chartAt f i)=true) :
    RangeSigns f i (i+1) := by
  intro j lo hi v hv
  have eq : (j:ℕ)=i := by omega
  subst i
  have same : chartAt f (j:ℕ)=f.catalogue[j] := by simp [chartAt_get,j.isLt]
  rw [←same]
  obtain ⟨bd,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨deg,pos,size⟩ := of_decide_eq_true bounds
  apply farRow_of_primitive _ _ _ bd _ v hv
  exact parityWeight_sound _ _ 840 13 _ four_sep_13 (by decide) deg pos size (of_decide_eq_true test)

end IntervalSpread.Certificate
end


namespace IntervalSpread.Certificate
open FourFace

/-- Check a consecutive block of the catalogue in a single kernel reduction. -/
theorem range_of_all {f : FarFamily} (a n : ℕ) (test : ℕ → Bool)
    (sound : ∀ i, test i = true → RangeSigns f i (i+1))
    (ok : (List.range' a n).all test = true) : RangeSigns f a (a+n) := by
  intro i lo hi
  have mem : (i:ℕ) ∈ List.range' a n :=
    List.mem_range'.2 ⟨i.val-a, by omega, by simp only [one_mul]; omega⟩
  exact sound i ((List.all_eq_true.mp ok) _ mem) i le_rfl (Nat.lt_succ_self _)

theorem scalar_range (f : FarFamily) (a n : ℕ)
    (ok : (List.range' a n).all (fun i =>
      scalarCell f.singleFace f.extraFactor (chartAt f i)) = true) :
    RangeSigns f a (a+n) :=
  range_of_all a n _ (scalarCell_range f) ok

theorem cap_range (a n : ℕ)
    (ok : (List.range' a n).all (fun i =>
      capCell FarFamily.cap.singleFace FarFamily.cap.extraFactor (chartAt .cap i)) = true) :
    RangeSigns .cap a (a+n) :=
  range_of_all a n _ (capCell_range .cap) ok

end IntervalSpread.Certificate
