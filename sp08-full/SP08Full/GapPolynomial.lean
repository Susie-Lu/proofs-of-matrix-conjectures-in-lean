import MidTable

open RightCore (quadratic rayleigh_bounds spectrum_extremes)
open RightSpread (fiveQuotient fiveMassVector fiveMask fiveQuotient_symm)

/-! # The gap polynomial and the energy test for its largest root -/

/-! ## Four Face Polynomial -/
section
namespace IntervalSpread.FourFace

noncomputable section

def c1 (single : Bool) (x y z w h : ℝ) : ℝ :=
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

def c4 (single : Bool) (x y z w h : ℝ) : ℝ :=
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

/-! ## Quartic Gap -/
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

noncomputable def coeff5 (a b c d : ℝ) : ℝ :=
  - 3 * a^2 + 8 * b

noncomputable def coeff6 (a b c d : ℝ) : ℝ :=
  1

end QuarticGap
end IntervalSpread
end

/-! ## Quartic Gap Shift -/
section
namespace IntervalSpread.QuarticGap

noncomputable def shift0 (a b c d S : ℝ) : ℝ :=
  coeff0 a b c d + coeff1 a b c d * S + coeff2 a b c d * S^2 + coeff3 a b c d * S^3 + coeff4 a b c d * S^4 + coeff5 a b c d * S^5 + coeff6 a b c d * S^6

end IntervalSpread.QuarticGap
end

/-! ## Quartic Gap Scale -/
section
namespace IntervalSpread.QuarticGap

theorem shift0_scale (m a b c d S : ℝ) :
    shift0 (m*a) (m^2*b) (m^3*c) (m^4*d) (m^2*S) = m^12 * shift0 a b c d S := by
  unfold shift0 coeff0 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

end IntervalSpread.QuarticGap
end

/-! ## Four Face Spectrum -/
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
  · simp [rowPencil,rowMatrix,massRow,Matrix.scalar_apply,Matrix.diagonal_apply]
  · intro j h
    simp [rowPencil,rowMatrix,massRow,Matrix.scalar_apply,Matrix.diagonal_apply,Ne.symm h]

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

/-! ## Four Face Extremes -/
section
namespace IntervalSpread.FourFace
open Matrix NLA.Statements.SP08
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

end
end IntervalSpread.FourFace
end

/-! ## Mid Second Gap -/
section
namespace IntervalSpread.FourFace

theorem single_large_gap {M b u v y z S : ℝ} (hM : 0<M) (hb : 0<b) (hB : b<1)
    (hu : u≤M) (huv : v≤u) (hvy : y≤v) (hyz : z≤y)
    (energy : u^2+v^2+y^2+z^2 ≤ (2-b)*M*u-(1-b)*M^2)
    (level : (1+b/4)*M^2≤S)
    (test : 0≤(S-(u-v)^2)*(S-(u-y)^2)*(S-(u-z)^2)*
      (S-(v-y)^2)*(S-(v-z)^2)*(S-(y-z)^2)) : (u-z)^2≤S := by
  let B := b*M
  let h := M-u
  have h0 : 0≤h := sub_nonneg.mpr hu
  have b0 : 0<B := mul_pos hb hM
  have bM : B<M := by dsimp [B]; nlinarith only [mul_lt_mul_of_pos_right hB hM,hM]
  have en : v^2+y^2+z^2≤h*(B-h) := by dsimp [h,B]; nlinarith only [energy]
  have bound : 4*(v^2+y^2+z^2) ≤ B^2 := by nlinarith only [en,sq_nonneg (2*h-B)]
  have lM : M^2<S := by nlinarith only [level,mul_pos hb (sq_pos_of_pos hM)]
  have vZ : (v-z)^2<S := by
    nlinarith only [bound,sq_nonneg (v+z),sq_nonneg y,lM,pow_le_pow_left₀ b0.le bM.le 2,sq_nonneg M]
  have vY := (pow_le_pow_left₀ (sub_nonneg.mpr hvy) (sub_le_sub_left hyz v) 2).trans_lt vZ
  have yZ := (pow_le_pow_left₀ (sub_nonneg.mpr hyz) (sub_le_sub_right hvy z) 2).trans_lt vZ
  have ylo : u-y<M+9*B/80 := by
    by_cases pos : 0≤y
    · linarith
    have ey : 2*y^2≤h*(B-h) := by
      nlinarith only [en,sq_nonneg v, mul_nonneg (show 0≤y-z by linarith) (show 0≤-y-z by linarith)]
    have room : 2*(h+9*B/80)^2 > h*(B-h) := by
      nlinarith only [sq_nonneg (h-11*B/120),sq_pos_of_pos b0]
    by_contra! bad
    have small : h+9*B/80 ≤ -y := by dsimp [h]; linarith
    have sq := pow_le_pow_left₀ (show 0≤h+9*B/80 by positivity) small 2
    nlinarith only [ey,room,sq]
  have boundS : (M+9*B/80)^2<S := by
    have prod := mul_pos b0 (show 0<160*M-81*B by linarith)
    dsimp [B] at prod ⊢
    nlinarith only [prod,level]
  have uY := (pow_lt_pow_left₀ ylo (sub_nonneg.mpr (hvy.trans huv)) (by decide : 2≠0)).trans boundS
  have uV := (pow_le_pow_left₀ (sub_nonneg.mpr huv) (sub_le_sub_left hvy u) 2).trans_lt uY
  by_contra! bad
  have neg : (S-(u-v)^2)*(S-(u-y)^2)*(S-(u-z)^2)*
      (S-(v-y)^2)*(S-(v-z)^2)*(S-(y-z)^2)<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr uV) (sub_pos.mpr uY)) (sub_neg.mpr bad))
        (sub_pos.mpr vY)) (sub_pos.mpr vZ)) (sub_pos.mpr yZ)
  exact (not_lt_of_ge test) neg

end IntervalSpread.FourFace
end

/-! ## Mid Gap Factors -/
section
namespace IntervalSpread.QuarticGap

/-- The product of the two gap factors from a real root to a quadratic pair. -/
def pairGap (t s p S : ℝ) := (t^2-t*s+p-S)^2-S*(s^2-4*p)

private def pairSum (t s p : ℝ) := 2*t^2-2*t*s+s^2-2*p
private def pairProd (t s p : ℝ) := (t^2-t*s+p)^2

set_option maxHeartbeats 1800000 in
private theorem pair_coeff0 (u z s p : ℝ) : coeff0 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2)*(-(s^2-4*p))*(pairProd u s p)*(pairProd z s p) := by
  unfold coeff0 pairProd <;> ring

set_option maxHeartbeats 1800000 in
private theorem pair_coeff1 (u z s p : ℝ) : coeff1 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2)*(-(s^2-4*p))*(pairProd u s p)*(-(pairSum z s p)) + (-(u-z)^2)*(-(s^2-4*p))*(-(pairSum u s p))*(pairProd z s p) + (-(u-z)^2)*(pairProd u s p)*(pairProd z s p) + (-(s^2-4*p))*(pairProd u s p)*(pairProd z s p) := by
  unfold coeff1 pairProd pairSum <;> ring

set_option maxHeartbeats 1800000 in
private theorem pair_coeff2 (u z s p : ℝ) : coeff2 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2)*(-(s^2-4*p))*(pairProd u s p) + (-(u-z)^2)*(-(s^2-4*p))*(-(pairSum u s p))*(-(pairSum z s p)) + (-(u-z)^2)*(-(s^2-4*p))*(pairProd z s p) + (-(u-z)^2)*(pairProd u s p)*(-(pairSum z s p)) + (-(u-z)^2)*(-(pairSum u s p))*(pairProd z s p) + (-(s^2-4*p))*(pairProd u s p)*(-(pairSum z s p)) + (-(s^2-4*p))*(-(pairSum u s p))*(pairProd z s p) + (pairProd u s p)*(pairProd z s p) := by
  unfold coeff2 pairProd pairSum <;> ring

set_option maxHeartbeats 1800000 in
private theorem pair_coeff3 (u z s p : ℝ) : coeff3 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2)*(-(s^2-4*p))*(-(pairSum u s p)) + (-(u-z)^2)*(-(s^2-4*p))*(-(pairSum z s p)) + (-(u-z)^2)*(pairProd u s p) + (-(u-z)^2)*(-(pairSum u s p))*(-(pairSum z s p)) + (-(u-z)^2)*(pairProd z s p) + (-(s^2-4*p))*(pairProd u s p) + (-(s^2-4*p))*(-(pairSum u s p))*(-(pairSum z s p)) + (-(s^2-4*p))*(pairProd z s p) + (pairProd u s p)*(-(pairSum z s p)) + (-(pairSum u s p))*(pairProd z s p) := by
  unfold coeff3 pairProd pairSum <;> ring

set_option maxHeartbeats 1800000 in
private theorem pair_coeff4 (u z s p : ℝ) : coeff4 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2)*(-(s^2-4*p)) + (-(u-z)^2)*(-(pairSum u s p)) + (-(u-z)^2)*(-(pairSum z s p)) + (-(s^2-4*p))*(-(pairSum u s p)) + (-(s^2-4*p))*(-(pairSum z s p)) + (pairProd u s p) + (-(pairSum u s p))*(-(pairSum z s p)) + (pairProd z s p) := by
  unfold coeff4 pairProd pairSum <;> ring

set_option maxHeartbeats 1800000 in
private theorem pair_coeff5 (u z s p : ℝ) : coeff5 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) =
  (-(u-z)^2) + (-(s^2-4*p)) + (-(pairSum u s p)) + (-(pairSum z s p)) := by
  unfold coeff5 pairSum <;> ring

theorem pair_factorization (u z s p S : ℝ) :
    shift0 (u+z+s) (u*z+(u+z)*s+p) ((u+z)*p+u*z*s) (u*z*p) S =
    (S-(u-z)^2)*(S-(s^2-4*p))*pairGap u s p S*pairGap z s p S := by
  have aux (t : ℝ) : pairGap t s p S = S^2-pairSum t s p*S+pairProd t s p := by
    unfold pairGap pairSum pairProd
    ring
  rw [shift0,pair_coeff0,pair_coeff1,pair_coeff2,pair_coeff3,pair_coeff4,pair_coeff5,coeff6,aux,aux]
  ring

theorem constant_bound_of_energy {a b c d u z M h S : ℝ}
    (hM : 0<M) (hh : 0<h) (hH : h<1) (zu : z ≤ u)
    (top : u^4-a*u^3+b*u^2-c*u+d=0)
    (bot : z^4-a*z^3+b*z^2-c*z+d=0)
    (range : ∀ t : ℝ, t^4-a*t^3+b*t^2-c*t+d=0 → z ≤ t ∧ t ≤ u)
    (energy : a^2-2*b ≤ (2-h)*M*u-(1-h)*M^2)
    (level : (1+h/4)*M^2 ≤ S) (test : 0 ≤ shift0 a b c d S) : (u-z)^2 ≤ S := by
  have pos : 0<S := (show 0<(1+h/4)*M^2 by positivity).trans_le level
  by_cases same : u=z
  · simpa [same] using pos.le
  let s := a-(u+z)
  let p := b-u*z-(u+z)*s
  have ha : a=u+z+s := by dsimp [s]; ring
  have hb : b=u*z+(u+z)*s+p := by dsimp [p,s]; ring
  have hc : c=(u+z)*p+u*z*s := by
    have hprod : (u-z)*(c-((u+z)*p+u*z*s))=0 := by
      dsimp [p,s]
      linear_combination bot - top
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr same))
  have hd : d=u*z*p := by
    dsimp [p,s] at hc ⊢
    linear_combination top + u*hc
  rw [ha,hb,hc,hd,pair_factorization] at test
  let D := s^2-4*p
  by_cases realPair : 0 ≤ D
  · let v := (s+Real.sqrt D)/2
    let y := (s-Real.sqrt D)/2
    have sv : s=v+y := by dsimp [v,y]; ring
    have pv : p=v*y := by dsimp [v,y]; nlinarith only [Real.sq_sqrt realPair,show D=s^2-4*p from rfl]
    have vy : y ≤ v := by dsimp [v,y]; linarith [Real.sqrt_nonneg D]
    have fact (t : ℝ) : t^4-a*t^3+b*t^2-c*t+d = (t-u)*(t-z)*(t-v)*(t-y) := by
      rw [ha,hb,hc,hd,sv,pv]; ring
    have uv := (range v (by rw [fact]; ring)).2
    have yz := (range y (by rw [fact]; ring)).1
    have energy' : u^2+v^2+y^2+z^2 ≤ (2-h)*M*u-(1-h)*M^2 := by
      rw [ha,hb,sv,pv] at energy
      linarith only [energy]
    have hU : u ≤ M := by
      by_contra! big
      nlinarith only [energy',mul_pos (sub_pos.mpr big) (show 0<u-M+h*M by nlinarith only [big,mul_pos hh hM]), sq_nonneg v,sq_nonneg y,sq_nonneg z]
    apply FourFace.single_large_gap hM hh hH hU uv vy yz energy' level
    have aux (t : ℝ) : pairGap t s p S=(S-(t-v)^2)*(S-(t-y)^2) := by
      rw [pairGap,sv,pv];ring
    rw [aux,aux,sv,pv] at test
    linarith only [test]
  · have dneg : s^2-4*p<0 := lt_of_not_ge realPair
    have pp (t : ℝ) : 0<pairGap t s p S := by
      dsimp [pairGap]
      nlinarith only [sq_nonneg (t^2-t*s+p-S),mul_neg_of_pos_of_neg pos dneg]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left test (pp z)) (pp u))
        (by linarith : 0<S-(s^2-4*p)))

end IntervalSpread.QuarticGap
end
