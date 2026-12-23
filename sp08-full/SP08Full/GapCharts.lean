import GapPolynomial
import CoefficientTests

open RightCore (normSq normSq_eq quadratic rayleigh_bounds spectrum_extremes)
open RightSpread (fiveQuotient fiveMassVector fiveMask fiveQuotient_symm fiveDensity)

/-! # Removing a cubic factor and normalizing the face variables -/

/-! ## Mid Gap Cubic Core -/
section
namespace IntervalSpread.Certificate.CubicGap
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R]

def coeff0 (a1 a2 a3 a4 : R) : R :=
  - 27 * a1^4 * a4^2 + 18 * a1^3 * a2 * a3 * a4 - 4 * a1^3 * a3^3 - 4 * a1^2 * a2^3 * a4 + a1^2 * a2^2 * a3^2 + 144 * a1^2 * a2 * a4^2 - 6 * a1^2 * a3^2 * a4 - 80 * a1 * a2^2 * a3 * a4 + 18 * a1 * a2 * a3^3 - 192 * a1 * a3 * a4^2 + 16 * a2^4 * a4 - 4 * a2^3 * a3^2 - 128 * a2^2 * a4^2 + 144 * a2 * a3^2 * a4 - 27 * a3^4 + 256 * a4^3

def coeff1 (a1 a2 a3 a4 : R) : R :=
  - 9 * a1^4 * a3^2 + 6 * a1^3 * a2^2 * a3 + 18 * a1^3 * a3 * a4 - a1^2 * a2^4 - 6 * a1^2 * a2^2 * a4 + 42 * a1^2 * a2 * a3^2 + 72 * a1^2 * a4^2 - 26 * a1 * a2^3 * a3 - 120 * a1 * a2 * a3 * a4 - 54 * a1 * a3^3 + 4 * a2^5 + 32 * a2^3 * a4 + 18 * a2^2 * a3^2 - 192 * a2 * a4^2 + 216 * a3^2 * a4

def coeff2 (a1 a2 a3 a4 : R) : R :=
  - 6 * a1^5 * a3 + 2 * a1^4 * a2^2 + 6 * a1^4 * a4 + 38 * a1^3 * a2 * a3 - 12 * a1^2 * a2^3 - 32 * a1^2 * a2 * a4 - 25 * a1^2 * a3^2 - 54 * a1 * a2^2 * a3 + 56 * a1 * a3 * a4 + 17 * a2^4 + 24 * a2^2 * a4 + 48 * a2 * a3^2 - 112 * a4^2

def coeff3 (a1 a2 a3 a4 : R) : R :=
  - a1^6 + 8 * a1^4 * a2 + 8 * a1^3 * a3 - 24 * a1^2 * a2^2 - 6 * a1^2 * a4 - 30 * a1 * a2 * a3 + 28 * a2^3 + 16 * a2 * a4 + 26 * a3^2

def coeff4 (a1 a2 a3 a4 : R) : R :=
  3 * a1^4 - 16 * a1^2 * a2 - 2 * a1 * a3 + 22 * a2^2 + 8 * a4

def coeff5 (a1 a2 a3 a4 : R) : R :=
  - 3 * a1^2 + 8 * a2

def coeff6 (a1 a2 a3 a4 : R) : R :=
  1

def shift0 (a1 a2 a3 a4 S : R) : R :=
  coeff0 a1 a2 a3 a4 * S^0 + coeff1 a1 a2 a3 a4 * S^1 + coeff2 a1 a2 a3 a4 * S^2 + coeff3 a1 a2 a3 a4 * S^3 + coeff4 a1 a2 a3 a4 * S^4 + coeff5 a1 a2 a3 a4 * S^5 + coeff6 a1 a2 a3 a4 * S^6

def reduced0 (A H B C D : R) : R :=
  8*A^8*D + 8*A^7*B*C - 16*A^6*H*B*D - 8*A^6*H*C^2 + 16*A^6*B^3 + 74*A^5*H^2*C*D - 48*A^5*H*B^2*C - 67*A^4*H^3*D^2 + 18*A^4*H^2*B^2*D + 90*A^4*H^2*B*C^2 + 16*A^4*H*B^4 - 102*A^3*H^3*B*C*D - 58*A^3*H^3*C^3 - 26*A^3*H^2*B^3*C - 48*A^2*H^4*B*D^2 + 210*A^2*H^4*C^2*D + 28*A^2*H^3*B^3*D + 19*A^2*H^3*B^2*C^2 + 4*A^2*H^2*B^5 - 192*A*H^5*C*D^2 - 80*A*H^4*B^2*C*D + 18*A*H^4*B*C^3 + 256*H^6*D^3 - 128*H^5*B^2*D^2 + 144*H^5*B*C^2*D - 27*H^5*C^4 + 16*H^4*B^4*D - 4*H^4*B^3*C^2

def reduced1 (A H B C D : R) : R :=
  4*A^7*C + 26*A^6*H*D + 20*A^6*B^2 - 14*A^5*H*B*C - 16*A^4*H^2*B*D + 19*A^4*H^2*C^2 + 60*A^4*H*B^3 + 130*A^3*H^3*C*D - 102*A^3*H^2*B^2*C - 152*A^2*H^4*D^2 + 42*A^2*H^3*B^2*D + 138*A^2*H^3*B*C^2 + 33*A^2*H^2*B^4 - 120*A*H^4*B*C*D - 54*A*H^4*C^3 - 26*A*H^3*B^3*C - 192*H^5*B*D^2 + 216*H^5*C^2*D + 32*H^4*B^3*D + 18*H^4*B^2*C^2 + 4*H^3*B^5

def reduced2 (A H B C D : R) : R :=
  8*A^6*B + 6*A^5*H*C + 36*A^4*H^2*D + 62*A^4*H*B^2 - 52*A^3*H^2*B*C + 16*A^2*H^3*B*D + 53*A^2*H^3*C^2 + 72*A^2*H^2*B^3 + 56*A*H^4*C*D - 54*A*H^3*B^2*C - 112*H^5*D^2 + 24*H^4*B^2*D + 48*H^4*B*C^2 + 17*H^3*B^4

def reduced3 (A H B C D : R) : R :=
  A^6 + 24*A^4*H*B + 26*A^2*H^3*D + 64*A^2*H^2*B^2 - 30*A*H^3*B*C + 16*H^4*B*D + 26*H^4*C^2 + 28*H^3*B^3

def reduced4 (A H B C D : R) : R :=
  3*A^4 + 24*A^2*H*B - 2*A*H^2*C + 8*H^3*D + 22*H^2*B^2

def reduced5 (A H B C D : R) : R :=
  3*A^2 + 8*H*B

def reduced6 (A H B C D : R) : R :=
  1

private theorem center0 (A H B C D : R) :
    1*coeff0 A (H*B) (H^2*C) (H^3*D)*A^0 + 1*coeff1 A (H*B) (H^2*C) (H^3*D)*A^2 + 1*coeff2 A (H*B) (H^2*C) (H^3*D)*A^4 + 1*coeff3 A (H*B) (H^2*C) (H^3*D)*A^6 + 1*coeff4 A (H*B) (H^2*C) (H^3*D)*A^8 + 1*coeff5 A (H*B) (H^2*C) (H^3*D)*A^10 + 1*coeff6 A (H*B) (H^2*C) (H^3*D)*A^12 = H^3 * reduced0 A H B C D := by
  unfold reduced0 coeff0 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

private theorem center1 (A H B C D : R) :
    1*coeff1 A (H*B) (H^2*C) (H^3*D)*A^0 + 2*coeff2 A (H*B) (H^2*C) (H^3*D)*A^2 + 3*coeff3 A (H*B) (H^2*C) (H^3*D)*A^4 + 4*coeff4 A (H*B) (H^2*C) (H^3*D)*A^6 + 5*coeff5 A (H*B) (H^2*C) (H^3*D)*A^8 + 6*coeff6 A (H*B) (H^2*C) (H^3*D)*A^10 = H^2 * reduced1 A H B C D := by
  unfold reduced1 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

private theorem center2 (A H B C D : R) :
    1*coeff2 A (H*B) (H^2*C) (H^3*D)*A^0 + 3*coeff3 A (H*B) (H^2*C) (H^3*D)*A^2 + 6*coeff4 A (H*B) (H^2*C) (H^3*D)*A^4 + 10*coeff5 A (H*B) (H^2*C) (H^3*D)*A^6 + 15*coeff6 A (H*B) (H^2*C) (H^3*D)*A^8 = H^1 * reduced2 A H B C D := by
  unfold reduced2 coeff2 coeff3 coeff4 coeff5 coeff6
  ring

private theorem center3 (A H B C D : R) :
    1*coeff3 A (H*B) (H^2*C) (H^3*D)*A^0 + 4*coeff4 A (H*B) (H^2*C) (H^3*D)*A^2 + 10*coeff5 A (H*B) (H^2*C) (H^3*D)*A^4 + 20*coeff6 A (H*B) (H^2*C) (H^3*D)*A^6 = H^0 * reduced3 A H B C D := by
  unfold reduced3 coeff3 coeff4 coeff5 coeff6
  ring

private theorem center4 (A H B C D : R) :
    1*coeff4 A (H*B) (H^2*C) (H^3*D)*A^0 + 5*coeff5 A (H*B) (H^2*C) (H^3*D)*A^2 + 15*coeff6 A (H*B) (H^2*C) (H^3*D)*A^4 = H^0 * reduced4 A H B C D := by
  unfold reduced4 coeff4 coeff5 coeff6
  ring

private theorem center5 (A H B C D : R) :
    1*coeff5 A (H*B) (H^2*C) (H^3*D)*A^0 + 6*coeff6 A (H*B) (H^2*C) (H^3*D)*A^2 = H^0 * reduced5 A H B C D := by
  unfold reduced5 coeff5 coeff6
  ring

private theorem center6 (A H B C D : R) :
    1*coeff6 A (H*B) (H^2*C) (H^3*D)*A^0 = H^0 * reduced6 A H B C D := by
  unfold reduced6 coeff6
  ring

private theorem weight0 (a b c d q : R) : coeff0 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^12 * coeff0 a b c d := by
  unfold coeff0
  ring

private theorem weight1 (a b c d q : R) : coeff1 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^10 * coeff1 a b c d := by
  unfold coeff1
  ring

private theorem weight2 (a b c d q : R) : coeff2 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^8 * coeff2 a b c d := by
  unfold coeff2
  ring

private theorem weight3 (a b c d q : R) : coeff3 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^6 * coeff3 a b c d := by
  unfold coeff3
  ring

private theorem weight4 (a b c d q : R) : coeff4 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^4 * coeff4 a b c d := by
  unfold coeff4
  ring

private theorem weight5 (a b c d q : R) : coeff5 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^2 * coeff5 a b c d := by
  unfold coeff5
  ring

private theorem weight6 (a b c d q : R) : coeff6 (q*a) (q^2*b) (q^3*c) (q^4*d) = q^0 * coeff6 a b c d := by
  unfold coeff6
  ring

def homogeneousReduced (A H B C D q U : R) : R :=
  q^6 * H^0 * U^0 * reduced0 A H B C D + q^5 * H^0 * U^1 * reduced1 A H B C D + q^4 * H^0 * U^2 * reduced2 A H B C D + q^3 * H^0 * U^3 * reduced3 A H B C D + q^2 * H^1 * U^4 * reduced4 A H B C D + q^1 * H^2 * U^5 * reduced5 A H B C D + q^0 * H^3 * U^6 * reduced6 A H B C D

theorem shift0_homogeneous_cubic (A H B C D q U : R) :
    shift0 (q*A) (q^2*(H*B)) (q^3*(H^2*C)) (q^4*(H^3*D)) (q*(q*A^2+H*U)) =
      q^6*H^3*homogeneousReduced A H B C D q U := by
  calc
    _ = q^6 * (q^6 * (H*U)^0*(1*coeff0 A (H*B) (H^2*C) (H^3*D)*A^0 + 1*coeff1 A (H*B) (H^2*C) (H^3*D)*A^2 + 1*coeff2 A (H*B) (H^2*C) (H^3*D)*A^4 + 1*coeff3 A (H*B) (H^2*C) (H^3*D)*A^6 + 1*coeff4 A (H*B) (H^2*C) (H^3*D)*A^8 + 1*coeff5 A (H*B) (H^2*C) (H^3*D)*A^10 + 1*coeff6 A (H*B) (H^2*C) (H^3*D)*A^12) + q^5 * (H*U)^1*(1*coeff1 A (H*B) (H^2*C) (H^3*D)*A^0 + 2*coeff2 A (H*B) (H^2*C) (H^3*D)*A^2 + 3*coeff3 A (H*B) (H^2*C) (H^3*D)*A^4 + 4*coeff4 A (H*B) (H^2*C) (H^3*D)*A^6 + 5*coeff5 A (H*B) (H^2*C) (H^3*D)*A^8 + 6*coeff6 A (H*B) (H^2*C) (H^3*D)*A^10) + q^4 * (H*U)^2*(1*coeff2 A (H*B) (H^2*C) (H^3*D)*A^0 + 3*coeff3 A (H*B) (H^2*C) (H^3*D)*A^2 + 6*coeff4 A (H*B) (H^2*C) (H^3*D)*A^4 + 10*coeff5 A (H*B) (H^2*C) (H^3*D)*A^6 + 15*coeff6 A (H*B) (H^2*C) (H^3*D)*A^8) + q^3 * (H*U)^3*(1*coeff3 A (H*B) (H^2*C) (H^3*D)*A^0 + 4*coeff4 A (H*B) (H^2*C) (H^3*D)*A^2 + 10*coeff5 A (H*B) (H^2*C) (H^3*D)*A^4 + 20*coeff6 A (H*B) (H^2*C) (H^3*D)*A^6) + q^2 * (H*U)^4*(1*coeff4 A (H*B) (H^2*C) (H^3*D)*A^0 + 5*coeff5 A (H*B) (H^2*C) (H^3*D)*A^2 + 15*coeff6 A (H*B) (H^2*C) (H^3*D)*A^4) + q^1 * (H*U)^5*(1*coeff5 A (H*B) (H^2*C) (H^3*D)*A^0 + 6*coeff6 A (H*B) (H^2*C) (H^3*D)*A^2) + q^0 * (H*U)^6*(1*coeff6 A (H*B) (H^2*C) (H^3*D)*A^0)) := by
      unfold shift0
      rw [weight0, weight1, weight2, weight3, weight4, weight5, weight6]
      ring
    _ = _ := by
      rw [center0, center1, center2, center3, center4, center5, center6]
      unfold homogeneousReduced
      ring

end IntervalSpread.Certificate.CubicGap
end

/-! ## Mid Gap Norm -/
section
namespace IntervalSpread.Certificate.CubicGap
variable {R : Type*} [CommRing R]

/-- Norm of L X² + M X + N modulo X³ + u X² + v X + w. -/
def cubicNorm (u v w L M N : R) : R :=
  let H := M-u*L
  let J := N-v*L
  let K := J-u*H
  let I := v*H+w*L
  N*(J*K+H*I) + w*(L*(M*K+L*I)-H*(M*H-L*J))

def normReduced (A h B C E q U : R) : R :=
  let F := A^2
  let T := q*F+h*U
  let Q := q^2
  let v := A*C-4*h*E
  let w := E*(4*h*B-F)-h*C^2
  let L := -3*h*Q
  let M := 2*q*(T+q*h*B)
  let N := T*(U+2*q*B)+h*Q*(B^2-4*A*C+16*h*E)
  cubicNorm (-B) v w L M N

set_option maxHeartbeats 3000000 in
theorem normReduced_eq (A h B C E q U : R) :
    normReduced A h B C E q U = homogeneousReduced A h B C E q U := by
  unfold normReduced cubicNorm homogeneousReduced reduced0 reduced1 reduced2 reduced3 reduced4 reduced5 reduced6
  ring

end IntervalSpread.Certificate.CubicGap
end

/-! ## Mid Cubic Expression -/
section
namespace IntervalSpread.Certificate.CubicGap
open Expression

variable {R : Type*} [CommRing R]
theorem va (v : Fin 4 → R) (a b : Expression) : (a+b).value v = a.value v+b.value v := rfl
theorem vm (v : Fin 4 → R) (a b : Expression) : (a*b).value v = a.value v*b.value v := rfl
theorem vn (v : Fin 4 → R) (a : Expression) : (-a).value v = -a.value v := rfl
theorem vs (v : Fin 4 → R) (a b : Expression) : (a-b).value v = a.value v-b.value v := by
  change a.value v + -b.value v = _
  rw [sub_eq_add_neg]
theorem vp (v : Fin 4 → R) (a : Expression) (n : ℕ) : (a^n).value v = (a.value v)^n := by
  induction n with
  | zero =>
    change ((1:ℕ):R) = (a.value v)^0
    simp
  | succ n ih => change (a^n).value v * a.value v = _; rw [ih,pow_succ]

@[simp] theorem valueLit1 (v : Fin 4 → R) : (1 : Expression).value v = (1 : R) := by
  change ((1:ℕ):R) = _
  norm_num
@[simp] theorem valueLit2 (v : Fin 4 → R) : (2 : Expression).value v = (2 : R) := by
  change ((2:ℕ):R) = _
  norm_num
@[simp] theorem valueLit4 (v : Fin 4 → R) : (4 : Expression).value v = (4 : R) := by
  change ((4:ℕ):R) = _
  norm_num
@[simp] theorem valueLit20 (v : Fin 4 → R) : (20 : Expression).value v = (20 : R) := by
  change ((20:ℕ):R) = _
  norm_num
@[simp] theorem valueLit52 (v : Fin 4 → R) : (52 : Expression).value v = (52 : R) := by
  change ((52:ℕ):R) = _
  norm_num
@[simp] theorem valueLit93 (v : Fin 4 → R) : (93 : Expression).value v = (93 : R) := by
  change ((93:ℕ):R) = _
  norm_num
@[simp] theorem valueLit111 (v : Fin 4 → R) : (111 : Expression).value v = (111 : R) := by
  change ((111:ℕ):R) = _
  norm_num
@[simp] theorem valueLit400 (v : Fin 4 → R) : (400 : Expression).value v = (400 : R) := by
  change ((400:ℕ):R) = _
  norm_num
@[simp] theorem valueLit800 (v : Fin 4 → R) : (800 : Expression).value v = (800 : R) := by
  change ((800:ℕ):R) = _
  norm_num
@[simp] theorem valueLit8000 (v : Fin 4 → R) : (8000 : Expression).value v = (8000 : R) := by
  change ((8000:ℕ):R) = _
  norm_num
@[simp] theorem valueLit160000 (v : Fin 4 → R) : (160000 : Expression).value v = (160000 : R) := by
  change ((160000:ℕ):R) = _
  norm_num

theorem evalN {R : Type*} [CommRing R] (v : Fin 4 → R) (n : ℕ) :
    (Expression.number n).value v = (n:R) := rfl
def normE0 (u v w L M N : Expression) : Expression :=
  let H := M-u*L
  let J := N-v*L
  let K := J-u*H
  let I := v*H+w*L
  N*(J*K+H*I) + w*(L*(M*K+L*I)-H*(M*H-L*J))

theorem normE0_eq {R : Type*} [CommRing R] (f : Fin 4 → R) (u v w L M N : Expression) :
    (normE0 u v w L M N).value f = cubicNorm (u.value f) (v.value f) (w.value f) (L.value f) (M.value f) (N.value f) := by
  simp only [normE0,cubicNorm,va,vm,vn,vs,vp,evalN]
  <;> push_cast <;> rfl

def normE (A h B C E q U : Expression) : Expression :=
  let F := A^2
  let T := q*F+h*U
  let Q := q^2
  let v := A*C-(.number 4)*h*E
  let w := E*((.number 4)*h*B-F)-h*C^2
  let L := -(.number 3)*h*Q
  let M := (.number 2)*q*(T+q*h*B)
  let N := T*(U+(.number 2)*q*B)+h*Q*(B^2-(.number 4)*A*C+(.number 16)*h*E)
  normE0 (-B) v w L M N

theorem normE_eq {R : Type*} [CommRing R] (f : Fin 4 → R) (A h B C E q U : Expression) :
    (normE A h B C E q U).value f = normReduced (A.value f) (h.value f) (B.value f) (C.value f) (E.value f) (q.value f) (U.value f) := by
  simp only [normE,normReduced,va,vm,vn,vs,vp,evalN,normE0_eq]
  <;> push_cast <;> rfl

end IntervalSpread.Certificate.CubicGap
end

/-! ## Mid Cubic Faces -/
section
namespace IntervalSpread.Certificate.CubicGap
open Expression
variable {R : Type*} [CommRing R]

def quotientFace (single cap : Bool) (x y z w den delta : Expression) : Expression :=
  let c := x+y+z+w
  let h := 4*den-c
  let A := 20*(c*den-(x+w)*h)
  let B := 400*(if single then -x*y*den-x*z*den-y*w*den-z*w*h+z*w*den
    else -x*y*den-x*z*den+x*w*h-2*x*w*den-y*w*den-z*w*h+z*w*den)
  let C := 8000*(if single then x*z*w*h-x*z*w*den-y*z*w*den
    else x*y*w*den+x*z*w*h-2*x*z*w*den-y*z*w*den)
  let E := 160000*x*y*z*w*den
  let q := if cap then den else 1
  let U := q*(400*c*den^2+800*c*den*(x+w)-400*h*(x+w)^2)-(if cap then 93*den+52*h else 111)*c*delta^2
  normE A h B C E q U

def quotientScalar (single cap : Bool) (x y z w den delta : R) : R :=
  let c := x+y+z+w
  let h := 4*den-c
  let A := 20*(c*den-(x+w)*h)
  let B := 400*(if single then -x*y*den-x*z*den-y*w*den-z*w*h+z*w*den
    else -x*y*den-x*z*den+x*w*h-2*x*w*den-y*w*den-z*w*h+z*w*den)
  let C := 8000*(if single then x*z*w*h-x*z*w*den-y*z*w*den
    else x*y*w*den+x*z*w*h-2*x*z*w*den-y*z*w*den)
  let E := 160000*x*y*z*w*den
  let q := if cap then den else 1
  let U := q*(400*c*den^2+800*c*den*(x+w)-400*h*(x+w)^2)-(if cap then 93*den+52*h else 111)*c*delta^2
  homogeneousReduced A h B C E q U

theorem quotientFace_value (v : Fin 4 → R) (s cap : Bool) (x y z w den delta : Expression) :
    (quotientFace s cap x y z w den delta).value v = quotientScalar s cap (x.value v) (y.value v)
      (z.value v) (w.value v) (den.value v) (delta.value v) := by
  cases s <;> cases cap <;> simp only [quotientFace,quotientScalar,normE_eq,normReduced_eq,va,vm,vn,vs,vp,ite_true,
    ite_false,Bool.false_eq_true] <;> first | rfl | simp

def rawScalar (single edgeCap : Bool) (x y z w D delta : R) : R :=
  let c := x+y+z+w
  let h := 4*D-c
  let unit := if edgeCap then D else 1
  let S := if edgeCap then 1600*c*D^5-(93*D+52*h)*h*c*D*delta^2 else 1600*c*D^3-111*h*c*delta^2
  let a1 := (20 : R)*unit^1*(- x * h + x * D + y * D + z * D - w * h + w * D)
  let a2 := (400 : R)*unit^2*(if single then - x * y * h * D - x * z * h * D - y * w * h * D - z * w * h^2 + z * w * h * D else - x * y * h * D - x * z * h * D + x * w * h^2 - 2 * x * w * h * D - y * w * h * D - z * w * h^2 + z * w * h * D)
  let a3 := (8000 : R)*unit^3*(if single then x * z * w * h^3 - x * z * w * h^2 * D - y * z * w * h^2 * D else x * y * w * h^2 * D + x * z * w * h^3 - 2 * x * z * w * h^2 * D - y * z * w * h^2 * D)
  let a4 := (160000 : R)*unit^4*(x * y * z * w * h^3 * D)
  shift0 a1 a2 a3 a4 S

theorem factor_both (s cap : Bool) (x y z w den delta : R) :
    rawScalar s cap x y z w den delta =
      (if cap then den else 1)^6 * (4*den-(x+y+z+w))^3 * quotientScalar s cap x y z w den delta := by
  cases s <;> cases cap <;> simp only [rawScalar,quotientScalar,ite_true,ite_false,Bool.false_eq_true] <;>
    rw [←shift0_homogeneous_cubic] <;> congr 1 <;> ring

end IntervalSpread.Certificate.CubicGap
end

/-! ## Far Chart Scale -/
section
namespace IntervalSpread.Certificate
open Expression
noncomputable section

def farA1 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  - x * h + x * D + y * D + z * D - w * h + w * D

def farA2 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  if single then - x * y * h * D - x * z * h * D - y * w * h * D - z * w * h^2 + z * w * h * D else - x * y * h * D - x * z * h * D + x * w * h^2 - 2 * x * w * h * D - y * w * h * D - z * w * h^2 + z * w * h * D

def farA3 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  if single then x * z * w * h^3 - x * z * w * h^2 * D - y * z * w * h^2 * D else x * y * w * h^2 * D + x * z * w * h^3 - 2 * x * z * w * h^2 * D - y * z * w * h^2 * D

def farA4 (single : Bool) (x y z w h D : ℝ) : ℝ :=
  x * y * z * w * h^3 * D

def farS (edge : Bool) (c h D δ : ℝ) : ℝ :=
  if edge then 1600*c*D^5-(93*D+52*h)*h*c*D*δ^2 else 1600*c*D^3-111*h*c*δ^2

theorem farA1_scale (s : Bool) (x y z w h D : ℝ) (hD : D ≠ 0) :
    farA1 s x y z w h D = (D^2)^1 * FourFace.c1 s (x/D) (y/D) (z/D) (w/D) (h/D) := by
  cases s <;> simp [farA1, FourFace.c1] <;> field_simp [hD] <;> ring

theorem farA2_scale (s : Bool) (x y z w h D : ℝ) (hD : D ≠ 0) :
    farA2 s x y z w h D = (D^2)^2 * FourFace.c2 s (x/D) (y/D) (z/D) (w/D) (h/D) := by
  cases s <;> simp [farA2, FourFace.c2] <;> field_simp [hD] <;> ring

theorem farA3_scale (s : Bool) (x y z w h D : ℝ) (hD : D ≠ 0) :
    farA3 s x y z w h D = (D^2)^3 * FourFace.c3 s (x/D) (y/D) (z/D) (w/D) (h/D) := by
  cases s <;> simp [farA3, FourFace.c3] <;> field_simp [hD] <;> ring

theorem farA4_scale (s : Bool) (x y z w h D : ℝ) (hD : D ≠ 0) :
    farA4 s x y z w h D = (D^2)^4 * FourFace.c4 s (x/D) (y/D) (z/D) (w/D) (h/D) := by
  cases s <;> simp [farA4, FourFace.c4] <;> field_simp [hD] <;> ring

theorem farS_scale (edge : Bool) (c h D δ : ℝ) (hD : D ≠ 0) :
    farS edge c h D δ = (20*D^2*(if edge then D else 1))^2 *
      (4*(c/D)-(111/400)*(h/D)*(c/D)*(δ/D)^2*(if edge then (93+52*(h/D))/111 else 1)) := by
  cases edge <;> simp [farS] <;> field_simp [hD] <;> ring

end
end IntervalSpread.Certificate
end

/-! ## Far Mass Signs -/
section
namespace IntervalSpread.FourFace
open Certificate WordFlow
noncomputable section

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

/-! ## Cone Cover -/
section
namespace IntervalSpread.Certificate

structure Form where
  x : ℤ
  p : ℤ
  z : ℤ
  w : ℤ
  t : ℤ
  deriving DecidableEq

def Form.zero : Form := ⟨0,0,0,0,0⟩
def Form.plus (f g : Form) : Form := ⟨f.x+g.x,f.p+g.p,f.z+g.z,f.w+g.w,f.t+g.t⟩
def Form.smul (n : ℤ) (f : Form) : Form := ⟨n*f.x,n*f.p,n*f.z,n*f.w,n*f.t⟩
def Form.eval (v : Fin 5 → ℝ) (f : Form) : ℝ :=
  f.x*v 0+f.p*v 1+f.z*v 2+f.w*v 3+f.t*v 4

@[simp] theorem Form.eval_zero (v : Fin 5 → ℝ) : Form.zero.eval v=0 := by simp [Form.eval,Form.zero]
@[simp] theorem Form.eval_add (v : Fin 5 → ℝ) (f g : Form) :
    (f.plus g).eval v = f.eval v+g.eval v := by simp [Form.eval,Form.plus]; ring
@[simp] theorem Form.eval_scale (v : Fin 5 → ℝ) (n : ℤ) (f : Form) :
    (f.smul n).eval v = n*f.eval v := by simp [Form.eval,Form.smul]; ring

abbrev Combination := List (ℕ × ℕ)

def combination (hs : List Form) : Combination → Form
  | [] => Form.zero
  | (i,c)::rest => ((hs[i]?.getD Form.zero).smul c).plus (combination hs rest)

theorem combination_nonneg {hs : List Form} (v : Fin 5 → ℝ)
    (h : ∀ f∈hs,0≤f.eval v) (c : Combination) : 0≤(combination hs c).eval v := by
  induction c with
  | nil => simp [combination]
  | cons ic rest ih =>
    obtain ⟨i,k⟩ := ic
    simp only [combination,Form.eval_add,Form.eval_scale,Int.cast_natCast]
    apply add_nonneg _ ih
    apply mul_nonneg (Nat.cast_nonneg _)
    cases e : hs[i]? with
    | none => simp
    | some f => exact h f (List.mem_of_getElem? e)

structure FiveTuple (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def FiveTuple.map {α β : Type} (f : α → β) (s : FiveTuple α) : FiveTuple β :=
  ⟨f s.a,f s.b,f s.c,f s.d,f s.e⟩

def ChartRow.form (r : ChartRow) (s : FiveTuple Form) : Form :=
  ((((s.a.smul r.a).plus (s.b.smul r.b)).plus (s.c.smul r.c)).plus (s.d.smul r.d)).plus (s.e.smul r.e)

def ChartRow.hom (s : FiveTuple ℝ) (r : ChartRow) : ℝ :=
  r.a*s.a+r.b*s.b+r.c*s.c+r.d*s.d+r.e*s.e

theorem row_real (v : Fin 5 → ℝ) (r : ChartRow) (s : FiveTuple Form) :
    (r.form s).eval v=r.hom (s.map (Form.eval v)) := by simp [ChartRow.form,ChartRow.hom,FiveTuple.map]

inductive CoverTree where
  | leaf (index den : ℕ) (weights : FiveTuple Combination)
  | fork (h : Form) (positive negative : CoverTree)

def rowIdentity (s : FiveTuple Form) (den : ℕ) (r : ChartRow) (f : Form) : Bool :=
  decide ((r.form s).smul 1000=f.smul den)

def leafIdentity (s : FiveTuple Form) (n : ℕ) (r : MassData ChartRow) (t : MassData Form) :=
  decide (0<n) && rowIdentity s n r.x t.x && rowIdentity s n r.y t.y &&
    rowIdentity s n r.p t.p && rowIdentity s n r.z t.z && rowIdentity s n r.w t.w && rowIdentity s n r.gap t.gap

def CoverTree.check (charts : Array (MassData ChartRow)) (target : MassData Form)
    (hs : List Form) : CoverTree → Bool
  | .leaf i n w =>
    match charts[i]? with
    | some r => leafIdentity (w.map (combination hs)) n r target
    | none => false
  | .fork h a b => a.check charts target (h::hs) && b.check charts target ((h.smul (-1))::hs)

def ConeWeights (s : FiveTuple ℝ) := 0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ 0 ≤ s.d ∧ 0 ≤ s.e

def Represents (charts : Array (MassData ChartRow)) (m : MassData ℝ) :=
  ∃ (i : Fin charts.size) (weights : FiveTuple ℝ), ConeWeights weights ∧
    charts[i].map (ChartRow.hom weights)=m

private theorem rowIdentity_sound {s : FiveTuple Form} {n : ℕ} (hn : 0<n) {r : ChartRow} {t : Form}
    (h : rowIdentity s n r t=true) (v : Fin 5 → ℝ) :
    r.hom (s.map (fun a => a.eval v/n)) = t.eval v/1000 := by
  have eq := congrArg (Form.eval v) (of_decide_eq_true h)
  simp only [Form.eval_scale,row_real,Int.cast_ofNat,Int.cast_natCast] at eq
  have hn' : (n:ℝ)≠0 := by positivity
  simp only [ChartRow.hom,FiveTuple.map] at eq ⊢
  field_simp
  linarith only [eq]

private theorem congrArg₆_mass {a b : MassData ℝ} (x : a.x=b.x) (y : a.y=b.y) (p : a.p=b.p)
    (z : a.z=b.z) (w : a.w=b.w) (d : a.gap=b.gap) : a=b := by
  cases a; cases b; congr

theorem CoverTree.sound {charts : Array (MassData ChartRow)} {target : MassData Form} {hs : List Form}
    (tree : CoverTree) (ht : tree.check charts target hs=true) (v : Fin 5 → ℝ)
    (hctx : ∀ f∈hs,0≤f.eval v) : Represents charts (target.map (fun f => f.eval v/1000)) := by
  induction tree generalizing hs with
  | fork h pos neg ihpos ihneg =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ht
    by_cases h0 : 0≤h.eval v
    · exact ihpos a (by simpa [h0] using hctx)
    · apply ihneg b
      simp only [List.mem_cons,forall_eq_or_imp,Form.eval_scale,Int.cast_neg,Int.cast_one,neg_one_mul]
      exact ⟨by linarith,hctx⟩
  | leaf i n w =>
    simp only [CoverTree.check] at ht
    cases e : charts[i]? with
    | none => simp [e] at ht
    | some r =>
      rw [e] at ht
      simp only [leafIdentity,Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨⟨⟨hn,hx⟩,hy⟩,hp⟩,hz⟩,hw⟩,hd⟩ := ht
      obtain ⟨hi,hr⟩ := Array.getElem?_eq_some_iff.mp e
      let s := w.map (combination hs)
      refine ⟨⟨i,hi⟩,s.map (fun f => f.eval v/n),?_,?_⟩
      · have any (c : Combination) : 0≤(combination hs c).eval v/n := div_nonneg
            (combination_nonneg v hctx _) (Nat.cast_nonneg _)
        exact ⟨any _,any _,any _,any _,any _⟩
      · change (charts[i]).map _=_
        rw [hr]
        exact congrArg₆_mass (rowIdentity_sound hn hx v) (rowIdentity_sound hn hy v)
          (rowIdentity_sound hn hp v) (rowIdentity_sound hn hz v) (rowIdentity_sound hn hw v) (rowIdentity_sound hn hd v)

end IntervalSpread.Certificate
end

/-! ## Far Cone Value -/
section
namespace IntervalSpread.Certificate
open Expression FourFace WordFlow
noncomputable section

/-- The six columns in a far chart encode x,y,z,w,the homogenizing denominator,δ. -/
def farReal (s edge : Bool) (x y z w D δ : ℝ) : ℝ :=
  let c := x+y+z+w
  let h := 4*D-c
  let u := if edge then D else 1
  QuarticGap.shift0
    (20*u^1*farA1 s x y z w h D)
    (400*u^2*farA2 s x y z w h D)
    (8000*u^3*farA3 s x y z w h D)
    (160000*u^4*farA4 s x y z w h D)
    (farS edge c h D δ)

/-- Only the value at the comparison level is needed, by the energy bound. -/
theorem farReal_eq (s edge : Bool) (x y z w D δ : ℝ) :
    farReal s edge x y z w D δ = CubicGap.rawScalar s edge x y z w D δ := by
  simp only [farReal,QuarticGap.shift0,CubicGap.rawScalar,CubicGap.shift0,pow_zero,pow_one,mul_one]
  <;> rfl

def farRow (s edge : Bool) (r : MassData ChartRow) (v : Fin 4 → ℝ) : ℝ :=
  let m := r.map (ChartRow.atPoint v)
  farReal s edge m.x m.y m.p m.z m.w m.gap

theorem farReal_normalized (s edge : Bool) (x y z w D δ : ℝ) (hD : D≠0) :
    let c := x+y+z+w
    let b := (4*D-c)/D
    let m := 20*D^2*(if edge then D else 1)
    let S := 4*(c/D)-(111/400)*b*(c/D)*(δ/D)^2*(if edge then (93+52*(b))/111 else 1)
    farReal s edge x y z w D δ = m^12*QuarticGap.shift0
      (c1 s (x/D) (y/D) (z/D) (w/D) b)
      (c2 s (x/D) (y/D) (z/D) (w/D) b)
      (c3 s (x/D) (y/D) (z/D) (w/D) b)
      (c4 s (x/D) (y/D) (z/D) (w/D) b)
      S := by
  dsimp only [farReal]
  rw [farA1_scale _ _ _ _ _ _ _ hD,farA2_scale _ _ _ _ _ _ _ hD,
    farA3_scale _ _ _ _ _ _ _ hD,farA4_scale _ _ _ _ _ _ _ hD,
    farS_scale _ _ _ _ _ hD,←QuarticGap.shift0_scale]
  congr 1 <;> ring

theorem farReal_hom (s edge : Bool) (q x y z w D δ : ℝ) :
    farReal s edge (q*x) (q*y) (q*z) (q*w) (q*D) (q*δ) =
      (if edge then q^3 else q^2)^12*farReal s edge x y z w D δ := by
  unfold farReal
  rw [←QuarticGap.shift0_scale]
  congr 1 <;> cases s <;> cases edge <;>
    simp [farA1,farA2,farA3,farA4,farS] <;> ring

end
end IntervalSpread.Certificate
end

/-! ## Mid Cubic Charts -/
section
namespace IntervalSpread.Certificate.CubicGap
open Expression

def validColumns (r : MassData ChartRow) : Prop :=
  r.x.a+r.y.a+r.p.a+r.z.a ≤ 4*r.w.a ∧
  r.x.b+r.y.b+r.p.b+r.z.b ≤ 4*r.w.b ∧
  r.x.c+r.y.c+r.p.c+r.z.c ≤ 4*r.w.c ∧
  r.x.d+r.y.d+r.p.d+r.z.d ≤ 4*r.w.d ∧
  r.x.e+r.y.e+r.p.e+r.z.e ≤ 4*r.w.e
instance (r : MassData ChartRow) : Decidable (validColumns r) := by unfold validColumns; infer_instance

private theorem physical_bound (r : MassData ChartRow) (h : validColumns r) (v : Fin 4 → ℝ)
    (hv : ∀ k,0≤v k) : 0 ≤ 4*r.w.atPoint v-(r.x.atPoint v+r.y.atPoint v+r.p.atPoint v+r.z.atPoint v) := by
  rcases h with ⟨ha,hb,hc,hd,he⟩
  have Ra : (r.x.a:ℝ)+r.y.a+r.p.a+r.z.a ≤ 4*(r.w.a:ℝ) := by exact_mod_cast ha
  have Rb : (r.x.b:ℝ)+r.y.b+r.p.b+r.z.b ≤ 4*(r.w.b:ℝ) := by exact_mod_cast hb
  have Rc : (r.x.c:ℝ)+r.y.c+r.p.c+r.z.c ≤ 4*(r.w.c:ℝ) := by exact_mod_cast hc
  have Rd : (r.x.d:ℝ)+r.y.d+r.p.d+r.z.d ≤ 4*(r.w.d:ℝ) := by exact_mod_cast hd
  have Re : (r.x.e:ℝ)+r.y.e+r.p.e+r.z.e ≤ 4*(r.w.e:ℝ) := by exact_mod_cast he
  unfold ChartRow.atPoint
  nlinarith only [Ra,mul_nonneg (sub_nonneg.mpr Rb) (hv 0),mul_nonneg (sub_nonneg.mpr Rc) (hv 1),mul_nonneg (sub_nonneg.mpr Rd) (hv 2),mul_nonneg (sub_nonneg.mpr Re) (hv 3)]

def quotientChart (s cap : Bool) (r : MassData ChartRow) : Expression :=
  let m := r.map (ChartRow.affine Expression.variableAt)
  quotientFace s cap m.x m.y m.p m.z m.w m.gap

theorem chart_of_quotient (s cap : Bool) (r : MassData ChartRow) (ok : validColumns r)
    (sign : ∀ v : Fin 4 → ℝ, (∀ i, 0≤v i) → 0≤(quotientChart s cap r).value v)
    (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0 ≤ farRow s cap r v := by
  have H := sign v hv
  unfold quotientChart at H
  simp only [MassData.map,quotientFace_value,row_value] at H
  unfold farRow
  dsimp only [MassData.map]
  rw [farReal_eq,factor_both]
  apply mul_nonneg _ H
  apply mul_nonneg
  · positivity
  · apply pow_nonneg
    exact physical_bound r ok v hv

end IntervalSpread.Certificate.CubicGap
end

/-! ## Mid Norm Chart -/
section
namespace IntervalSpread.Certificate.CubicGap
open Expression
variable {R : Type*} [CommRing R]

def normScalar (single cap : Bool) (x y z w den delta : R) : R :=
  let c := x+y+z+w
  let h := 4*den-c
  let A := 20*(c*den-(x+w)*h)
  let B := 400*(if single then -x*y*den-x*z*den-y*w*den-z*w*h+z*w*den
    else -x*y*den-x*z*den+x*w*h-2*x*w*den-y*w*den-z*w*h+z*w*den)
  let C := 8000*(if single then x*z*w*h-x*z*w*den-y*z*w*den
    else x*y*w*den+x*z*w*h-2*x*z*w*den-y*z*w*den)
  let E := 160000*x*y*z*w*den
  let q := if cap then den else 1
  let U := q*(400*c*den^2+800*c*den*(x+w)-400*h*(x+w)^2)-(if cap then 93*den+52*h else 111)*c*delta^2
  normReduced A h B C E q U

theorem normScalar_eq (s cap : Bool) (x y z w den radius : R) :
    normScalar s cap x y z w den radius = quotientScalar s cap x y z w den radius := by
  unfold normScalar quotientScalar
  apply normReduced_eq

def rowScalar (r : ChartRow) (v : Fin 4 → R) : R :=
  r.a+r.b*v 0+r.c*v 1+r.d*v 2+r.e*v 3

def normChart (s cap : Bool) (r : MassData ChartRow) (v : Fin 4 → R) : R :=
  let m := r.map (fun t => rowScalar t v)
  normScalar s cap m.x m.y m.p m.z m.w m.gap

theorem normChart_value (s cap : Bool) (r : MassData ChartRow) (v : Fin 4 → R) :
    (quotientChart s cap r).value v = normChart s cap r v := by
  let m := r.map (ChartRow.affine variableAt)
  change (quotientFace s cap m.x m.y m.p m.z m.w m.gap).value v = _
  rw [quotientFace_value]
  unfold normChart
  rw [normScalar_eq]
  rfl

def normMask (s cap : Bool) (r : MassData ChartRow) (K : Fin 4 → ℕ) (D T w : ℕ) : Bool :=
  let g := guardMask w (T*D+1)
  let x := normChart s cap r (fun i => ((2:ℤ)^(w+1))^(K i))
  decide ((((g:ℤ)+x).toNat &&& g)=g)

theorem normMask_positive {s cap : Bool} {r : MassData ChartRow} {D T w : ℕ} {K : Fin 4 → ℕ}
    (sep : Simplex.Separates D K) (top : ∀ i, K i ≤ T)
    (deg : (quotientChart s cap r).degree ≤ D) (mag : (quotientChart s cap r).majorant < 2^w)
    (ok : validColumns r) (test : normMask s cap r K D T w=true)
    (v : Fin 4 → ℝ) (hv : ∀ k,0≤v k) : 0≤farRow s cap r v := by
  apply chart_of_quotient s cap r ok _ v hv
  intro x hx
  apply Simplex.positive _ sep top deg mag _ x hx
  dsimp only
  rw [normChart_value]
  exact of_decide_eq_true test

end IntervalSpread.Certificate.CubicGap
end

/-! ## Far Normalized Bounds -/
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
  | .single, M,b,z,w => (min z (min w (M/21)))^2
  | .margin, M,b,z,w => (min z (min w (M/21)))^2
  | .edge, M,b,z,w => (min w (M/21))^2
  | .cap, M,b,z,w => (M/21)^2*((93+52*b)/111)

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

end FarFamily

end
end IntervalSpread.FourFace
end

/-! ## Mid Face Energy -/
section
namespace IntervalSpread.FourFace
open Matrix NLA.Statements.SP08 WordFlow
noncomputable section

theorem five_lower_mean {x y p z w b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (x+y+p+z+w)^2-b*fiveDensity x p z w ≤ 
      sSup (spectrum ℝ (fiveQuotient x y p z w b))*(x+y+p+z+w) := by
  let e := fiveMassVector x y p z w
  have hn : normSq e = x+y+p+z+w := by
    simp [e,normSq_eq,fiveMassVector,Fin.sum_univ_succ,Real.sq_sqrt,hx,hy,hp,hz,hw]
    <;> ring
  have l := (rayleigh_bounds (show (fiveQuotient x y p z w b).IsHermitian from
    fiveQuotient_symm _ _ _ _ _ _) e).2
  rw [hn] at l
  have q : quadratic (fiveQuotient x y p z w b) e =
      ∑ i, ∑ j, (1-b*fiveMask i j)*(e i)^2*(e j)^2 := by
    unfold quadratic dotProduct Matrix.mulVec
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change e i * (e i*(1-b*fiveMask i j)*e j*e j) = _
    ring
  rw [q] at l
  convert l using 1
  simp [fiveMask,Fin.sum_univ_succ,e,fiveMassVector,Real.sq_sqrt,hx,hy,hp,hz,hw,fiveDensity]
  <;> ring

theorem face_energy (s : Bool) {x y z w M b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (ht : x+y+z+w=M)
    (hb : b<1) :
    (c1 s x y z w b)^2-2*c2 s x y z w b ≤ 
      (2-b)*M*sSup (spectrum ℝ (faceMatrix s x y z w b))-(1-b)*M^2 := by
  subst M
  cases s
  · have h := five_lower_mean (b := b) hx hy (le_refl 0) hz hw
    simp only [add_zero] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2-b by linarith)
    simp only [faceMatrix,c1,c2,Bool.false_eq_true,if_false,fiveDensity] at h' ⊢
    nlinarith only [h']
  · have h := five_lower_mean (b := b) (le_refl 0) hy hx hz hw
    simp only [zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2-b by linarith)
    simp only [faceMatrix,c1,c2,ite_true,fiveDensity] at h' ⊢
    nlinarith only [h']

theorem deficit_le_short (f : FarFamily) {M b z w : ℝ} (hM : 0 ≤ M) (hb : b ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) : f.deficit M b z w ≤ (M/18)^2 := by
  cases f with
  | single =>
    apply pow_le_pow_left₀ (le_min hz (le_min hw (by positivity))) _ 2
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  | margin =>
    apply pow_le_pow_left₀ (le_min hz (le_min hw (by positivity))) _ 2
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  | edge =>
    exact pow_le_pow_left₀ (le_min hw (by positivity)) ((min_le_right _ _).trans (by linarith)) 2
  | cap =>
    simp only [FarFamily.deficit]
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg M),sq_nonneg M]

theorem face_level_quarter {M b D : ℝ} (lo : 7/50 ≤ b) (hi : b<1)
    (hd : D ≤ (M/18)^2) : (1+b/4)*M^2 ≤ faceLevel M b D := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 < 4-b := by linarith
  have hc4 := pow_le_pow_left₀ hc.le (show 4-b ≤ 4 by linarith) 2
  have d1 := mul_le_mul_of_nonneg_left hd (sq_nonneg (4-b))
  have d2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg (M/18))
  have use := mul_le_mul_of_nonneg_left (d1.trans d2) hb
  have room := mul_nonneg (mul_nonneg hb (show 0 ≤ b-7/50 by linarith)) (sq_nonneg M)
  have pos := mul_nonneg hb (sq_nonneg M)
  unfold faceLevel
  rw [le_sub_iff_add_le,le_div_iff₀ hc]
  nlinarith only [use,room,pos]

theorem spread_sq_le_of_constant (s : Bool) {x y z w M b S : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=M)
    (hM : 0<M) (hb : 0<b) (hi : b<1) (hS : (1+b/4)*M^2 ≤ S)
    (test : 0 ≤ QuarticGap.shift0 (c1 s x y z w b) (c2 s x y z w b)
      (c3 s x y z w b) (c4 s x y z w b) S) :
    (spread (faceMatrix s x y z w b))^2 ≤ S := by
  let A := faceMatrix s x y z w b
  have hA : A.IsHermitian := by cases s <;> exact fiveQuotient_symm _ _ _ _ _ _
  obtain ⟨lo,high⟩ := spectrum_extremes (by decide : 0<6) hA
  obtain ⟨bot,top⟩ := face_extreme_roots s hx hy hz hw hb
  have inside (t : ℝ) (ht : quartic s x y z w b t=0) : t ∈ spectrum ℝ A := by
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    rw [Polynomial.IsRoot.def,face_eval s hx hy hz hw,ht,mul_zero]
  exact QuarticGap.constant_bound_of_energy hM hb hi (csInf_le A.finite_real_spectrum.bddBelow high)
    top bot (fun t ht => ⟨csInf_le A.finite_real_spectrum.bddBelow (inside t ht),
      le_csSup A.finite_real_spectrum.bddAbove (inside t ht)⟩)
    (face_energy s hx hy hz hw mass hi) hS test

end
end IntervalSpread.FourFace
end

/-! ## Far Cone Continuous -/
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
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff5 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff5
  fun_prop

@[fun_prop] private theorem contGapCoeff6 {T : Type*} [TopologicalSpace T]
    (a b c d : T → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => QuarticGap.coeff6 (a t) (b t) (c t) (d t)) := by
  unfold QuarticGap.coeff6
  fun_prop

@[fun_prop] theorem contFarShift {T : Type*} [TopologicalSpace T]
    (a b c d S : T → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hS : Continuous S) :
    Continuous (fun t => QuarticGap.shift0 (a t) (b t) (c t) (d t) (S t) ) := by
  unfold QuarticGap.shift0
  fun_prop

theorem contFarReal {T : Type*} [TopologicalSpace T] (s edge : Bool)
    (x y z w D δ : T → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (hw : Continuous w)
    (hD : Continuous D) (hδ : Continuous δ) :
    Continuous (fun t => farReal s edge (x t) (y t) (z t) (w t) (D t) (δ t) ) := by
  cases s <;> cases edge <;> simp only [farReal,farA1,farA2,farA3,farA4,farS,
    Bool.false_eq_true,if_false,if_true] <;> apply contFarShift <;> fun_prop

end
end IntervalSpread.Certificate
end

/-! ## Far Cone Transfer -/
section
namespace IntervalSpread.Certificate
open FourFace Filter Topology WordFlow
noncomputable section

private def varyFirst (l : FiveTuple ℝ) (t : ℝ) : FiveTuple ℝ := ⟨t,l.b,l.c,l.d,l.e⟩

private theorem far_hom_row (l : FiveTuple ℝ) {t : ℝ} (ht : 0<t) (r : ChartRow) :
    r.hom (varyFirst l t) =
      t*r.atPoint ![l.b/t,l.c/t,l.d/t,l.e/t] := by
  simp [ChartRow.hom,ChartRow.atPoint,varyFirst]
  field_simp
  <;> ring

theorem far_on_cone (r : MassData ChartRow) (s edge : Bool)
    (h : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤farRow s edge r v)
    (l : FiveTuple ℝ) (hl : ConeWeights l) :
    let m := r.map (ChartRow.hom l)
    0 ≤ farReal s edge m.x m.y m.p m.z m.w m.gap := by
  let U (t : ℝ) := r.map (ChartRow.hom (varyFirst l t))
  let F (t : ℝ) := farReal s edge (U t).x (U t).y (U t).p (U t).z (U t).w (U t).gap
  have hc : Continuous F := by
    unfold F
    apply contFarReal <;> simp only [U,MassData.map,ChartRow.hom,varyFirst] <;> fun_prop
  have pos (t : ℝ) (ht : 0<t) : 0≤F t := by
    let v : Fin 4 → ℝ := ![l.b/t,l.c/t,l.d/t,l.e/t]
    have hv (i : Fin 4) : 0≤v i := by
      obtain ⟨_,b,c,d,e⟩ := hl
      fin_cases i <;> simp [v] <;> positivity
    have base := h v hv
    unfold farRow at base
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

end
end IntervalSpread.Certificate
end

/-! ## Mid Norm Decision -/
section
namespace IntervalSpread.Certificate.CubicGap

def chunkNormMask (s cap : Bool) (r : MassData ChartRow) (K : Fin 4 → ℕ) (D T w : ℕ) : Bool :=
  let g := blockGuard w (T*D+1)
  let x := normChart s cap r (fun i => ((2:ℤ)^(w+1))^(K i))
  decide ((((g:ℤ)+x).toNat &&& g)=g)

def chartDecision (s cap : Bool) (r : MassData ChartRow) (K : Fin 4 → ℕ) (D T : ℕ) : Bool :=
  let e := quotientChart s cap r
  decide (validColumns r) && decide (e.degree ≤ D) && chunkNormMask s cap r K D T (e.majorant.log2+1)

theorem of_chartDecision {s cap : Bool} {r : MassData ChartRow} {K : Fin 4 → ℕ} {D T : ℕ}
    (sep : Simplex.Separates D K) (top : ∀ i, K i ≤ T)
    (ok : chartDecision s cap r K D T=true) (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) :
    0 ≤ farRow s cap r v := by
  simp only [chartDecision,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine normMask_positive sep top ok.1.2 Nat.lt_log2_self ok.1.1 ?_ v hv
  simpa only [normMask,chunkNormMask,blockGuard_eq] using ok.2

end IntervalSpread.Certificate.CubicGap
end

/-! ## Chunk Transfer -/
section
namespace IntervalSpread.Certificate
open CubicGap

def chartAt (s : Bool) (c : Array (MassData ChartRow)) (i : ℕ) : Bool :=
  if h : i < c.size then chartDecision s false (c)[i] ![1,22,475,4994] 21 4994 else false

/-- Prefix induction isolates the expensive integer tests from the geometric proof. -/
def BeforeRow (p : ℕ → Bool) (n : ℕ) : Prop := ∀ j, j < n → p j = true

theorem firstRow (p : ℕ → Bool) : BeforeRow p 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem nextRow {p : ℕ → Bool} {n : ℕ} (prev : BeforeRow p n) (ok : p n = true) :
    BeforeRow p (n+1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|h
  · exact e.symm ▸ ok
  · exact prev j h

theorem chart_transfer {s : Bool} {c : Array (MassData ChartRow)}
    (proof : BeforeRow (chartAt s c) c.size) (i : Fin c.size)
    (v : Fin 4 → ℝ) (hv : ∀ k, 0≤v k) :
    0≤farRow s false (c)[i] v := by
  have H := proof i.val i.isLt
  rw [chartAt,dif_pos i.isLt] at H
  exact of_chartDecision Simplex.sep21 (T:=4994) (by decide) H v hv

end IntervalSpread.Certificate
end
