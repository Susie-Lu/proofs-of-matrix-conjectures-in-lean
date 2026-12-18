import SP08Tail.Basics

/-!
The certificate kernel. A rational inequality is checked by packing signed coefficients into radix digits
and testing a single bitwise mask: `guardMask` with `guardMask_eq`, `weightMask` with `weight_certified`,
and the even/odd split `twoScalarMask` with `twoScalar_sound`. The later sections build the chart
polynomials, the cone covers, and the Taylor and parity tests the two atlases are stated in.
-/

-- module PackedSigns
section
namespace IntervalSpread.Certificate
open Finset Polynomial

/-- A copy of the top digit bit in every radix position. -/
def guardMask (w n : ℕ) : ℕ := 2^w * (((1 <<< ((w+1)*n))-1)/(2^(w+1)-1))

theorem guardMask_eq (w n : ℕ) :
    guardMask w n = ∑ i ∈ range n, 2^w*(2^(w+1))^i := by
  have hb : 1<2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hs := geom_sum_mul_of_one_le hb.le n
  simp only [guardMask,Nat.shiftLeft_eq,one_mul,pow_mul,←hs,Nat.mul_div_cancel _ (by omega : 0<2^(w+1)-1),
    mul_sum]

theorem packed_bit {w n i : ℕ} (f : ℕ → ℕ) (hi : i<n)
    (h : ∀ j<n, f j < 2^(w+1)) :
    (∑ j ∈ range n, f j*(2^(w+1))^j).testBit (i*(w+1)+w) = (f i).testBit w := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    have eq : (∑ k ∈ range n, f (k+1)*(2^(w+1))^(k+1)) =
        2^(w+1)*(∑ k ∈ range n, f (k+1)*(2^(w+1))^k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_succ]
      ring
    rw [eq,pow_zero,mul_one,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      rw [ite_eq_right (by rw [Nat.succ_mul]; omega)]
      convert ih (fun k => f (k+1)) (i:=i) (by omega) (fun k hk => h _ (by omega)) using 1
      congr 1
      rw [Nat.succ_mul]
      omega

theorem guardMask_bit {w n i : ℕ} (hi : i<n) :
    (guardMask w n).testBit (i*(w+1)+w)=true := by
  rw [guardMask_eq,packed_bit (fun _ => 2^w) hi (fun _ _ => by
    have hp := Nat.two_pow_pos w
    rw [Nat.pow_succ]
    omega),Nat.testBit_two_pow_self]

/-- One integer comparison tests coefficient signs in a bounded range, with each coefficient
    strictly smaller in absolute value than a half digit. -/
theorem coeff_nonneg_of_mask {p : Polynomial ℤ} {w n : ℕ}
    (hd : p.natDegree<n) (bound : ∀ i<n, |p.coeff i| < (2:ℤ)^w)
    (check : (((guardMask w n : ℕ) : ℤ) + p.eval ((2:ℤ)^(w+1))).toNat &&& guardMask w n =
      guardMask w n) (i : ℕ) : 0≤p.coeff i := by
  by_cases hin : i<n
  · let f := fun j => ((2:ℤ)^w+p.coeff j).toNat
    have he (j) (hj : j<n) : (f j : ℤ) = (2:ℤ)^w+p.coeff j := by
      apply Int.toNat_of_nonneg
      have := (abs_lt.mp (bound j hj)).1
      omega
    have hsize (j) (hj : j<n) : f j<2^(w+1) := by
      have hlt := (abs_lt.mp (bound j hj)).2
      have h : (f j : ℤ)<(2:ℤ)^(w+1) := by rw [he _ hj,pow_succ]; linarith
      exact_mod_cast h
    have code : (((guardMask w n : ℕ) : ℤ) + p.eval ((2:ℤ)^(w+1))).toNat =
        ∑ j ∈ range n, f j*(2^(w+1))^j := by
      suffices eq : (guardMask w n : ℤ) + p.eval ((2:ℤ)^(w+1)) =
          ((∑ j ∈ range n, f j*(2^(w+1))^j : ℕ) : ℤ) by simp only [eq,Int.toNat_natCast]
      rw [guardMask_eq,Polynomial.eval_eq_sum_range' hd]
      push_cast
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [he j (mem_range.mp hj)]
      ring
    rw [code] at check
    have bits := congrArg (fun a : ℕ => a.testBit (i*(w+1)+w)) check
    simp only [Nat.testBit_and,guardMask_bit hin,Bool.and_true,packed_bit f hin hsize] at bits
    have hge := Nat.ge_two_pow_of_testBit bits
    have hhalf : (2:ℤ)^w≤(f i : ℤ) := by exact_mod_cast hge
    rw [he i hin] at hhalf
    linarith
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end IntervalSpread.Certificate
end

-- module Kronecker
section
namespace IntervalSpread.Certificate
open Finset Polynomial
noncomputable section

def exponentCode (d : ℕ) (a : Fin 4 →₀ ℕ) : ℕ := a 0+d*(a 1+d*(a 2+d*a 3))

theorem radix_split {d i j u v : ℕ} (hi : i<d) (hj : j<d) (h : i+d*u=j+d*v) :
    i=j ∧ u=v := by
  have r := congrArg (fun a => a%d) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at r
  refine ⟨r,?_⟩
  rw [r] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (Nat.add_left_cancel h)

theorem exponentCode_inj {d : ℕ} {a b : Fin 4 →₀ ℕ}
    (ha : ∀ i, a i<d) (hb : ∀ i, b i<d) (h : exponentCode d a=exponentCode d b) : a=b := by
  obtain ⟨h0,h⟩ := radix_split (ha 0) (hb 0) h
  obtain ⟨h1,h⟩ := radix_split (ha 1) (hb 1) h
  obtain ⟨h2,h3⟩ := radix_split (ha 2) (hb 2) h
  ext i
  fin_cases i <;> assumption

def compressed (d : ℕ) (p : MvPolynomial (Fin 4) ℕ) : Polynomial ℤ :=
  ∑ a ∈ p.support, Polynomial.monomial (exponentCode d a) (p.coeff a : ℤ)

theorem bounded_digits {p : MvPolynomial (Fin 4) ℕ} {d : ℕ} (hd : p.totalDegree<d)
    {a : Fin 4 →₀ ℕ} (ha : a∈p.support) (i : Fin 4) : a i<d :=
  ((MvPolynomial.le_degreeOf_of_mem_support i ha).trans (p.degreeOf_le_totalDegree i)).trans_lt hd

theorem compressed_coeff {d : ℕ} {p : MvPolynomial (Fin 4) ℕ} (hd : p.totalDegree<d)
    {a : Fin 4 →₀ ℕ} (ha : ∀ i, a i<d) :
    (compressed d p).coeff (exponentCode d a) = (p.coeff a : ℤ) := by
  classical
  unfold compressed
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hba (exponentCode_inj (bounded_digits hd hb) ha h.symm))
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem compressed_coeff_bound (d : ℕ) (p : MvPolynomial (Fin 4) ℕ) (i : ℕ) :
    0≤(compressed d p).coeff i ∧
      (compressed d p).coeff i ≤ (MvPolynomial.eval (fun _ => 1) p : ℕ) := by
  classical
  simp only [compressed,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  constructor
  · exact sum_nonneg (fun a _ => by split <;> positivity)
  · rw [MvPolynomial.eval_eq']
    simp only [one_pow,prod_const_one,mul_one,Nat.cast_sum]
    apply sum_le_sum
    intro a _
    split <;> simp

theorem compressed_eval (d : ℕ) (p : MvPolynomial (Fin 4) ℕ) (b : ℤ) :
    (compressed d p).eval b = p.eval₂ (Nat.castRingHom ℤ) (fun i : Fin 4 => b^(d^(i:ℕ))) := by
  unfold compressed
  rw [Polynomial.eval_finsetSum,MvPolynomial.eval₂_eq']
  apply sum_congr rfl
  intro a _
  rw [Polynomial.eval_monomial]
  simp only [Fin.prod_univ_four,Fin.val_zero,Fin.val_one,
    Fin.reduceFinMk]
  congr 1
  simp only [←pow_mul,←pow_add]
  congr 1
  unfold exponentCode
  norm_num
  ring

end
end IntervalSpread.Certificate
end

-- module SignExpression
section
namespace IntervalSpread.Certificate
open MvPolynomial Finset

inductive Expression where
  | number (n : ℕ)
  | variableAt (i : Fin 4)
  | add (a b : Expression)
  | mul (a b : Expression)
  | neg (a : Expression)

namespace Expression

instance : Add Expression := ⟨add⟩
instance : Mul Expression := ⟨mul⟩
instance : Neg Expression := ⟨neg⟩
instance : Sub Expression := ⟨fun a b => add a (neg b)⟩
instance (n : ℕ) : OfNat Expression n := ⟨number n⟩

def powNat (a : Expression) : ℕ → Expression
  | 0 => number 1
  | n+1 => mul (powNat a n) a
instance : HPow Expression ℕ Expression := ⟨powNat⟩

def value {R : Type*} [CommRing R] (v : Fin 4 → R) : Expression → R
  | number n => n
  | variableAt i => v i
  | add a b => value v a + value v b
  | mul a b => value v a * value v b
  | neg a => -value v a

def degree : Expression → ℕ
  | number _ => 0
  | variableAt _ => 1
  | add a b => max a.degree b.degree
  | mul a b => a.degree+b.degree
  | neg a => a.degree

def majorant : Expression → ℕ
  | number n => n
  | variableAt _ => 1
  | add a b => a.majorant+b.majorant
  | mul a b => a.majorant*b.majorant
  | neg a => a.majorant

noncomputable def parts : Expression → MvPolynomial (Fin 4) ℕ × MvPolynomial (Fin 4) ℕ
  | number n => (C n,0)
  | variableAt i => (X i,0)
  | add a b => (a.parts.1+b.parts.1,a.parts.2+b.parts.2)
  | neg a => (a.parts.2,a.parts.1)
  | mul a b => (a.parts.1*b.parts.1+a.parts.2*b.parts.2,a.parts.1*b.parts.2+a.parts.2*b.parts.1)

theorem parts_degree (e : Expression) : e.parts.1.totalDegree≤e.degree ∧ e.parts.2.totalDegree≤e.degree := by
  induction e with
  | number n => exact ⟨(MvPolynomial.totalDegree_C _).le,by simp [parts,degree]⟩
  | variableAt i => simp [parts,degree]
  | neg a ha => exact ⟨ha.2,ha.1⟩
  | add a b ha hb =>
    exact ⟨(totalDegree_add _ _).trans (max_le_max ha.1 hb.1),
      (totalDegree_add _ _).trans (max_le_max ha.2 hb.2)⟩
  | mul a b ha hb =>
    apply And.intro <;> apply (totalDegree_add _ _).trans <;> apply max_le <;>
      apply (totalDegree_mul _ _).trans <;>
      apply Nat.add_le_add <;> first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2

theorem parts_majorant (e : Expression) :
    eval (fun _ => 1) e.parts.1 + eval (fun _ => 1) e.parts.2 = e.majorant := by
  induction e with
  | number n => simp [parts,majorant]
  | variableAt i => simp [parts,majorant]
  | neg a ha => simpa [parts,majorant,add_comm] using ha
  | add a b ha hb =>
    simp only [parts,map_add,majorant,←ha,←hb]
    ring
  | mul a b ha hb =>
    simp only [parts,map_add,map_mul,majorant,←ha,←hb]
    ring

theorem parts_value {R : Type*} [CommRing R] (v : Fin 4 → R) (e : Expression) :
    e.parts.1.eval₂ (Nat.castRingHom R) v-e.parts.2.eval₂ (Nat.castRingHom R) v=e.value v := by
  induction e with
  | number n => simp [parts,value]
  | variableAt i => simp [parts,value]
  | neg a ha => simp only [parts,value,←ha]; ring
  | add a b ha hb => simp only [parts,value,←ha,←hb,eval₂_add]; ring
  | mul a b ha hb => simp only [parts,value,←ha,←hb,eval₂_add,eval₂_mul]; ring

end Expression
end IntervalSpread.Certificate
end

-- module ChartPolynomials
section
namespace IntervalSpread.Certificate

structure ChartRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def ChartRow.affine (v : Fin 4 → Expression) (r : ChartRow) : Expression :=
  .number r.a + .number r.b*v 0 + .number r.c*v 1 + .number r.d*v 2 + .number r.e*v 3

structure MassData (R : Type*) where
  x : R
  y : R
  p : R
  z : R
  w : R
  gap : R

def MassData.map {R S : Type*} (f : R → S) (m : MassData R) : MassData S :=
  ⟨f m.x,f m.y,f m.p,f m.z,f m.w,f m.gap⟩

structure QuarticData (R : Type*) where
  g0 : R
  g1 : R
  g2 : R
  g3 : R
  g4 : R
  top : R
  den : R

def chartData {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] [HPow R ℕ R]
    (c : ℕ → R) (m : MassData R) (hi : Bool) : QuarticData R :=
  let x := m.x
  let y := m.y
  let p := m.p
  let z := m.z
  let w := m.w
  let n := x+y+p+z+w
  let gap2 := m.gap^(2:ℕ)
  let density := x^(2:ℕ)+(p+w)^(2:ℕ)+c 2*w*z
  let g1 := -c 2*p*x-p*y-p*z-c 2*w*x-w*y+w*z-x*y-x*z
  let g2 := -p*w*z+p*x*y+p*x*z+w*x*y-c 2*w*x*z-w*y*z
  let g3 := w*z*(c 2*p*x+p*y+x*y)
  let g4 := -p*w*x*y*z
  let T := c 400000*density+c 50000*n^(2:ℕ)-c 200400*gap2
  let den := c 400000*n
  if hi then
    let b := c 441*gap2
    let n2 := n^(2:ℕ)
    let n4 := n^(4:ℕ)
    let v := (x^(3:ℕ)+p*(p+w)^(2:ℕ)+z*w^(2:ℕ)+w*(p+z+w)^(2:ℕ))*n-density^(2:ℕ)
    ⟨n^(5:ℕ), n4*g1+b*(n2*(p*x+w*x-w*z)-n*g2+density*g1),
     n4*g2+b*(n2*w*z*(p+x)-n*g3+density*g2),n4*g3+b*(-n2*p*w*x*z-n*g4+density*g3),
     n4*g4+b*(density*g4),T*n4+b*(c 9375*n4-c 448728*v),den*n4⟩
  else ⟨n,g1,g2,g3,g4,T,den⟩

def shifted {R : Type*} [Add R] [Mul R] [HPow R ℕ R] (c : ℕ → R) (g : QuarticData R)
    (j : Fin 4) : R :=
  let T := g.top
  let D := g.den
  match j.val with
  | 0 => (((g.g0*T+g.g1*D)*T+g.g2*D^(2:ℕ))*T+g.g3*D^(3:ℕ))*T+g.g4*D^(4:ℕ)
  | 1 => ((c 4*g.g0*T+c 3*g.g1*D)*T+c 2*g.g2*D^(2:ℕ))*T+g.g3*D^(3:ℕ)
  | 2 => (c 6*g.g0*T+c 3*g.g1*D)*T+g.g2*D^(2:ℕ)
  | _ => c 4*g.g0*T+g.g1*D

def chartExpr (rows : MassData ChartRow) (hi : Bool) (j : Fin 4) : Expression :=
  shifted Expression.number (chartData Expression.number (rows.map (ChartRow.affine .variableAt)) hi) j

end IntervalSpread.Certificate
end

-- module ChartTransfer
section
namespace IntervalSpread.Certificate
open Expression
noncomputable section

def ChartRow.atPoint (v : Fin 4 → ℝ) (r : ChartRow) : ℝ :=
  r.a+r.b*v 0+r.c*v 1+r.d*v 2+r.e*v 3

@[simp] theorem value_add {R : Type*} [CommRing R] (v : Fin 4 → R) (a b : Expression) :
    (a+b).value v=a.value v+b.value v := rfl
@[simp] theorem value_mul {R : Type*} [CommRing R] (v : Fin 4 → R) (a b : Expression) :
    (a*b).value v=a.value v*b.value v := rfl
@[simp] theorem value_neg {R : Type*} [CommRing R] (v : Fin 4 → R) (a : Expression) :
    (-a).value v= -a.value v := rfl
@[simp] theorem value_sub {R : Type*} [CommRing R] (v : Fin 4 → R) (a b : Expression) :
    (a-b).value v=a.value v-b.value v := by change a.value v + -b.value v=_; ring
@[simp] theorem value_pow {R : Type*} [CommRing R] (v : Fin 4 → R) (a : Expression) (k : ℕ) :
    (a^k).value v=a.value v^k := by
  induction k with
  | zero => rw [pow_zero]; change ((1:ℕ):R)=1; norm_num
  | succ k ih =>
    change (a^k).value v*a.value v=_
    rw [ih,pow_succ]

theorem row_value (r : ChartRow) (v : Fin 4 → ℝ) :
    (r.affine .variableAt).value v=r.atPoint v := rfl

theorem chartExpr_real (rows : MassData ChartRow) (hi : Bool) (j : Fin 4) (v : Fin 4 → ℝ) :
    (chartExpr rows hi j).value v =
    shifted Nat.cast (chartData Nat.cast (rows.map (ChartRow.atPoint v)) hi) j := by
  cases hi <;> fin_cases j <;>
    simp only [chartExpr,shifted,chartData,MassData.map,value_add,value_sub,
      value_pow,row_value,Expression.value,Bool.false_eq_true,ite_false,ite_true]

def QuarticData.atRoot (g : QuarticData ℝ) (l : ℝ) :=
  (((g.g0*l+g.g1)*l+g.g2)*l+g.g3)*l+g.g4

theorem shifted_positive {g : QuarticData ℝ} {s v : ℝ} (hs : g.top=g.den*s)
    (hg : 0 < g.g0) (hden : 0 < g.den) (hv : 0 < v)
    (hcoeff : ∀ j, 0 ≤ shifted Nat.cast g j) : 0 < g.atRoot (s+v) := by
  have hid : g.den^4*g.atRoot (s+v) =
      g.g0*(g.den*v)^4+shifted Nat.cast g 3*(g.den*v)^3+
      shifted Nat.cast g 2*(g.den*v)^2+shifted Nat.cast g 1*(g.den*v)+shifted Nat.cast g 0 := by
    simp [shifted,QuarticData.atRoot,hs]
    ring
  have hpos : 0 < g.den*v := mul_pos hden hv
  have pos := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos hg (pow_pos hpos 4)) (mul_nonneg (hcoeff 3) (pow_nonneg hpos.le 3)))
          (mul_nonneg (hcoeff 2) (sq_nonneg (g.den*v))))
      (mul_nonneg (hcoeff 1) hpos.le)) (hcoeff 0)
  exact pos_of_mul_pos_right (pos.trans_eq hid.symm) (pow_nonneg hden.le 4)

def scaledData (m x y p z w d : ℝ) : MassData ℝ := ⟨m*x,m*y,m*p,m*z,m*w,m*d⟩

def endpointValue (hi : Bool) (d : ℝ) : ℝ := if hi then 441*d^2 else 0

theorem scaled_chart_algebra {x y p z w : ℝ} (h : x+y+p+z+w=1) (m d : ℝ) (hi : Bool) :
    let g := chartData Nat.cast (scaledData m x y p z w d) hi
    let t := endpointValue hi d
    g.g0 = (if hi then m^5 else m) ∧
    g.den = (if hi then 400000*m^5 else 400000*m) ∧
    g.top=g.den*(m*fiveTestThreshold x p z w d t) ∧
    ∀ l, g.atRoot (m*l)=(if hi then m^9 else m^5)*Five.endpointQuartic l x y p z w t := by
  have mass : m*x+m*y+m*p+m*z+m*w=m := by
    simp only [←mul_add,h,mul_one]
  have iso : y=1-x-p-z-w := by linarith only [h]
  cases hi <;>
    simp only [chartData,scaledData,endpointValue,QuarticData.atRoot,Bool.false_eq_true,
      ite_true,ite_false,mass] <;>
    refine ⟨by trivial,by first | trivial | (norm_num; ring),?_,?_⟩
  all_goals try intro l
  all_goals simp only [fiveTestThreshold,Five.endpointQuartic,Five.baseG,Five.baseF,Five.baseCubic,
    fiveDensity,fiveVariance,iso]
  all_goals (push_cast; ring)

/-- The chart tests give positivity for every positive spectral increment. -/
theorem normalized_chart_positive {x y p z w d m : ℝ} (h : x+y+p+z+w=1)
    (hm : 0 < m) (hi : Bool) (u : ℝ) (hu : 0 < u)
    (test : ∀ j, 0 ≤ shifted Nat.cast (chartData Nat.cast (scaledData m x y p z w d) hi) j) :
    0 < Five.endpointQuartic (fiveTestThreshold x p z w d (endpointValue hi d)+u) x y p z w
        (endpointValue hi d) := by
  obtain ⟨hg,hd,ht,hq⟩ := scaled_chart_algebra h m d hi
  have hg' : 0<(chartData Nat.cast (scaledData m x y p z w d) hi).g0 := by rw [hg]; split <;> positivity
  have hd' : 0<(chartData Nat.cast (scaledData m x y p z w d) hi).den := by rw [hd]; split <;> positivity
  have pos := shifted_positive ht hg' hd' (mul_pos hm hu) test
  rw [←mul_add,hq] at pos
  exact pos_of_mul_pos_right pos (by split <;> positivity)

end
end IntervalSpread.Certificate
end

-- module ConeCover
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

-- module NearClosed
section
namespace IntervalSpread.Certificate
open Filter
noncomputable section

def nearScaledQuartic (c : ℝ) (hi : Bool) (g : QuarticData ℝ) : QuarticData ℝ :=
  let k : ℕ := if hi then 5 else 1
  ⟨c^k*g.g0,c^(k+1)*g.g1,c^(k+2)*g.g2,c^(k+3)*g.g3,c^(k+4)*g.g4,
   c^(k+1)*g.top,c^k*g.den⟩

theorem near_chart_scale_data (c : ℝ) (m : MassData ℝ) (hi : Bool) :
    chartData Nat.cast (m.map (c*·)) hi = nearScaledQuartic c hi (chartData Nat.cast m hi) := by
  cases hi <;> simp only [chartData,MassData.map,nearScaledQuartic,Bool.false_eq_true,ite_true,ite_false]
  all_goals congr 1 <;> ring

theorem near_chart_scale_shift (c : ℝ) (m : MassData ℝ) (hi : Bool) (j : Fin 4) :
    shifted Nat.cast (chartData Nat.cast (m.map (c*·)) hi) j =
      c^(if hi then 29-6*j.val else 9-2*j.val) * shifted Nat.cast (chartData Nat.cast m hi) j := by
  rw [near_chart_scale_data]
  generalize chartData Nat.cast m hi = g
  cases hi <;> fin_cases j <;> norm_num [nearScaledQuartic,shifted] <;> ring

def ChartRow.nearDeform (s : FiveTuple ℝ) (r : ChartRow) (t : ℝ) := r.hom s+t*r.a

private theorem nearDeform_affine (s : FiveTuple ℝ) (r : ChartRow) {t : ℝ} (h : 0 < s.a+t) :
    (1/(s.a+t))*r.nearDeform s t =
      r.atPoint ![s.b/(s.a+t),s.c/(s.a+t),s.d/(s.a+t),s.e/(s.a+t)] := by
  simp [ChartRow.nearDeform,ChartRow.hom,ChartRow.atPoint]
  field_simp
  ring

theorem near_chart_closed {rows : MassData ChartRow} {s : FiveTuple ℝ} (hw : ConeWeights s)
    (hi : Bool) (j : Fin 4)
    (hp : ∀ v : Fin 4 → ℝ, (∀ i, 0 ≤ v i) →
      0 ≤ shifted Nat.cast (chartData Nat.cast (rows.map (ChartRow.atPoint v)) hi) j) :
    0 ≤ shifted Nat.cast (chartData Nat.cast (rows.map (ChartRow.hom s)) hi) j := by
  let f (t : ℝ) := rows.map (fun r => r.nearDeform s t)
  let g (t : ℝ) := shifted Nat.cast (chartData Nat.cast (f t) hi) j
  have h0 : f 0=rows.map (ChartRow.hom s) := by simp [f,MassData.map,ChartRow.nearDeform]
  have hp' (t : ℝ) (h : 0<t) : 0 ≤ g t := by
    have q := add_pos_of_nonneg_of_pos hw.1 h
    let v : Fin 4 → ℝ := ![s.b/(s.a+t),s.c/(s.a+t),s.d/(s.a+t),s.e/(s.a+t)]
    have hv : ∀ i, 0 ≤ v i := by
      obtain ⟨ha,hb,hc,hd,he⟩ := hw
      intro i; fin_cases i <;> simp [v] <;> positivity
    have eq : (f t).map ((1/(s.a+t))*·)=rows.map (ChartRow.atPoint v) := by
      simp only [f,MassData.map,nearDeform_affine s _ q,v]
    have p := hp v hv
    rw [←eq,near_chart_scale_shift] at p
    exact (mul_nonneg_iff_of_pos_left (pow_pos (one_div_pos.mpr q) _)).mp p
  have hc (r : ChartRow) : Continuous (r.nearDeform s) := by unfold ChartRow.nearDeform; fun_prop
  have cont : Continuous g := by
    cases hi <;> fin_cases j <;> norm_num [g,f,chartData,shifted,MassData.map] <;>
      fun_prop (disch := assumption)
  rw [←h0]
  change 0 ≤ g 0
  apply ge_of_tendsto (cont.continuousAt.mono_left (nhdsWithin_le_nhds :
    nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0))
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hp' t ht)

end
end IntervalSpread.Certificate
end

-- module NearTaylorCombine
section
namespace IntervalSpread.Certificate

/-- Clear the denominator of a quartic evaluated at b/r. -/
def scaledTaylorQuartic (r b e₀ e₁ e₂ e₃ e₄ : ℝ) : ℝ :=
  r^4*e₀ + b*r^3*e₁ + b^2*r^2*e₂ + b^3*r*e₃ + b^4*e₄

/-- The quadratic part is kept exactly. The last two Taylor terms are
bounded separately on each simplex. The lower bounds may have either sign. -/
theorem near_quadratic_certificate
    (r b e₀ e₁ e₂ e₃ e₄ k₃ k₄ : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h₃ : 0 ≤ 1000000*e₃ - r*k₃) (h₄ : 0 ≤ 1000000*e₄ - r^2*k₄)
    (hc : 0 ≤ 1000000*(r^2*e₀ + b*r*e₁ + b^2*e₂) + b^3*k₃ + b^4*k₄) :
    0 ≤ scaledTaylorQuartic r b e₀ e₁ e₂ e₃ e₄ := by
  have h : 0 ≤ 1000000 * scaledTaylorQuartic r b e₀ e₁ e₂ e₃ e₄ := calc
    0 ≤ r^2*(1000000*(r^2*e₀ + b*r*e₁ + b^2*e₂) + b^3*k₃ + b^4*k₄)
        + b^3*r*(1000000*e₃ - r*k₃) + b^4*(1000000*e₄ - r^2*k₄) := by positivity
    _ = _ := by unfold scaledTaylorQuartic; ring
  linarith

/-- The cubic part is kept exactly on a simplex where the quadratic certificate
loses a coefficient. -/
theorem near_cubic_certificate
    (r b e₀ e₁ e₂ e₃ e₄ k₄ : ℝ) (hr : 0 ≤ r) (_hb : 0 ≤ b)
    (h₄ : 0 ≤ 1000000*e₄ - r*k₄)
    (hc : 0 ≤ 1000000*(r^3*e₀ + b*r^2*e₁ + b^2*r*e₂ + b^3*e₃) + b^4*k₄) :
    0 ≤ scaledTaylorQuartic r b e₀ e₁ e₂ e₃ e₄ := by
  have h : 0 ≤ 1000000 * scaledTaylorQuartic r b e₀ e₁ e₂ e₃ e₄ := calc
    0 ≤ r*(1000000*(r^3*e₀ + b*r^2*e₁ + b^2*r*e₂ + b^3*e₃) + b^4*k₄)
        + b^4*(1000000*e₄ - r*k₄) := by positivity
    _ = _ := by unfold scaledTaylorQuartic; ring
  linarith

end IntervalSpread.Certificate
end

-- module NearJets
section
namespace IntervalSpread.Certificate

structure NearJet (R : Type*) where
  e0 : R
  e1 : R
  e2 : R
  e3 : R
  e4 : R

def nearJet {R : Type*} [Add R] [Mul R] [HPow R ℕ R] (c : ℕ → R)
    (g : QuarticData R) (h1 h2 h3 h4 s : R) (j : Fin 4) : NearJet R :=
  let t := g.top
  let d := g.den
  let h0' := ((h1*t+h2*d)*t+h3*d^(2:ℕ))*t*d+h4*d^(4:ℕ)
  let h1' := ((c 3*h1*t+c 2*h2*d)*t+h3*d^(2:ℕ))*d
  let h2' := (c 3*h1*t+h2*d)*d
  let h3' := h1*d
  match j.val with
  | 0 => ⟨shifted c g 0, c 1*s^(1:ℕ)*(shifted c g 1)+c 1*s^(0:ℕ)*h0', c 1*s^(2:ℕ)*(shifted c g 2)+c 1*s^(1:ℕ)*h1', c 1*s^(3:ℕ)*(shifted c g 3)+c 1*s^(2:ℕ)*h2', c 1*s^(4:ℕ)*g.g0+c 1*s^(3:ℕ)*h3'⟩
  | 1 => ⟨shifted c g 1, c 2*s^(1:ℕ)*(shifted c g 2)+c 1*s^(0:ℕ)*h1', c 3*s^(2:ℕ)*(shifted c g 3)+c 2*s^(1:ℕ)*h2', c 4*s^(3:ℕ)*g.g0+c 3*s^(2:ℕ)*h3', c 0⟩
  | 2 => ⟨shifted c g 2, c 3*s^(1:ℕ)*(shifted c g 3)+c 1*s^(0:ℕ)*h2', c 6*s^(2:ℕ)*g.g0+c 3*s^(1:ℕ)*h3', c 0, c 0⟩
  | _ => ⟨shifted c g 3, c 4*s^(1:ℕ)*g.g0+c 1*s^(0:ℕ)*h3', c 0, c 0, c 0⟩

def nearHigh {R : Type*} [Add R] [Mul R] (g : QuarticData R)
    (h1 h2 h3 h4 r b s : R) : QuarticData R :=
  ⟨r*g.g0,r*g.g1+b*h1,r*g.g2+b*h2,r*g.g3+b*h3,r*g.g4+b*h4,g.top*r+b*s,g.den*r⟩

theorem nearJet_expansion (g : QuarticData ℝ) (h1 h2 h3 h4 r b s : ℝ) (j : Fin 4) :
    let e := nearJet Nat.cast g h1 h2 h3 h4 s j
    r^j.val * shifted Nat.cast (nearHigh g h1 h2 h3 h4 r b s) j =
      r * scaledTaylorQuartic r b e.e0 e.e1 e.e2 e.e3 e.e4 := by
  fin_cases j <;> norm_num [nearJet,nearHigh,shifted,scaledTaylorQuartic] <;> ring <;> simp

structure NearData (R : Type*) where
  g : QuarticData R
  n : R
  b : R
  s : R
  h1 : R
  h2 : R
  h3 : R
  h4 : R

def nearData {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] [HPow R ℕ R]
    (c : ℕ → R) (m : MassData R) : NearData R :=
  let x := m.x
  let y := m.y
  let p := m.p
  let z := m.z
  let w := m.w
  let n := x+y+p+z+w
  let den := x^(2:ℕ)+(p+w)^(2:ℕ)+c 2*w*z
  let v := (x^(3:ℕ)+p*(p+w)^(2:ℕ)+z*w^(2:ℕ)+w*(p+z+w)^(2:ℕ))*n-den^(2:ℕ)
  let g := chartData c m false
  ⟨g,n,c 441*m.gap^(2:ℕ),c 9375*n^(4:ℕ)-c 448728*v,
   n^(2:ℕ)*(p*x+w*x-w*z)-n*g.g2+den*g.g1,
   n^(2:ℕ)*w*z*(p+x)-n*g.g3+den*g.g2,
   -(n^(2:ℕ))*p*w*x*z-n*g.g4+den*g.g3,den*g.g4⟩

theorem nearData_high (m : MassData ℝ) :
    let a := nearData Nat.cast m
    chartData Nat.cast m true = nearHigh a.g a.h1 a.h2 a.h3 a.h4 (a.n^4) a.b a.s := by
  simp only [nearData,nearHigh,chartData,ite_true,Bool.false_eq_true,ite_false,pow_succ _ 4]

end IntervalSpread.Certificate
end

-- module NearResiduals
section
namespace IntervalSpread.Certificate

structure NearResiduals (R : Type*) where
  third : R
  fourth : R
  residual : R

/-- The signed lower bounds l3 and l4 are integers in millionths. -/
def nearResiduals {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] [HPow R ℕ R]
    (c : ℕ → R) (a : NearData R) (j : Fin 4) (l3 l4 : R) (cubic : Bool) : NearResiduals R :=
  let q := c 1000000
  let n := a.n
  let r := n^(4:ℕ)
  let b := a.b
  let e := nearJet c a.g a.h1 a.h2 a.h3 a.h4 a.s j
  let A := (c 400000)^(4-j.val)
  let base := 9-2*j.val
  if cubic then
    let k4 := l4*A*n^(base+4)
    ⟨c 0, q*e.e4-r*k4,
      q*(r^(3:ℕ)*e.e0+b*r^(2:ℕ)*e.e1+b^(2:ℕ)*r*e.e2+b^(3:ℕ)*e.e3)+b^(4:ℕ)*k4⟩
  else
    let k3 := l3*A*n^(base+2)
    let k4 := l4*A*n^base
    ⟨q*e.e3-r*k3, q*e.e4-r^(2:ℕ)*k4,
      q*(r^(2:ℕ)*e.e0+b*r*e.e1+b^(2:ℕ)*e.e2)+b^(3:ℕ)*k3+b^(4:ℕ)*k4⟩

theorem nearResiduals_sound (a : NearData ℝ) (j : Fin 4) (l3 l4 : ℝ) (cubic : Bool)
    (hn : 0 < a.n) (hb : 0 ≤ a.b)
    (h : let u := nearResiduals Nat.cast a j l3 l4 cubic
         0 ≤ u.third ∧ 0 ≤ u.fourth ∧ 0 ≤ u.residual) :
    0 ≤ shifted Nat.cast (nearHigh a.g a.h1 a.h2 a.h3 a.h4 (a.n^4) a.b a.s) j := by
  let e := nearJet Nat.cast a.g a.h1 a.h2 a.h3 a.h4 a.s j
  have hr : 0 < a.n^4 := pow_pos hn _
  have hq : 0 ≤ scaledTaylorQuartic (a.n^4) a.b e.e0 e.e1 e.e2 e.e3 e.e4 := by
    cases cubic
    · exact near_quadratic_certificate _ _ _ _ _ _ _ _ _ hr.le hb h.1 h.2.1 h.2.2
    · exact near_cubic_certificate _ _ _ _ _ _ _ _ hr.le hb h.2.1 h.2.2
  have hmul := mul_nonneg hr.le hq
  change 0 ≤ a.n^4 * scaledTaylorQuartic _ _ _ _ _ _ _ at hmul
  rw [← nearJet_expansion a.g a.h1 a.h2 a.h3 a.h4 (a.n^4) a.b a.s j] at hmul
  exact (mul_nonneg_iff_of_pos_left (pow_pos hr j.val)).mp hmul

end IntervalSpread.Certificate
end

-- module NearTestTransfer
section
namespace IntervalSpread.Certificate
noncomputable section

def NearResiduals.map {R S : Type*} (f : R → S) (a : NearResiduals R) : NearResiduals S :=
  ⟨f a.third,f a.fourth,f a.residual⟩

set_option maxHeartbeats 3000000 in
theorem nearResidual_value (m : MassData Expression) (j : Fin 4)
    (l3 l4 : Expression) (cubic : Bool) (v : Fin 4 → ℝ) :
    (nearResiduals Expression.number (nearData Expression.number m) j l3 l4 cubic).map
      (fun e => e.value v) =
    nearResiduals Nat.cast (nearData Nat.cast (m.map (fun e => e.value v))) j
      (l3.value v) (l4.value v) cubic := by
  cases cubic <;> fin_cases j <;>
    simp [NearResiduals.map,nearResiduals,nearData,nearJet,shifted,chartData,MassData.map,
      Expression.value]

theorem row_constant_lower (r : ChartRow) (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (r.a : ℝ) ≤ r.atPoint v := by
  unfold ChartRow.atPoint
  linarith only [mul_nonneg (Nat.cast_nonneg r.b) (hv 0),
    mul_nonneg (Nat.cast_nonneg r.c) (hv 1),mul_nonneg (Nat.cast_nonneg r.d) (hv 2),
    mul_nonneg (Nat.cast_nonneg r.e) (hv 3)]

theorem near_row_high (m : MassData ChartRow) (j : Fin 4) (l3 l4 : Expression) (cubic : Bool)
    (hm : 0 < m.x.a+m.y.a+m.p.a+m.z.a+m.w.a) (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (pass : let u := nearResiduals Expression.number
             (nearData Expression.number (m.map (ChartRow.affine .variableAt))) j l3 l4 cubic
            0 ≤ u.third.value v ∧ 0 ≤ u.fourth.value v ∧ 0 ≤ u.residual.value v) :
    0 ≤ shifted Nat.cast (chartData Nat.cast (m.map (ChartRow.atPoint v)) true) j := by
  let p := m.map (ChartRow.atPoint v)
  have hpos : 0 < (nearData Nat.cast p).n := by
    change 0 < m.x.atPoint v+m.y.atPoint v+m.p.atPoint v+m.z.atPoint v+m.w.atPoint v
    have h : (0:ℝ) < m.x.a+m.y.a+m.p.a+m.z.a+m.w.a := by exact_mod_cast hm
    linarith only [h,row_constant_lower m.x v hv,row_constant_lower m.y v hv,
      row_constant_lower m.p v hv,row_constant_lower m.z v hv,row_constant_lower m.w v hv]
  let tests := nearResiduals Expression.number (nearData Expression.number
    (m.map (ChartRow.affine .variableAt))) j l3 l4 cubic
  let realTests := nearResiduals Nat.cast (nearData Nat.cast p) j (l3.value v) (l4.value v) cubic
  let good (u : NearResiduals ℝ) := 0 ≤ u.third ∧ 0 ≤ u.fourth ∧ 0 ≤ u.residual
  have G : good (tests.map (fun e => e.value v)) := pass
  have he : tests.map (fun e => e.value v) = realTests :=
    nearResidual_value (m.map (ChartRow.affine .variableAt)) j l3 l4 cubic v
  have realGood : good realTests := he ▸ G
  change 0 ≤ shifted Nat.cast (chartData Nat.cast p true) j
  rw [nearData_high]
  exact nearResiduals_sound _ j (l3.value v) (l4.value v) cubic hpos (by
    change 0 ≤ 441*p.gap^2
    positivity) realGood

end
end IntervalSpread.Certificate
end

-- module SlicedSigns
section
namespace IntervalSpread.Certificate.Expression
open MvPolynomial Finset

/-- Largest exponent produced by the positional substitution, before cancellation. -/
def packedDegree (d : ℕ) : Expression → ℕ
  | .number _ => 0
  | .variableAt i => d^(i:ℕ)
  | .add a b => max (packedDegree d a) (packedDegree d b)
  | .mul a b => packedDegree d a + packedDegree d b
  | .neg a => packedDegree d a

theorem value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin 4 → R) (e : Expression) :
    f (e.value v) = e.value (fun i => f (v i)) := by
  induction e <;> simp [value, *]

theorem packedDegree_bound (e : Expression) (d : ℕ) :
    (e.value (fun i => (Polynomial.X : Polynomial ℤ)^(d^(i:ℕ)))).natDegree ≤
      e.packedDegree d := by
  induction e with
  | number n => simp [value,packedDegree]
  | variableAt i => simp [value,packedDegree]
  | add a b ha hb =>
    exact (Polynomial.natDegree_add_le ..).trans (max_le_max ha hb)
  | mul a b ha hb => exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
  | neg a ha => simpa only [value,packedDegree,Polynomial.natDegree_neg] using ha

def shortMask (e : Expression) (d w : ℕ) : Bool :=
  let g := guardMask w (e.packedDegree d+1)
  let v := fun i : Fin 4 => ((2:ℤ)^(w+1))^(d^(i:ℕ))
  decide ((((g:ℤ)+e.value v).toNat &&& g)=g)

theorem compressed_mask_certified {e : Expression} {d w : ℕ} (hdeg : e.degree<d)
    (hsize : e.majorant<2^w) (test : e.shortMask d w=true)
    (v : Fin 4 → ℝ) (hv : ∀ i, 0≤v i) : 0≤e.value v := by
  classical
  let p := e.parts.1
  let q := e.parts.2
  let P := compressed d p-compressed d q
  have heq : P = e.value (fun i => (Polynomial.X : Polynomial ℤ)^(d^(i:ℕ))) := by
    apply Polynomial.funext
    intro t
    simp only [P,p,q,Polynomial.eval_sub,compressed_eval,parts_value]
    symm
    simpa using value_map (Polynomial.evalRingHom t)
      (fun i : Fin 4 => (Polynomial.X : Polynomial ℤ)^(d^(i:ℕ))) e
  have hd : P.natDegree < e.packedDegree d+1 := heq ▸ Nat.lt_succ_of_le (packedDegree_bound e d)
  obtain ⟨dp,dq⟩ := e.parts_degree
  have hB := e.parts_majorant
  have bound : max (MvPolynomial.eval (fun _ => 1) p) (MvPolynomial.eval (fun _ => 1) q) < 2^w :=
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans_lt (hB ▸ hsize)
  have coef (i : ℕ) : |P.coeff i| < (2:ℤ)^w := by
    have hp := compressed_coeff_bound d p i
    have hq := compressed_coeff_bound d q i
    have H := max_lt_iff.mp bound
    have hp' : ((MvPolynomial.eval (fun _ => 1) p : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast H.1
    have hq' : ((MvPolynomial.eval (fun _ => 1) q : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast H.2
    dsimp only [P]
    rw [Polynomial.coeff_sub,abs_lt]
    constructor <;> linarith
  have check := of_decide_eq_true test
  have mask : (((guardMask w (e.packedDegree d+1) : ℕ) : ℤ) +
      P.eval ((2:ℤ)^(w+1))).toNat &&& guardMask w (e.packedDegree d+1) =
        guardMask w (e.packedDegree d+1) := by
    simpa only [P,p,q,Polynomial.eval_sub,compressed_eval,parts_value] using check
  have ord (a : Fin 4 →₀ ℕ) : q.coeff a ≤ p.coeff a := by
    by_cases ha : a ∈ q.support
    · have digs := bounded_digits (dq.trans_lt hdeg) ha
      have H := coeff_nonneg_of_mask hd (fun i _ => coef i) mask (exponentCode d a)
      dsimp only [P] at H
      rw [Polynomial.coeff_sub,compressed_coeff (dp.trans_lt hdeg) digs,
        compressed_coeff (dq.trans_lt hdeg) digs] at H
      exact_mod_cast sub_nonneg.mp H
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  rw [←parts_value,sub_nonneg,MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq']
  have inc : e.parts.2.support ⊆ e.parts.1.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    have H : e.parts.2.coeff a ≤ e.parts.1.coeff a := ord a
    omega
  apply le_trans (Finset.sum_le_sum (s:=e.parts.2.support) (fun a _ =>
    mul_le_mul_of_nonneg_right (show (e.parts.2.coeff a:ℝ) ≤ (e.parts.1.coeff a:ℝ) by exact_mod_cast ord a)
      (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i)))))
  exact sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i))))

end IntervalSpread.Certificate.Expression
end

-- module ParitySigns
section
namespace IntervalSpread.Certificate.Expression

/-- Keep zero coefficients from contributing to the syntactic degree or size. -/
def psAdd : Expression → Expression → Expression
  | .number 0, b => b
  | a, .number 0 => a
  | a,b => .add a b

def psMul : Expression → Expression → Expression
  | .number 0, _ => .number 0
  | _, .number 0 => .number 0
  | .number 1, b => b
  | a, .number 1 => a
  | a,b => .mul a b

def psNeg : Expression → Expression
  | .number 0 => .number 0
  | a => .neg a

@[simp] theorem psAdd_value {R : Type*} [CommRing R] (v : Fin 4 → R) (a b : Expression) :
    (psAdd a b).value v = a.value v + b.value v := by
  unfold psAdd
  split <;> simp [value]

@[simp] theorem psMul_value {R : Type*} [CommRing R] (v : Fin 4 → R) (a b : Expression) :
    (psMul a b).value v = a.value v * b.value v := by
  unfold psMul
  split <;> simp [value]

@[simp] theorem psNeg_value {R : Type*} [CommRing R] (v : Fin 4 → R) (a : Expression) :
    (psNeg a).value v = -a.value v := by
  unfold psNeg
  split <;> simp [value]

def parityParts (i : Fin 4) : Expression → Expression × Expression
  | .number n => (.number n,.number 0)
  | .variableAt j => if j=i then (.number 0,.number 1) else (.variableAt j,.number 0)
  | .neg e => let (a,b) := parityParts i e; (psNeg a,psNeg b)
  | .add e f =>
    let (a,b) := parityParts i e
    let (c,d) := parityParts i f
    (psAdd a c,psAdd b d)
  | .mul e f =>
    let (a,b) := parityParts i e
    let (c,d) := parityParts i f
    (psAdd (psMul a c) (psMul (.variableAt i) (psMul b d)),psAdd (psMul a d) (psMul b c))

theorem parityParts_value {R : Type*} [CommRing R] (v : Fin 4 → R) (i : Fin 4)
    (e : Expression) :
    let w := Function.update v i ((v i)^2)
    e.value v = (parityParts i e).1.value w + v i*(parityParts i e).2.value w := by
  let w := Function.update v i ((v i)^2)
  change e.value v = (parityParts i e).1.value w + v i*(parityParts i e).2.value w
  induction e with
  | number n => simp [parityParts,value]
  | variableAt j => by_cases h : j=i <;> simp [parityParts,value,w,h]
  | neg e ih => simp only [parityParts,value,psNeg_value]; rw [ih]; ring
  | add e f he hf => simp only [parityParts,value,psAdd_value]; rw [he,hf]; ring
  | mul e f he hf =>
    simp only [parityParts,value,psAdd_value,psMul_value]
    rw [he,hf]
    simp only [w,Function.update_self]
    ring

theorem nonneg_of_parity (i : Fin 4) (e : Expression)
    (h : ∀ w : Fin 4 → ℝ, (∀ j, 0≤w j) →
      0≤(parityParts i e).1.value w ∧ 0≤(parityParts i e).2.value w)
    (v : Fin 4 → ℝ) (hv : ∀ j, 0≤v j) : 0≤e.value v := by
  let w := Function.update v i ((v i)^2)
  have hw (j : Fin 4) : 0≤w j := by
    by_cases hj : j=i <;> simp [w,hj,hv]
  obtain ⟨even,odd⟩ := h w hw
  rw [parityParts_value v i e]
  exact add_nonneg even (mul_nonneg (hv i) odd)

end IntervalSpread.Certificate.Expression
end

-- module ParityBounds
section
namespace IntervalSpread.Certificate.Expression

def weightedDeg (w : Fin 4 → ℕ) : Expression → ℕ
  | .number _ => 0
  | .variableAt i => w i
  | .neg a => weightedDeg w a
  | .add a b => max (weightedDeg w a) (weightedDeg w b)
  | .mul a b => weightedDeg w a + weightedDeg w b

private def Grade (w : Fin 4 → ℕ) (e : Expression) (offset bound : ℕ) : Prop :=
  e=.number 0 ∨ weightedDeg w e + offset ≤ bound

private theorem grade_mono {w a k d D} (h : Grade w a k d) (le : d≤D) :
    Grade w a k D := h.imp_right (fun t => t.trans le)

private theorem psAdd_deg (w : Fin 4 → ℕ) (a b : Expression) :
    weightedDeg w (psAdd a b) ≤ max (weightedDeg w a) (weightedDeg w b) := by
  unfold psAdd; split <;> simp [weightedDeg]

private theorem psMul_deg (w : Fin 4 → ℕ) (a b : Expression) :
    weightedDeg w (psMul a b) ≤ weightedDeg w a + weightedDeg w b := by
  unfold psMul; split <;> simp [weightedDeg]

private theorem grade_add {w a b k d} (ha : Grade w a k d) (hb : Grade w b k d) :
    Grade w (psAdd a b) k d := by
  rcases ha with rfl|A
  · simpa [psAdd] using hb
  rcases hb with rfl|B
  · have h : psAdd a (.number 0)=a := by cases a with
      | number n => cases n <;> rfl
      | _ => rfl
    rw [h]; exact Or.inr A
  right
  have := psAdd_deg w a b
  omega

private theorem grade_mul {w a b ka kb da db} (ha : Grade w a ka da) (hb : Grade w b kb db) :
    Grade w (psMul a b) (ka+kb) (da+db) := by
  rcases ha with rfl|A
  · left; rfl
  rcases hb with rfl|B
  · left
    cases a with
    | number n => cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    | _ => rfl
  right
  have := psMul_deg w a b
  omega

private theorem grade_neg {w a k d} (ha : Grade w a k d) : Grade w (psNeg a) k d := by
  rcases ha with rfl|A
  · left; rfl
  right
  unfold psNeg; split <;> simpa [weightedDeg] using A

private theorem grade_carry {w i a d} (h : Grade w a (w i) d) :
    Grade w (psMul (.variableAt i) a) 0 d := by
  rcases h with rfl|h
  · left; rfl
  right
  have H := psMul_deg w (.variableAt i) a
  simp only [weightedDeg] at H
  omega

theorem parity_degree (w : Fin 4 → ℕ) (i : Fin 4) (e : Expression) :
    let W := Function.update w i (w i+w i)
    Grade W (parityParts i e).1 0 (weightedDeg w e) ∧
    Grade W (parityParts i e).2 (w i) (weightedDeg w e) := by
  let W := Function.update w i (w i+w i)
  induction e with
  | number n =>
    exact ⟨Or.inr (by simp [weightedDeg,parityParts]),Or.inl rfl⟩
  | variableAt j =>
    by_cases h : j=i
    · subst j
      simp [parityParts,Grade,weightedDeg]
    · simp [parityParts,Grade,weightedDeg,h]
  | neg a ih =>
    exact ⟨grade_neg ih.1,grade_neg ih.2⟩
  | add a b ha hb =>
    exact ⟨grade_add (grade_mono ha.1 (le_max_left _ _)) (grade_mono hb.1 (le_max_right _ _)),
      grade_add (grade_mono ha.2 (le_max_left _ _)) (grade_mono hb.2 (le_max_right _ _))⟩
  | mul a b ha hb =>
    have oddprod := grade_mul ha.2 hb.2
    have oddprod' : Grade W (psMul (parityParts i a).2 (parityParts i b).2) (W i)
        (weightedDeg w a+weightedDeg w b) := by simpa [W] using oddprod
    exact ⟨grade_add (grade_mul ha.1 hb.1) (grade_carry oddprod'),
      grade_add (by simpa only [Nat.zero_add,weightedDeg] using grade_mul ha.1 hb.2) (by simpa only [Nat.add_zero,weightedDeg] using grade_mul ha.2 hb.1)⟩

@[simp] theorem majorant_psAdd (a b : Expression) :
    (psAdd a b).majorant=a.majorant+b.majorant := by unfold psAdd; split <;> simp [majorant]

@[simp] theorem majorant_psMul (a b : Expression) :
    (psMul a b).majorant=a.majorant*b.majorant := by unfold psMul; split <;> simp [majorant]

@[simp] theorem majorant_psNeg (a : Expression) :
    (psNeg a).majorant=a.majorant := by unfold psNeg; split <;> simp [majorant]

theorem parity_majorant (i : Fin 4) (e : Expression) :
    (parityParts i e).1.majorant+(parityParts i e).2.majorant=e.majorant := by
  induction e with
  | number n => simp [parityParts,majorant]
  | variableAt j => by_cases h : j=i <;> simp [parityParts,majorant,h]
  | neg a ha => simpa [parityParts,majorant] using ha
  | add a b ha hb => simp only [parityParts,majorant_psAdd,majorant]; omega
  | mul a b ha hb =>
    simp only [parityParts,majorant_psAdd,majorant_psMul,majorant,one_mul,←ha,←hb]
    ring

theorem parity_eval_even (i : Fin 4) (e : Expression) (v : Fin 4 → ℤ) (t : ℤ) :
    2*(parityParts i e).1.value (Function.update v i (t^2)) =
      e.value (Function.update v i t)+e.value (Function.update v i (-t)) := by
  rw [parityParts_value (Function.update v i t) i e,
    parityParts_value (Function.update v i (-t)) i e]
  simp [Function.update_idem]
  ring

theorem parity_eval_odd (i : Fin 4) (e : Expression) (v : Fin 4 → ℤ) (t : ℤ) :
    (2*t)*(parityParts i e).2.value (Function.update v i (t^2)) =
      e.value (Function.update v i t)-e.value (Function.update v i (-t)) := by
  rw [parityParts_value (Function.update v i t) i e,
    parityParts_value (Function.update v i (-t)) i e]
  simp [Function.update_idem]
  ring

end IntervalSpread.Certificate.Expression
end

-- module FarWeightedCode
section
namespace IntervalSpread.Certificate
open Finset MvPolynomial

def totalExponents (a : Fin 4 →₀ ℕ) := a 0+a 1+a 2+a 3

def weightCode (W : Fin 4 → ℕ) (a : Fin 4 →₀ ℕ) := ∑ i,W i*a i

def Separates (W : Fin 4 → ℕ) (h : ℕ) : Prop :=
  ∀ a b : Fin 4 →₀ ℕ, totalExponents a≤h → totalExponents b≤h → weightCode W a=weightCode W b → a=b

theorem support_sum {p : MvPolynomial (Fin 4) ℕ} {a} (ha : a∈p.support) :
    totalExponents a≤p.totalDegree := by
  have H := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by intro; rfl),Fin.sum_univ_four] at H
  exact H

noncomputable def weightPoly (W : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) : Polynomial ℤ :=
  ∑ a ∈ p.support, Polynomial.monomial (weightCode W a) (p.coeff a : ℤ)

theorem weight_coeff {W h} (sep : Separates W h) {p : MvPolynomial (Fin 4) ℕ}
    (hd : p.totalDegree≤h) {a : Fin 4 →₀ ℕ} (ha : totalExponents a≤h) :
    (weightPoly W p).coeff (weightCode W a)=(p.coeff a:ℤ) := by
  classical
  unfold weightPoly
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  · simp
  · intro b hb ne
    exact Polynomial.coeff_monomial_of_ne _ (fun eq => ne (sep _ _ ((support_sum hb).trans hd) ha eq.symm))
  · intro no
    simp [MvPolynomial.notMem_support_iff.mp no]

theorem weight_coeff_bound (W : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) (i : ℕ) :
    0≤(weightPoly W p).coeff i ∧ (weightPoly W p).coeff i ≤ (MvPolynomial.eval (fun _ => 1) p : ℕ) := by
  classical
  simp only [weightPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  constructor
  · exact sum_nonneg (fun _ _ => by split <;> positivity)
  · rw [MvPolynomial.eval_eq']
    simp only [one_pow,prod_const_one,mul_one,Nat.cast_sum]
    apply sum_le_sum
    intro a ha
    split <;> simp

theorem weight_eval (W : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) (b : ℤ) :
    (weightPoly W p).eval b=p.eval₂ (Nat.castRingHom ℤ) (fun i => b^(W i)) := by
  classical
  unfold weightPoly
  rw [Polynomial.eval_finsetSum,MvPolynomial.eval₂_eq']
  apply sum_congr rfl
  intro a ha
  rw [Polynomial.eval_monomial]
  simp only [←pow_mul,Finset.prod_pow_eq_pow_sum,weightCode]; rfl

namespace Expression
theorem weight_degree (e : Expression) (W : Fin 4 → ℕ) :
    (e.value (fun i => (Polynomial.X:Polynomial ℤ)^(W i))).natDegree ≤ weightedDeg W e := by
  induction e with
  | number n => simp [value,weightedDeg]
  | variableAt i => simp [value,weightedDeg]
  | add a b ha hb => exact (Polynomial.natDegree_add_le ..).trans (max_le_max ha hb)
  | mul a b ha hb => exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
  | neg a ha => simpa only [value,weightedDeg,Polynomial.natDegree_neg] using ha

def weightMask (e : Expression) (W : Fin 4 → ℕ) (w K : ℕ) : Bool :=
  let g := guardMask w K
  let v := fun i : Fin 4 => ((2:ℤ)^(w+1))^(W i)
  decide ((((g:ℤ)+e.value v).toNat &&& g)=g)

theorem weight_certified {e : Expression} {W : Fin 4 → ℕ} {h w K : ℕ} (sep : Separates W h) (hdeg : e.degree≤h)
    (hsize : e.majorant<2^w) (len : weightedDeg W e<K) (test : weightMask e W w K=true)
    (v : Fin 4 → ℝ) (hv : ∀ i, 0≤v i) : 0≤e.value v := by
  classical
  let p := e.parts.1
  let q := e.parts.2
  let P := weightPoly W p-weightPoly W q
  have heq : P = e.value (fun i => (Polynomial.X : Polynomial ℤ)^(W i)) := by
    apply Polynomial.funext
    intro t
    simp only [P,p,q,Polynomial.eval_sub,weight_eval,parts_value]
    symm
    simpa using value_map (Polynomial.evalRingHom t)
      (fun i : Fin 4 => (Polynomial.X : Polynomial ℤ)^(W i)) e
  have hd : P.natDegree < K := heq ▸ (weight_degree e W).trans_lt len
  obtain ⟨dp,dq⟩ := e.parts_degree
  have hB := e.parts_majorant
  have bound : max (MvPolynomial.eval (fun _ => 1) p) (MvPolynomial.eval (fun _ => 1) q) < 2^w :=
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans_lt (hB ▸ hsize)
  have coef (i : ℕ) : |P.coeff i| < (2:ℤ)^w := by
    have hp := weight_coeff_bound W p i
    have hq := weight_coeff_bound W q i
    have H := max_lt_iff.mp bound
    have hp' : ((MvPolynomial.eval (fun _ => 1) p : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast H.1
    have hq' : ((MvPolynomial.eval (fun _ => 1) q : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast H.2
    dsimp only [P]
    rw [Polynomial.coeff_sub,abs_lt]
    constructor <;> linarith
  have check := of_decide_eq_true test
  have mask : (((guardMask w (K) : ℕ) : ℤ) +
      P.eval ((2:ℤ)^(w+1))).toNat &&& guardMask w (K) =
        guardMask w (K) := by
    simpa only [P,p,q,Polynomial.eval_sub,weight_eval,parts_value] using check
  have ord (a : Fin 4 →₀ ℕ) : q.coeff a ≤ p.coeff a := by
    by_cases ha : a ∈ q.support
    · have digs := (support_sum ha).trans (dq.trans hdeg)
      have H := coeff_nonneg_of_mask hd (fun i _ => coef i) mask (weightCode W a)
      dsimp only [P] at H
      rw [Polynomial.coeff_sub,weight_coeff sep (dp.trans hdeg) digs,
        weight_coeff sep (dq.trans hdeg) digs] at H
      exact_mod_cast sub_nonneg.mp H
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  rw [←parts_value,sub_nonneg,MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq']
  have inc : e.parts.2.support ⊆ e.parts.1.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    have H : e.parts.2.coeff a ≤ e.parts.1.coeff a := ord a
    omega
  apply le_trans (Finset.sum_le_sum (s:=e.parts.2.support) (fun a _ =>
    mul_le_mul_of_nonneg_right (show (e.parts.2.coeff a:ℝ) ≤ (e.parts.1.coeff a:ℝ) by exact_mod_cast ord a)
      (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i)))))
  exact sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i))))

end Expression
end IntervalSpread.Certificate
end

-- module FarEvenOdd
section
namespace IntervalSpread.Certificate
open Polynomial Finset
noncomputable section

def polySlice (P : Polynomial ℤ) (n j : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range n, Polynomial.monomial k (P.coeff (2*k+j))

private theorem slice_coeff (P : Polynomial ℤ) {n i j : ℕ} (h : i<n) :
    (polySlice P n j).coeff i=P.coeff (2*i+j) := by
  simp [polySlice,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,h]

private theorem slice_degree (P : Polynomial ℤ) {n j : ℕ} (hn : 0<n) :
    (polySlice P n j).natDegree<n := by
  apply Nat.lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have := mem_range.mp hk
  exact (Polynomial.natDegree_monomial_le ..).trans (by rw [Nat.pred_eq_sub_one]; omega)

private theorem two_sums (P : Polynomial ℤ) (n : ℕ) (r : ℤ) :
    ∑ k ∈ range (2*n), P.coeff k*r^k =
      (polySlice P n 0).eval (r^2)+r*(polySlice P n 1).eval (r^2) := by
  induction n with
  | zero => simp [polySlice]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [polySlice,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_monomial,
      Nat.add_zero,←pow_mul]
    ring

theorem eval_parities {P : Polynomial ℤ} {n : ℕ} (hd : P.natDegree<2*n) (r : ℤ) (hr : r≠0) :
    (polySlice P n 0).eval (r^2) = (P.eval r+P.eval (-r))/2 ∧
    (polySlice P n 1).eval (r^2) = (P.eval r-P.eval (-r))/(2*r) := by
  have e (t : ℤ) : P.eval t = (polySlice P n 0).eval (t^2)+t*(polySlice P n 1).eval (t^2) := by
    rw [Polynomial.eval_eq_sum_range' hd]; exact two_sums P n t
  rw [e r,e (-r)]
  simp only [neg_sq]
  constructor
  · rw [show (polySlice P n 0).eval (r^2)+r*(polySlice P n 1).eval (r^2)+
        ((polySlice P n 0).eval (r^2)+ -r*(polySlice P n 1).eval (r^2)) =
        (polySlice P n 0).eval (r^2)*2 by ring,Int.mul_ediv_cancel _ (by decide : (2:ℤ)≠0)]
  · rw [show (polySlice P n 0).eval (r^2)+r*(polySlice P n 1).eval (r^2)-
        ((polySlice P n 0).eval (r^2)+ -r*(polySlice P n 1).eval (r^2)) =
        (polySlice P n 1).eval (r^2)*(2*r) by ring,Int.mul_ediv_cancel _ (mul_ne_zero (by decide) hr)]

theorem coeffs_of_evenOdd {P : Polynomial ℤ} {n k : ℕ} (hk : 0<k) (hd : P.natDegree<2*n)
    (bound : ∀ i, |P.coeff i| < (2:ℤ)^(2*k-1))
    (tests : let r := (2:ℤ)^k
      let g := guardMask (2*k-1) n
      (((g:ℤ)+(P.eval r+P.eval (-r))/2).toNat &&& g)=g ∧
      (((g:ℤ)+(P.eval r-P.eval (-r))/(2*r)).toNat &&& g)=g) : ∀ i,0≤P.coeff i := by
  let r := (2:ℤ)^k
  let w := 2*k-1
  have hn : 0<n := by omega
  have base : (2:ℤ)^(w+1)=r^2 := by
    have eq : w+1=k*2 := by dsimp [w]; omega
    rw [eq,pow_mul]
  obtain ⟨he,ho⟩ := eval_parities hd r (by dsimp [r]; positivity)
  have good (j : ℕ) (bj : j=0 ∨ j=1) (i : ℕ) (hi : i<n) : 0≤P.coeff (2*i+j) := by
    rw [←slice_coeff P hi]
    apply coeff_nonneg_of_mask (w:=w) (slice_degree P hn)
    · intro t ht
      rw [slice_coeff P ht]
      exact bound _
    · rw [base]
      rcases bj with rfl|rfl
      · rw [he]; exact tests.1
      · rw [ho]; exact tests.2
  intro i
  by_cases small : i<2*n
  · have eq : 2*(i/2)+i%2=i := by omega
    rw [←eq]
    exact good _ (by omega) _ (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
end
end IntervalSpread.Certificate
end

-- module FarTwoScalar
section
namespace IntervalSpread.Certificate.Expression
open Finset MvPolynomial

def twoScalarMask (e : Expression) (W : Fin 4 → ℕ) (k n : ℕ) : Bool :=
  let r := (2:ℤ)^k
  let g := guardMask (2*k-1) n
  let p := e.value (fun i => r^(W i))
  let m := e.value (fun i => (-r)^(W i))
  decide ((((g:ℤ)+(p+m)/2).toNat &&& g)=g) &&
    decide ((((g:ℤ)+(p-m)/(2*r)).toNat &&& g)=g)

theorem twoScalar_sound {e : Expression} {W : Fin 4 → ℕ} {h k n : ℕ} (sep : Separates W h) (hdeg : e.degree≤h)
    (hk : 0<k) (hsize : e.majorant<2^(2*k-1)) (len : weightedDeg W e<2*n)
    (test : twoScalarMask e W k n=true)
    (v : Fin 4 → ℝ) (hv : ∀ i, 0≤v i) : 0≤e.value v := by
  classical
  let p := e.parts.1
  let q := e.parts.2
  let P := weightPoly W p-weightPoly W q
  have heq : P = e.value (fun i => (Polynomial.X : Polynomial ℤ)^(W i)) := by
    apply Polynomial.funext
    intro t
    simp only [P,p,q,Polynomial.eval_sub,weight_eval,parts_value]
    symm
    simpa using value_map (Polynomial.evalRingHom t)
      (fun i : Fin 4 => (Polynomial.X : Polynomial ℤ)^(W i)) e
  have hd : P.natDegree < 2*n := heq ▸ (weight_degree e W).trans_lt len
  obtain ⟨dp,dq⟩ := e.parts_degree
  have hB := e.parts_majorant
  have bound : max (MvPolynomial.eval (fun _ => 1) p) (MvPolynomial.eval (fun _ => 1) q) < 2^(2*k-1) :=
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans_lt (hB ▸ hsize)
  have coef (i : ℕ) : |P.coeff i| < (2:ℤ)^(2*k-1) := by
    have hp := weight_coeff_bound W p i
    have hq := weight_coeff_bound W q i
    have H := max_lt_iff.mp bound
    have hp' : ((MvPolynomial.eval (fun _ => 1) p : ℕ) : ℤ)<(2:ℤ)^(2*k-1) := by exact_mod_cast H.1
    have hq' : ((MvPolynomial.eval (fun _ => 1) q : ℕ) : ℤ)<(2:ℤ)^(2*k-1) := by exact_mod_cast H.2
    dsimp only [P]
    rw [Polynomial.coeff_sub,abs_lt]
    constructor <;> linarith
  obtain ⟨plus,minus⟩ := Bool.and_eq_true_iff.mp test
  have tests : ∀ i,0≤P.coeff i := by
    apply coeffs_of_evenOdd hk hd coef
    dsimp only
    simp only [P,p,q,Polynomial.eval_sub,weight_eval,parts_value]
    exact ⟨of_decide_eq_true plus,of_decide_eq_true minus⟩
  have ord (a : Fin 4 →₀ ℕ) : q.coeff a ≤ p.coeff a := by
    by_cases ha : a ∈ q.support
    · have digs := (support_sum ha).trans (dq.trans hdeg)
      have H := tests (weightCode W a)
      dsimp only [P] at H
      rw [Polynomial.coeff_sub,weight_coeff sep (dp.trans hdeg) digs,
        weight_coeff sep (dq.trans hdeg) digs] at H
      exact_mod_cast sub_nonneg.mp H
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  rw [←parts_value,sub_nonneg,MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq']
  have inc : e.parts.2.support ⊆ e.parts.1.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    have H : e.parts.2.coeff a ≤ e.parts.1.coeff a := ord a
    omega
  apply le_trans (Finset.sum_le_sum (s:=e.parts.2.support) (fun a _ =>
    mul_le_mul_of_nonneg_right (show (e.parts.2.coeff a:ℝ) ≤ (e.parts.1.coeff a:ℝ) by exact_mod_cast ord a)
      (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i)))))
  exact sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) (a i))))

end IntervalSpread.Certificate.Expression
end

-- module FarFourCode
section
namespace IntervalSpread.Certificate
open Finset

def FourCodeOK (h A B C : ℕ) : Prop := ∀ r s t : Fin (2*h+1),
  let j := (r:ℤ)-h
  let k := (s:ℤ)-h
  let l := (t:ℤ)-h
  let i := -((A:ℤ)*j+B*k+C*l)
  max i 0+max j 0+max k 0+max l 0≤h →
    max (-i) 0+max (-j) 0+max (-k) 0+max (-l) 0≤h → j=0 ∧ k=0 ∧ l=0

theorem fourCode_sound {h A B C : ℕ} (ok : FourCodeOK h A B C) :
    Separates ![1,A,B,C] h := by
  intro a b ha hb eq
  simp only [totalExponents] at ha hb
  simp [weightCode,Fin.sum_univ_four] at eq
  let diff (j : Fin 4) : ℤ := (a j:ℤ)-b j
  have bounds (j : Fin 4) : - (h:ℤ) ≤ diff j ∧ diff j≤h := by
    fin_cases j <;> dsimp [diff] <;> omega
  let lift (j : Fin 4) : Fin (2*h+1) := ⟨(diff j+h).toNat,by have := bounds j; omega⟩
  have sub (j : Fin 4) : ((lift j : Fin (2*h+1)):ℤ)-h=diff j := by
    dsimp [lift]; have := bounds j; omega
  have pass := ok (lift 1) (lift 2) (lift 3)
  dsimp only at pass
  rw [sub 1,sub 2,sub 3] at pass
  have e0 : -((A:ℤ)*diff 1+B*diff 2+C*diff 3)=diff 0 := by
    have zz := congrArg (fun n : ℕ => (n:ℤ)) eq
    push_cast at zz
    dsimp [diff]
    linarith only [zz]
  rw [e0] at pass
  have p (j : Fin 4) : max (diff j) 0≤a j := by dsimp [diff]; omega
  have n (j : Fin 4) : max (-(diff j)) 0≤b j := by dsimp [diff]; omega
  have aa : (a 0:ℤ)+a 1+a 2+a 3≤h := by exact_mod_cast ha
  have bb : (b 0:ℤ)+b 1+b 2+b 3≤h := by exact_mod_cast hb
  obtain ⟨e1,e2,e3⟩ := pass (by linarith only [p 0,p 1,p 2,p 3,aa])
    (by linarith only [n 0,n 1,n 2,n 3,bb])
  have eq0 : diff 0=0 := by rw [←e0,e1,e2,e3]; ring
  have equal (j : Fin 4) (z : diff j=0) : a j=b j := by dsimp [diff] at z; omega
  ext j
  fin_cases j <;> first | exact equal 0 eq0 | exact equal 1 e1 | exact equal 2 e2 | exact equal 3 e3

end IntervalSpread.Certificate
end

-- module FarFastFourCode
section
namespace IntervalSpread.Certificate

def FourPairOK (h A B C : ℕ) : Prop := ∀ s t : Fin (2*h+1),
  let k := (s:ℤ)-h
  let l := (t:ℤ)-h
  let j := ((h:ℤ)-B*k-C*l)/A
  let i := -((A:ℤ)*j+B*k+C*l)
  max i 0+max j 0+max k 0+max l 0≤h →
    max (-i) 0+max (-j) 0+max (-k) 0+max (-l) 0≤h → j=0 ∧ k=0 ∧ l=0

theorem fourPair_sound {h A B C : ℕ} (large : 2*h<A) (ok : FourPairOK h A B C) :
    Separates ![1,A,B,C] h := by
  apply fourCode_sound
  intro r s t
  let j : ℤ := (r:ℤ)-h
  let k : ℤ := (s:ℤ)-h
  let l : ℤ := (t:ℤ)-h
  let i : ℤ := -((A:ℤ)*j+B*k+C*l)
  change max i 0+max j 0+max k 0+max l 0≤h → max (-i) 0+max (-j) 0+max (-k) 0+max (-l) 0≤h → _
  intro hp hm
  have hi : (- (h : ℤ) ≤ i) ∧ (i ≤ (h : ℤ)) := by omega
  have lt : 2*(h:ℤ)<A := by exact_mod_cast large
  have quot : ((h:ℤ)-B*k-C*l)/A=j := by
    apply (Int.ediv_eq_iff_of_pos (by omega : 0<(A:ℤ))).2
    dsimp [i] at hi
    rw [mul_comm j (A:ℤ)]
    omega
  have H := ok s t
  dsimp only at H
  change (let j' := ((h:ℤ)-B*k-C*l)/A; let i' := -((A:ℤ)*j'+B*k+C*l);
    max i' 0+max j' 0+max k 0+max l 0≤h → max (-i') 0+max (-j') 0+max (-k) 0+max (-l) 0≤h →
    j'=0 ∧ k=0 ∧ l=0) at H
  dsimp only at H
  rw [quot] at H
  exact H hp hm

end IntervalSpread.Certificate
end

-- module FarCode9
section
namespace IntervalSpread.Certificate
theorem four_sep_9 : Separates ![1,45,306,323] 9 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
end IntervalSpread.Certificate
end

-- module FarCode11
section
namespace IntervalSpread.Certificate
theorem four_sep_11 : Separates ![1,40,477,532] 11 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
end IntervalSpread.Certificate
end

-- module FarCode13
section
namespace IntervalSpread.Certificate
theorem four_sep_13 : Separates ![1,78,795,840] 13 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
end IntervalSpread.Certificate
end

-- module FarCode15
section
namespace IntervalSpread.Certificate
theorem four_sep_15 : Separates ![1,73,1164,1257] 15 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
end IntervalSpread.Certificate
end

-- module FarCode21
section
namespace IntervalSpread.Certificate
theorem four_sep_21 : Separates ![1,297,3054,3212] 21 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
end IntervalSpread.Certificate
end
