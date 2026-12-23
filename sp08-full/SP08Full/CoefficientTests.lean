import Defs

/-! # Exact coefficient tests by integer substitution -/

/-! ## Packed Signs -/
section
namespace IntervalSpread.Certificate
open Finset Polynomial

/-- A copy of the top digit bit in every radix position. -/
def guardMask (w n : ℕ) : ℕ := 2^w * ((2^((w+1)*n)-1)/(2^(w+1)-1))

theorem guardMask_eq (w n : ℕ) :
    guardMask w n = ∑ i ∈ range n, 2^w*(2^(w+1))^i := by
  have hb : 1<2^(w+1) := Nat.one_lt_two_pow (by omega)
  have hs := geom_sum_mul_of_one_le hb.le n
  simp only [guardMask,pow_mul,←hs,Nat.mul_div_cancel _ (by omega : 0<2^(w+1)-1),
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
      rw [if_neg (by rw [Nat.succ_mul]; omega)]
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

/-! ## Kronecker -/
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

def compressed (d : ℕ) (p : MvPolynomial (Fin 4) ℕ) : Polynomial ℤ :=
  ∑ a ∈ p.support, Polynomial.monomial (exponentCode d a) (p.coeff a : ℤ)

theorem compressed_coeff_bound (d : ℕ) (p : MvPolynomial (Fin 4) ℕ) (i : ℕ) :
    0≤(compressed d p).coeff i ∧
      (compressed d p).coeff i ≤ (MvPolynomial.eval (fun _ => 1) p : ℕ) := by
  classical
  simp only [compressed,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  constructor
  · exact sum_nonneg (fun a _ => by split <;> positivity)
  · rw [MvPolynomial.eval_eq']
    simp only [one_pow,prod_const_one,mul_one,RingHom.id_apply,Nat.cast_sum]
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
  <;> ring

end
end IntervalSpread.Certificate
end

/-! ## Sign Expression -/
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

/-! ## Chart Polynomials -/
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

end IntervalSpread.Certificate
end

/-! ## Sliced Signs -/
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

end IntervalSpread.Certificate.Expression
end

/-! ## Chart Transfer -/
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

end
end IntervalSpread.Certificate
end

/-! ## Mid Low Bands -/
section
namespace IntervalSpread.Certificate.Expression
open MvPolynomial Finset

theorem nonneg_of_parts_order (e : Expression) (ord : ∀ a, e.parts.2.coeff a ≤ e.parts.1.coeff a)
    (v : Fin 4 → ℝ) (hv : ∀ i, 0≤v i) : 0≤e.value v := by
  classical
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

/-! ## Mid Simplex Packing -/
section
namespace IntervalSpread.Certificate.Simplex
open MvPolynomial Finset Polynomial
noncomputable section

def order (a : Fin 4 →₀ ℕ) := a 0+a 1+a 2+a 3
def tag (K : Fin 4 → ℕ) (a : Fin 4 →₀ ℕ) := K 0*a 0+K 1*a 1+K 2*a 2+K 3*a 3

def Separates (D : ℕ) (K : Fin 4 → ℕ) := ∀ (a b : Fin 4 →₀ ℕ),
  order a ≤ D → order b ≤ D → tag K a=tag K b → a=b

theorem order_le {p : MvPolynomial (Fin 4) ℕ} {a} (ha : a∈p.support) : order a ≤ p.totalDegree := by
  have h : a.sum (fun _ n => n) ≤ p.totalDegree := Finset.le_sup (f:=fun (x : Fin 4 →₀ ℕ) => x.sum (fun _ n => n)) ha
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  simpa [order,Fin.sum_univ_four,add_assoc] using h

def packed (K : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) : Polynomial ℤ :=
  ∑ a ∈ p.support, Polynomial.monomial (tag K a) (p.coeff a : ℤ)

theorem packed_coeff {K : Fin 4 → ℕ} {D : ℕ} (unique : Separates D K)
    {p : MvPolynomial (Fin 4) ℕ} (hd : p.totalDegree ≤ D) {a : Fin 4 →₀ ℕ} (ha : order a ≤ D) :
    (packed K p).coeff (tag K a) = (p.coeff a : ℤ) := by
  classical
  unfold packed
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  · simp
  · intro b hb ne
    exact Polynomial.coeff_monomial_of_ne _ (fun h => ne (unique b a ((order_le hb).trans hd) ha h.symm))
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem packed_coeff_bound (K : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) (i : ℕ) :
    0≤(packed K p).coeff i ∧
      (packed K p).coeff i ≤ (MvPolynomial.eval (fun _ => 1) p : ℕ) := by
  classical
  simp only [packed,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  constructor
  · exact sum_nonneg (fun a _ => by split <;> positivity)
  · rw [MvPolynomial.eval_eq']
    simp only [one_pow,prod_const_one,mul_one,RingHom.id_apply,Nat.cast_sum]
    apply sum_le_sum
    intro a _
    split <;> simp

theorem packed_degree {K : Fin 4 → ℕ} {D T : ℕ} (hT : ∀ i, K i ≤ T)
    {p : MvPolynomial (Fin 4) ℕ} (hd : p.totalDegree ≤ D) : (packed K p).natDegree ≤ T*D := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  apply (Polynomial.natDegree_monomial_le _).trans
  have h := (order_le ha).trans hd
  calc
    tag K a ≤ T*a 0+T*a 1+T*a 2+T*a 3 := by
      unfold tag
      gcongr <;> apply hT
    _ = T*order a := by unfold order; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem packed_eval (K : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℕ) (b : ℤ) :
    (packed K p).eval b = p.eval₂ (Nat.castRingHom ℤ) (fun i => b^(K i)) := by
  unfold packed
  rw [Polynomial.eval_finsetSum,MvPolynomial.eval₂_eq']
  apply sum_congr rfl
  intro a _
  rw [Polynomial.eval_monomial]
  simp only [Fin.prod_univ_four,←pow_mul,←pow_add,tag]
  rfl

theorem coefficient_order {K : Fin 4 → ℕ} {D T w : ℕ} {p q : MvPolynomial (Fin 4) ℕ}
    (unique : Separates D K) (hT : ∀ i, K i ≤ T)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (bound : max (MvPolynomial.eval (fun _ => 1) p) (MvPolynomial.eval (fun _ => 1) q)<2^w)
    (check : let v := fun i : Fin 4 => ((2:ℤ)^(w+1))^(K i)
      let g := guardMask w (T*D+1)
      (((g:ℤ)+ (p.eval₂ (Nat.castRingHom ℤ) v - q.eval₂ (Nat.castRingHom ℤ) v)).toNat &&& g)=g)
    (a : Fin 4 →₀ ℕ) : q.coeff a≤p.coeff a := by
  classical
  by_cases ha : a∈q.support
  · have hdeg : (packed K p-packed K q).natDegree<T*D+1 := Nat.lt_succ_of_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (packed_degree hT hp) (packed_degree hT hq)))
    have hcoef (i : ℕ) (_ : i<(T*D+1)) :
        |(packed K p-packed K q).coeff i|<(2:ℤ)^w := by
      rw [Polynomial.coeff_sub,abs_lt]
      obtain ⟨ha1,ha2⟩ := packed_coeff_bound K p i
      obtain ⟨hb1,hb2⟩ := packed_coeff_bound K q i
      have hh1 := (le_max_left _ _).trans_lt bound
      have hh2 := (le_max_right _ _).trans_lt bound
      have hh1' : ((MvPolynomial.eval (fun _ => 1) p : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast hh1
      have hh2' : ((MvPolynomial.eval (fun _ => 1) q : ℕ) : ℤ)<(2:ℤ)^w := by exact_mod_cast hh2
      constructor <;> linarith
    have hcheck : ((((guardMask w ((T*D+1)) : ℕ):ℤ) +
        (packed K p-packed K q).eval ((2:ℤ)^(w+1))).toNat &&& guardMask w ((T*D+1))) =
        guardMask w ((T*D+1)) := by
      rw [Polynomial.eval_sub,packed_eval,packed_eval]
      exact check
    have h := coeff_nonneg_of_mask hdeg hcoef hcheck (tag K a)
    rw [Polynomial.coeff_sub,packed_coeff unique hp ((order_le ha).trans hq),packed_coeff unique hq ((order_le ha).trans hq)] at h
    exact_mod_cast (sub_nonneg.mp h)
  · simp [MvPolynomial.notMem_support_iff.mp ha]

theorem positive {D T w : ℕ} {K : Fin 4 → ℕ} (e : Expression)
    (unique : Separates D K) (hT : ∀ i, K i ≤ T)
    (hd : e.degree ≤ D) (hw : e.majorant < 2^w)
    (check : let g := guardMask w (T*D+1)
      (((g:ℤ)+e.value (fun i => ((2:ℤ)^(w+1))^(K i))).toNat &&& g)=g)
    (v : Fin 4 → ℝ) (hv : ∀ i,0≤v i) : 0≤e.value v := by
  apply Expression.nonneg_of_parts_order e _ v hv
  apply coefficient_order unique hT (e.parts_degree.1.trans hd) (e.parts_degree.2.trans hd)
    ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans_lt (e.parts_majorant ▸ hw))
  dsimp only
  rw [Expression.parts_value]
  exact check
end
end IntervalSpread.Certificate.Simplex
end

/-! ## Mid Axis Packing -/
section
namespace IntervalSpread.Certificate.Expression
open MvPolynomial Finset

def axis (i : Fin 4) : Expression → ℕ
  | .number _ => 0
  | .variableAt j => if i=j then 1 else 0
  | .add a b => max (axis i a) (axis i b)
  | .mul a b => axis i a + axis i b
  | .neg a => axis i a

theorem parts_axis (e : Expression) (i : Fin 4) :
    e.parts.1.degreeOf i ≤ axis i e ∧ e.parts.2.degreeOf i ≤ axis i e := by
  induction e with
  | number n => exact ⟨(degreeOf_C n i).le,by simp [parts,axis]⟩
  | variableAt j => simp [parts,axis,degreeOf_X,eq_comm]
  | neg a ih => exact ⟨ih.2,ih.1⟩
  | add a b ha hb =>
    exact ⟨(degreeOf_add_le i _ _).trans (max_le_max ha.1 hb.1),
      (degreeOf_add_le i _ _).trans (max_le_max ha.2 hb.2)⟩
  | mul a b ha hb =>
    apply And.intro <;> apply (degreeOf_add_le i _ _).trans <;> apply max_le <;>
      apply (degreeOf_mul_le i _ _).trans <;> apply Nat.add_le_add <;>
      first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2

theorem code_inj_axes {d : ℕ} {a b : Fin 4 →₀ ℕ}
    (ha : ∀ i : Fin 4, i≠3 → a i<d) (hb : ∀ i : Fin 4, i≠3 → b i<d)
    (h : exponentCode d a=exponentCode d b) : a=b := by
  obtain ⟨h0,h⟩ := radix_split (ha 0 (by decide)) (hb 0 (by decide)) h
  obtain ⟨h1,h⟩ := radix_split (ha 1 (by decide)) (hb 1 (by decide)) h
  obtain ⟨h2,h3⟩ := radix_split (ha 2 (by decide)) (hb 2 (by decide)) h
  ext i
  fin_cases i <;> assumption

theorem compressed_coeff_axes {d : ℕ} {p : MvPolynomial (Fin 4) ℕ} (hd : ∀ b ∈ p.support, ∀ i : Fin 4, i≠3 → b i<d)
    {a : Fin 4 →₀ ℕ} (ha : ∀ i : Fin 4, i≠3 → a i<d) :
    (compressed d p).coeff (exponentCode d a) = (p.coeff a : ℤ) := by
  classical
  unfold compressed
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hba (code_inj_axes (hd b hb) ha h.symm))
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem packed_order_axes {e : Expression} {d w N : ℕ} (hdeg : ∀ i : Fin 4, i≠3 → e.axis i < d)
    (hsize : e.majorant<2^w) (hn : e.packedDegree d<N)
    (test : let g := guardMask w N
            let v := fun i : Fin 4 => ((2:ℤ)^(w+1))^(d^(i:ℕ))
            (((g:ℤ)+e.value v).toNat &&& g)=g) :
    ∀ a : Fin 4 →₀ ℕ, e.parts.2.coeff a ≤ e.parts.1.coeff a := by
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
  have hd : P.natDegree < N := heq ▸ (packedDegree_bound e d).trans_lt hn
  have dp (b) (hb : b∈p.support) (i : Fin 4) (hi : i≠3) :=
    ((le_degreeOf_of_mem_support i hb).trans (e.parts_axis i).1).trans_lt (hdeg i hi)
  have dq (b) (hb : b∈q.support) (i : Fin 4) (hi : i≠3) :=
    ((le_degreeOf_of_mem_support i hb).trans (e.parts_axis i).2).trans_lt (hdeg i hi)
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
  have mask : (((guardMask w (N) : ℕ) : ℤ) +
      P.eval ((2:ℤ)^(w+1))).toNat &&& guardMask w (N) =
        guardMask w (N) := by
    simpa only [P,p,q,Polynomial.eval_sub,compressed_eval,parts_value] using test
  have ord (a : Fin 4 →₀ ℕ) : q.coeff a ≤ p.coeff a := by
    by_cases ha : a ∈ q.support
    · have digs := dq a ha
      have H := coeff_nonneg_of_mask hd (fun i _ => coef i) mask (exponentCode d a)
      dsimp only [P] at H
      rw [Polynomial.coeff_sub,compressed_coeff_axes dp digs,
        compressed_coeff_axes dq digs] at H
      exact_mod_cast sub_nonneg.mp H
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  exact ord

end IntervalSpread.Certificate.Expression
end

/-! ## Mid Chunk Guard -/
section
namespace IntervalSpread.Certificate

/-- Construct the numerator of the geometric-series formula from sixteen equal-sized blocks. -/
def blockPowTwo (n : ℕ) : ℕ :=
  let b := 2^(n/16)
  let c := b*b
  let d := c*c
  let e := d*d
  (e*e)*2^(n%16)

theorem blockPowTwo_eq (n : ℕ) : blockPowTwo n = 2^n := by
  unfold blockPowTwo
  simp only [←pow_add]
  congr 1
  omega

def blockGuard (w n : ℕ) : ℕ :=
  2^w * ((blockPowTwo ((w+1)*n)-1)/(2^(w+1)-1))

theorem blockGuard_eq (w n : ℕ) : blockGuard w n = guardMask w n := by
  simp [blockGuard,guardMask,blockPowTwo_eq]

end IntervalSpread.Certificate
end

/-! ## Mid Simplex Weights -/
section
namespace IntervalSpread.Certificate.Simplex

def differenceOK (D b c d : ℕ) (y z t : ℤ) : Bool :=
  let x := -((b:ℤ)*y+(c:ℤ)*z+(d:ℤ)*t)
  decide (max x 0+max y 0+max z 0+max t 0 ≤ D →
    max (-x) 0+max (-y) 0+max (-z) 0+max (-t) 0 ≤ D →
    x=0 ∧ y=0 ∧ z=0 ∧ t=0)

def weightsOK (D b c d : ℕ) : Bool :=
  let R := List.range (2*D+1)
  R.all fun i => R.all fun j => R.all fun k =>
    differenceOK D b c d ((i:ℤ)-D) ((j:ℤ)-D) ((k:ℤ)-D)

private theorem index_of_diff {D : ℕ} {z : ℤ} (lo : -(D:ℤ)≤z) (hi : z≤D) :
    ∃ i ∈ List.range (2*D+1), (i:ℤ)-D=z := by
  refine ⟨(z+D).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem separates_of_weights {D b c d : ℕ} (ok : weightsOK D b c d=true) :
    Separates D ![1,b,c,d] := by
  intro α β ha hb eq
  let δ (i : Fin 4) : ℤ := (α i:ℤ)-β i
  have A : (α 0:ℤ)+α 1+α 2+α 3 ≤ D := by exact_mod_cast ha
  have B : (β 0:ℤ)+β 1+β 2+β 3 ≤ D := by exact_mod_cast hb
  have lim (i : Fin 4) : -(D:ℤ) ≤ δ i ∧ δ i ≤ D := by
    dsimp [δ]
    fin_cases i <;> first | change -(D:ℤ) ≤ (α 0:ℤ)-β 0 ∧ (α 0:ℤ)-β 0 ≤ D; omega | change -(D:ℤ) ≤ (α 1:ℤ)-β 1 ∧ (α 1:ℤ)-β 1 ≤ D; omega | change -(D:ℤ) ≤ (α 2:ℤ)-β 2 ∧ (α 2:ℤ)-β 2 ≤ D; omega | change -(D:ℤ) ≤ (α 3:ℤ)-β 3 ∧ (α 3:ℤ)-β 3 ≤ D; omega
  obtain ⟨i,hi,ei⟩ := index_of_diff (lim 1).1 (lim 1).2
  obtain ⟨j,hj,ej⟩ := index_of_diff (lim 2).1 (lim 2).2
  obtain ⟨k,hk,ek⟩ := index_of_diff (lim 3).1 (lim 3).2
  have one := List.all_eq_true.mp ok i hi
  have two := List.all_eq_true.mp one j hj
  have three := List.all_eq_true.mp two k hk
  change differenceOK D b c d _ _ _ = true at three
  change differenceOK D b c d ((i:ℤ)-D) ((j:ℤ)-D) ((k:ℤ)-D) = true at three
  rw [ei,ej,ek] at three
  have tagEq : α 0 + b*α 1 + c*α 2 + d*α 3 = β 0 + b*β 1 + c*β 2 + d*β 3 := by
    simpa [tag] using eq
  have castEq : (α 0:ℤ)+(b:ℤ)*(α 1:ℤ)+(c:ℤ)*(α 2:ℤ)+(d:ℤ)*(α 3:ℤ)=(β 0:ℤ)+(b:ℤ)*(β 1:ℤ)+(c:ℤ)*(β 2:ℤ)+(d:ℤ)*(β 3:ℤ) := by exact_mod_cast tagEq
  have x : -((b:ℤ)*δ 1+c*δ 2+d*δ 3)=δ 0 := by
    dsimp only [δ]
    linarith only [castEq]
  unfold differenceOK at three
  dsimp only at three
  rw [x] at three
  have pos (l : Fin 4) : max (δ l) 0 ≤ (α l:ℤ) := by dsimp [δ]; omega
  have neg (l : Fin 4) : max (-(δ l)) 0 ≤ (β l:ℤ) := by dsimp [δ]; omega
  have h := of_decide_eq_true three
    (by linarith only [A,pos 0,pos 1,pos 2,pos 3])
    (by linarith only [B,neg 0,neg 1,neg 2,neg 3])
  obtain ⟨a,b',c',d'⟩ := h
  dsimp [δ] at a b' c' d'
  ext l
  fin_cases l <;> first | change α 0=β 0; omega | change α 1=β 1; omega | change α 2=β 2; omega | change α 3=β 3; omega
end IntervalSpread.Certificate.Simplex
end

/-! ## Mid Short Bases -/
section
namespace IntervalSpread.Certificate.Simplex

def shortWeightsOK (D b c d : ℕ) : Bool :=
  (List.range (2*D+1)).all fun j => (List.range (2*D+1)).all fun k =>
    let z := (j:ℤ)-D
    let t := (k:ℤ)-D
    let u := ((D:ℤ)-c*z-d*t)/b
    differenceOK D b c d u z t && differenceOK D b c d (u-1) z t

theorem weights_of_short {D b c d : ℕ} (h : D < b) (ok : shortWeightsOK D b c d=true) :
    weightsOK D b c d=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  let y := (i:ℤ)-D
  let z := (j:ℤ)-D
  let t := (k:ℤ)-D
  let u := ((D:ℤ)-c*z-d*t)/b
  have hw := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp ok j hj) k hk)
  change differenceOK D b c d u z t=true ∧ differenceOK D b c d (u-1) z t=true at hw
  change differenceOK D b c d y z t=true
  by_cases a : y=u
  · exact a ▸ hw.1
  by_cases e : y=u-1
  · exact e ▸ hw.2
  apply decide_eq_true
  intro hp hn
  let x := -((b:ℤ)*y+(c:ℤ)*z+(d:ℤ)*t)
  change max x 0+max y 0+max z 0+max t 0 ≤ D at hp
  change max (-x) 0+max (-y) 0+max (-z) 0+max (-t) 0 ≤ D at hn
  have hi : x ≤ D := by omega
  have lo : -(D:ℤ) ≤ x := by omega
  have B : (D:ℤ)<b := by exact_mod_cast h
  have bp : (0:ℤ)<b := by omega
  change -((b:ℤ)*y+(c:ℤ)*z+(d:ℤ)*t) ≤ D at hi
  change -(D:ℤ) ≤ -((b:ℤ)*y+(c:ℤ)*z+(d:ℤ)*t) at lo
  have yu : y ≤ u := (Int.le_ediv_iff_mul_le bp).mpr (by linarith only [lo])
  have uy : u ≤ y+1 := (Int.ediv_le_iff_le_mul bp).mpr (by linarith only [B,hi])
  omega

end IntervalSpread.Certificate.Simplex
end

/-! ## Mid Quick Bases -/
section
namespace IntervalSpread.Certificate.Simplex
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem quick21 : Separates 21 ![1,22,475,4994] :=
  separates_of_weights (weights_of_short (by decide) (by decide +kernel))
end IntervalSpread.Certificate.Simplex
end

/-! ## Mid Simplex Bases -/
section
namespace IntervalSpread.Certificate.Simplex
theorem sep21 : Separates 21 ![1,22,475,4994] := quick21

end IntervalSpread.Certificate.Simplex
end
