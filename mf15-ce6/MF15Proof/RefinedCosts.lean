import MF15Proof.EarlyVisits

/-! Strengthen the short-return cost using the four residual roots. -/

namespace NLA.Statements.MF15
open Finset Matrix
theorem fineLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    89/100 * R ≤ s →
    6*f p ≤ R*(108/100*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(108/100*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(108/100*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(108/100*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (108/100)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 700000 in
theorem fineUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hshift : 89/100 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^2) i i ≤ 76/1000 ∧ (A^3) i i ≤ 22/100 := by
  let f := fun m => lev S l s m i j
  let R := l a+l b+l c+l d
  have hpos (m) (hm : f (m+1) < 0) : 0 < f m := by
    apply pos_of_mul_pos_right _ hs.le
    unfold f at *
    linarith only [hm,powers_nn ha m i j,lev_pair hd hs m i j]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 < f (p+2) := by
    unfold f at *
    linarith only [mul_neg_of_pos_of_neg hs hnp,lev_pair hd hs (p+1) i j,powers_nn ha (p+1) i j]
  have ha' := hl a
  have hb' := hl b
  have hc' := hl c
  have hd' := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨h1,h2,h3,hj0⟩ := fineLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(108/100*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(108/100*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(108/100*f (p-1)) at h3
  have hb0 : 0 < 108/100*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(108/100*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 8*f (p+3) ≤ 108/100*f (p-1) := by
    by_cases he : q=p+2
    · subst q
      change f (p+3) < 0 at hnq
      linarith only [hnq,hb0]
    obtain ⟨hz,hw,hq1,hq2⟩ := recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
    linarith only [hz,hw,hq1,hq2,hb0]
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  rw [show p-1+1=p by omega] at he₂
  have push (n : ℕ) : (A^n) i i * (A^(p-1)) i j ≤ (A^(n+(p-1))) i j := by
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^n) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  have hys : 16*f (p+2) ≤ 108/100*f (p-1) := by linarith only [hj0,hx]
  constructor
  · have hh := push 2
    rw [show 2+(p-1)=p+1 by omega] at hh
    apply le_of_mul_le_mul_right _ (mul_pos hs h0)
    linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha 2 i i),hh,pair (p+1),
      hys,mul_neg_of_pos_of_neg hs (show f (p+1) < 0 from hnp),mul_le_mul_of_nonneg_right hshift h0.le,h0]
  have hh := push 3
  rw [show 3+(p-1)=p+2 by omega] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha 3 i i),hh,pair (p+2),
    hw,mul_le_mul_of_nonneg_left hys hs.le,mul_le_mul_of_nonneg_right hshift h0.le,h0]

theorem fineCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    89/100*(l a+l b+l c+l d) ≤ s →
    let R := l a+l b+l c+l d
    (A^2) i i ≤ 76/1000*R^2 ∧ (A^3) i i ≤ 22/100*R^3 := by
  intro hshift
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let r := R⁻¹
  have hc : 0 < r := inv_pos.mpr hr
  have hd' : IsNonnegDiagonalization (r • A) S (fun k => r*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => r * l k) = r • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (r • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hn (m : ℕ) (hh : lev S l s (m+1) i j < 0) :
      lev S (fun k => r*l k) (r*s) (m+1) i j < 0 := by
    have heq : lev S (fun k => r*l k) (r*s) (m+1) i j = r^m * lev S l s (m+1) i j := by
      rw [lev,lev,spec_apply,spec_apply,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add,mul_pow,pow_succ r, mul_assoc (r^m), mul_div_assoc (r^m), mul_div_mul_left _ _ hc.ne']
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) hh
  have he : r*l a+r*l b+r*l c+r*l d=1 := by
    rw [← mul_add,← mul_add,← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hsh : 89/100 ≤ r*s := by
    change 89/100*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := fineUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^2) i i ≤ 76/1000 ∧ ((r • A)^3) i i ≤ 22/100 at hw
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,r,inv_pow,← div_eq_inv_mul] at hw
  exact ⟨(div_le_iff₀ (pow_pos hr 2)).mp hw.1,(div_le_iff₀ (pow_pos hr 3)).mp hw.2⟩

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset

lemma fineScalar {a b P U V I J M c R ρ : ℝ}
    (hr : 0 < R) (hρ : 0 ≤ ρ) (hsmall : 5*R ≤ 4*(1-ρ))
    (ha : a ≤ ρ) (hb : b ≤ ρ) (ht : 1-(a+b) ≤ 36/100*R)
    (hI : I ≤ 59/100*R^2)
    (hJ : J = a^2+b^2+2*(P+U+V)+I)
    (hm : a^3+b^3+3*(c+a*U) ≤ M)
    (hlo : 5/16*R^2 ≤ J-ρ^2) (hhi : M-ρ^3 ≤ (1-ρ)*(J-ρ^2)) :
    255/1000*a*R^2 ≤ a*(b^2+P+V)-c := by
  let d := a+b-ρ
  have hd : 89/100*R ≤ d := by unfold d; linarith only [ht,hsmall]
  have hd0 : 0 ≤ d := by linarith only [hd,hr]
  have hda : d ≤ a := by unfold d; linarith only [hb]
  have ha0 : 0 ≤ a := hd0.trans hda
  have hj : d^2 ≥ (89/100*R)^2 := pow_le_pow_left₀ (by positivity) hd _
  have hcoef : 0 ≤ a/2-(1-ρ)/3 := by
    unfold d at hd
    linarith only [ht,hd,hb,hr]
  have hu : 0 ≤ d^3-(1-ρ)*(5/16*R^2) := by
    have hu' : 1-ρ ≤ d+36/100*R := by unfold d; linarith only [ht]
    linarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg R),
      mul_le_mul_of_nonneg_right hd (sq_nonneg R),
      mul_le_mul_of_nonneg_left hj hd0,pow_pos hr 3]
  have hl : 0 ≤ (ρ-a)*d*(ρ+d) := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) hd0) (add_nonneg hρ hd0)
  have h1 : 255/1000*a*R^2 ≤ a*(d^2-I)/2+(a/2)*(5/16*R^2) := by
    linarith only [mul_le_mul_of_nonneg_left hI ha0,mul_le_mul_of_nonneg_left hj ha0,
      mul_nonneg ha0 (sq_nonneg R)]
  have h2 : a*(d^2-I)/2+d^3/3+(ρ-a)*d*(ρ+d)+a/2*(J-ρ^2)-(M-ρ^3)/3 ≤
      a*(b^2+P+V)-c := by
    unfold d
    linarith only [hm,congrArg (fun z => a*z) hJ]
  linarith only [h1,h2,hu,hl,mul_le_mul_of_nonneg_left hlo hcoef,hhi]

namespace Eight
variable (W : Eight)

lemma fineTrace {R ρ : ℝ} (h : W.Spectral R ρ) :
    5/16*R^2 ≤ (W.A^2).trace-ρ^2 ∧
    (W.A^3).trace-ρ^3 ≤ (1-ρ)*((W.A^2).trace-ρ^2) := by
  have ht (n : ℕ) : (W.A^n).trace = ∑ i, W.l i^n := by
    have hinv := nonsing_inv_mul W.S ((isUnit_iff_isUnit_det W.S).mp W.hd.1)
    rw [W.hd.2.2, conj_pow_aux W.S _ W.hd.1, diagonal_pow, trace_mul_comm, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul, trace_diagonal]
    rfl
  obtain ⟨z,hz,_⟩ := h.top
  let B := univ.erase z
  have hs : ∑ i ∈ B, W.l i = 1-ρ := by
    unfold B
    linarith only [add_sum_erase univ W.l (mem_univ z),W.norm,hz]
  have he (n : ℕ) : (W.A^n).trace-ρ^n = ∑ i ∈ B, W.l i^n := by
    rw [ht,← add_sum_erase _ _ (mem_univ z),hz,add_sub_cancel_left]
  rw [he,he]
  constructor
  · have hh := sum_nonneg (s:=B) (fun i _ => sq_nonneg (W.l i-R/4))
    simp only [sub_sq,mul_assoc, sum_add_distrib,sum_sub_distrib,← sum_mul,
      ← mul_sum,sum_const,hs,nsmul_eq_mul,show B.card = 5 by simp [B]] at hh
    norm_num at hh
    linarith only [hh,mul_le_mul_of_nonneg_right h.small h.pos.le]
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right ((single_le_sum (f:=W.l)
    (fun k _ => (W.hl k).le) hi).trans_eq hs) (sq_nonneg _)

lemma fineCompare {R ρ : ℝ} (h : W.Spectral R ρ)
    {x v : Fin 6} (hne : v ≠ x) {B : Finset (Fin 6)} (hB : B = (univ.erase x).erase v)
    (ht : 1-(W.A x x+W.A v v) ≤ 36/100*R) (hI : inside9 W.A B ≤ 59/100*R^2) :
    255/1000*W.A x x*R^2 ≤ W.A x x*(W.A^2) v v-W.A x v*(W.A^2) v x := by
  obtain ⟨h1,h2,h3,h4⟩ := pairtrace9 W.ha v x hne hB
  obtain ⟨hl,hu⟩ := W.fineTrace h
  rw [h1]
  exact fineScalar (P:=W.A v x*W.A x v) (U:=side9 W.A B x) (V:=side9 W.A B v)
    h.pos (by linarith only [h.rho]) h.small (h.diag x) (h.diag v) ht hI
    (by linarith only [h3]) (by linarith only [h4]) hl hu

end Eight
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def FineCost (R : ℝ) : Prop :=
  89/100*R ≤ W.s → ∀ i p q, 2 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
    (W.A^2) i i ≤ 76/1000*R^2 ∧ (W.A^3) i i ≤ 22/100*R^3

lemma fineInside {A : Matrix (Fin 6) (Fin 6) ℝ} (ha : ∀ i j, 0 ≤ A i j) {R : ℝ} (_hr : 0 < R)
    {B : Finset (Fin 6)} (hc : B.card = 4) {w : Fin 6} (hw : w ∈ B)
    (ht : ∑ i ∈ B, A i i ≤ 36/100*R)
    (hs : ∀ i ∈ B.erase w, (A^2) i i ≤ 76/1000*R^2) : inside9 A B ≤ 59/100*R^2 := by
  have hh : A w w ≤ 36/100*R :=
    (single_le_sum (f:=fun i => A i i) (fun i _ => ha _ _) hw).trans ht
  have he : side9 A B w = A w w*A w w + ∑ i ∈ B.erase w, A i w*A w i := by
    unfold side9
    rw [← add_sum_erase _ _ hw]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  have hu : (∑ i ∈ B.erase w, (side9 A B i + A i w*A w i)) ≤ ∑ _i ∈ B.erase w, 152/1000*R^2 := by
    refine sum_le_sum (fun i hi => ?_)
    have h : side9 A B i ≤ (A^2) i i := by
      rw [sq,Matrix.mul_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (ha _ _) (ha _ _))
    linarith only [h,square_edge ha i w i,hs i hi]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hw,hc] at hu
  norm_num at hu
  unfold inside9
  rw [← add_sum_erase _ _ hw,he]
  linarith only [hu,pow_le_pow_left₀ (ha w w) hh 2,sq_nonneg R]

lemma fineFour {R ρ : ℝ} (h : W.Spectral R ρ)
    (hs : 89/100*R ≤ W.s) {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2)
    (hb : 89/100*R ≤ W.D 1) (h1 : (W.N 1).card ≤ 1) (h2 : W.N 2 ⊆ {x,W.v 2})
    (ht : 255/1000*W.A x x*R^2 ≤ W.A x x*(W.A^2) (W.v 1) (W.v 1)-W.A x (W.v 1)*(W.A^2) (W.v 1) x)
    (hc : (W.A^3) (W.v 2) (W.v 2) ≤ 22/100*R^3) :
    0 ≤ W.col8 4 (W.v 1) := by
  let v := W.v 1
  let i := W.v 2
  let a := W.A x x
  let B := W.A^2
  have hr := h.pos
  have ha : 0 ≤ a := W.ha x x
  have hp := W.hs
  have hy := W.xp 1 (by decide)
  have low : -W.A x v*W.s*W.X 1 ≤ (a+W.s)*W.col8 2 x := by
    have hh := W.only_lower (W.v_in 1 (by decide)) h1 hx
    have hpair := lev_pair W.hd hp 2 x W.j
    change a*W.col8 1 x + W.A x v*W.col8 1 v ≤ W.col8 2 x at hh
    change W.col8 2 x + W.s*W.col8 1 x = _ at hpair
    change -W.A x v*W.s*(-W.col8 1 v) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,congrArg (fun z => a*z) hpair,
      mul_nonneg ha (powers_nn W.ha 2 x W.j)]
  have hBn (r) : 0 ≤ B v r := powers_nn W.ha _ _ _
  have hbb : 255/1000*R^2 ≤ B v v := by
    have ht := square_edge W.ha v v v
    change 89/100*R ≤ W.A v v at hb
    unfold B
    linarith only [ht,pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) hb 2,sq_nonneg R]
  have gain : 22/100*R^3*W.X 1 ≤ B v v*W.col8 2 v + B v x*W.col8 2 x := by
    have hv : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
    change 255/1000*a*R^2 ≤ a*B v v-W.A x v*B v x at ht
    have hh : 255/1000*(a+W.s)*R^2 ≤ (a+W.s)*B v v-W.A x v*B v x := by
      linarith only [ht,mul_le_mul_of_nonneg_left hbb hp.le]
    have ha' := add_pos_of_nonneg_of_pos ha hp
    have hm : 22/100*R^3 ≤ 255/1000*W.s*R^2 := by
      linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
    apply le_of_mul_le_mul_left _ ha'
    linarith only [mul_le_mul_of_nonneg_left low (hBn x),
      mul_le_mul_of_nonneg_right hh (mul_pos hp hy).le,
      mul_le_mul_of_nonneg_right hm (mul_pos ha' hy).le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg ha'.le (hBn v))]
  have loss : -(22/100*R^3*W.X 1) ≤ B v i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i v*W.X 1 ≤ W.col8 2 i at hh
    have hu : W.A i v*B v i ≤ 22/100*R^3 := by
      refine le_trans ?_ hc
      rw [show 3=2+1 by decide,pow_succ',Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A i r*B r i)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
    linarith only [mul_le_mul_of_nonneg_left hh (hBn i),mul_le_mul_of_nonneg_right hu hy.le]
  have keep : B v v*W.col8 2 v + B v x*W.col8 2 x + B v i*W.col8 2 i ≤ W.col8 4 v := by
    let T : Finset (Fin 6) := {v,x,i}
    have hh : (∑ r ∈ T, B v r*W.col8 2 r) ≤ ∑ r, B v r*W.col8 2 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (hBn _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (h2 (W.inN.mpr h')))
    have hv : v ≠ i := (W.different 1 (by decide)).symm
    have hvx : v ≠ x := hx.symm
    have hxi : x ≠ i := hi
    simp only [T,sum_insert,mem_insert,mem_singleton,hv,hvx,hxi,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold B col8 at hh ⊢
    rw [← Matrix.mul_apply,← W.lev_long] at hh
    rw [add_assoc]
    exact hh
  change 0 ≤ W.col8 4 v
  linarith only [gain,loss,keep]

lemma fineMass {R ρ : ℝ} (h : W.Spectral R ρ) (hf : W.FineCost R)
    (hs : 89/100*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8)
    (he : W.v q = W.v 2) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2) (hx2 : x ∈ W.N 2) :
    255/1000*W.A x x*R^2 ≤ W.A x x*(W.A^2) (W.v 1) (W.v 1)-W.A x (W.v 1)*(W.A^2) (W.v 1) x := by
  obtain ⟨hb,t,ht,hu⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨e,he0,heB⟩ := W.earlyMeet hq hm he hd
  have ho : x ∉ W.suffix 2 := by
    intro hn
    rcases (W.earlyFill hb heB he0 x hn).1 2 hx2 with ⟨_,_,e⟩|⟨e,_⟩
    · exact hi e.symm
    omega
  have hv := hd _ (W.v_in 1 (by decide))
  have hout : (W.suffix 2)ᶜ = {x,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr ho)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hx]; decide
  have hB : W.suffix 2 = (univ.erase x).erase (W.v 1) := by
    rw [← compl_compl (W.suffix 2),hout]
    ext i
    simp [and_comm]
  have hv' := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
  rw [hout,sum_pair hx,W.tr] at hv'
  have hr := h.pos
  have hl : (∑ m ∈ Icc 2 8, W.D m) ≤ 36/100*R := by
    by_contra! hn
    linarith only [h.thin 2 q le_rfl hq hm he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hn.le 2]
  have ht' := (W.suffix_cost 2).trans hl
  apply W.fineCompare h hx.symm hB (by linarith only [hv',ht'])
  refine fineInside W.ha hr hb ht ht' ?_
  intro y hy
  obtain ⟨p,r,hp,hpr,hr',ep,er⟩ := W.hitPair (hu y hy)
  exact (hf hs y p r hp hpr hr' (ep ▸ W.v_in p (by omega)) (er ▸ W.v_in r hr')).1

lemma boostThird {R ρ : ℝ} (h : W.Spectral R ρ)
    (hs : 89/100*R ≤ W.s) {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2)
    (ht : 1-36/100*R ≤ W.A x x + W.D 1)
    (h1 : (W.N 1).card ≤ 1) (h2 : W.N 2 ⊆ {x,W.v 2})
    {e : Fin 6} (he : e ≠ W.v 1) (hex : e ≠ x) (hei : e ≠ W.v 2)
    (hc : (W.A^2) (W.v 2) (W.v 2) ≤ 76/1000*R^2) :
    71/100*R^2*W.X 1 + W.A (W.v 1) e*W.col8 2 e ≤ W.col8 3 (W.v 1) := by
  let v := W.v 1
  let i := W.v 2
  let a := W.A x x
  let b := W.A v v
  let d := 89/100*R
  have hr := h.pos
  have ha : 0 ≤ a := W.ha x x
  have hb : d ≤ b := by
    change 1-36/100*R ≤ a+b at ht
    unfold d
    linarith only [ht,h.small,show a ≤ ρ from h.diag x]
  have hd : d ≤ a+b-ρ := by
    change 1-36/100*R ≤ a+b at ht
    unfold d; linarith only [ht,h.small]
  have det : a*d ≤ a*b-W.A x v*W.A v x := by
    have hd0 : 0 ≤ d := by unfold d; positivity
    exact (mul_le_mul (h.diag x) hd hd0 (by linarith only [h.rho])).trans (W.two_sum h hx)
  have hp := W.hs
  have hy := W.xp 1 (by decide)
  have low : -W.A x v*W.s*W.X 1 ≤ (a+W.s)*W.col8 2 x := by
    have hh := W.only_lower (W.v_in 1 (by decide)) h1 hx
    have hpair := lev_pair W.hd hp 2 x W.j
    change a*W.col8 1 x + W.A x v*W.col8 1 v ≤ W.col8 2 x at hh
    change W.col8 2 x + W.s*W.col8 1 x = _ at hpair
    change -W.A x v*W.s*(-W.col8 1 v) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,congrArg (fun z => a*z) hpair,
      mul_nonneg ha (powers_nn W.ha 2 x W.j)]
  have gain : d*W.s*W.X 1 ≤ b*W.col8 2 v + W.A v x*W.col8 2 x := by
    have hv : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hp)
    linarith only [mul_le_mul_of_nonneg_left low (W.ha v x),
      mul_le_mul_of_nonneg_right det (mul_pos hp hy).le,
      mul_le_mul_of_nonneg_right hb (mul_pos (pow_pos hp 2) hy).le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg (add_nonneg ha hp.le) (W.ha v v))]
  have loss : -(76/1000*R^2*W.X 1) ≤ W.A v i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i v*W.X 1 ≤ W.col8 2 i at hh
    change (W.A^2) i i ≤ 76/1000*R^2 at hc
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha v i),
      mul_le_mul_of_nonneg_right (square_edge W.ha i v i) hy.le,
      mul_le_mul_of_nonneg_right hc hy.le]
  have keep : b*W.col8 2 v + W.A v x*W.col8 2 x + W.A v i*W.col8 2 i + W.A v e*W.col8 2 e ≤ W.col8 3 v := by
    let B : Finset (Fin 6) := {v,x,i,e}
    have hh : (∑ r ∈ B, W.A v r*W.col8 2 r) ≤ ∑ r, W.A v r*W.col8 2 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (by
        have hh := h2 (W.inN.mpr h')
        simp only [mem_insert,mem_singleton] at hh ⊢
        exact hh.imp_right Or.inl))
    have hv : v ≠ i := (W.different 1 (by decide)).symm
    have hvx : v ≠ x := hx.symm
    have hxi : x ≠ i := hi
    have hve : v ≠ e := he.symm
    have hie : i ≠ e := hei.symm
    have hxe := hex.symm
    simp only [hve,hie,hxe,B,sum_insert,mem_insert,mem_singleton,hv,hvx,hxi,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    simp only [add_assoc]
    exact hh
  unfold d at gain
  linarith only [gain,loss,keep,mul_le_mul_of_nonneg_right hs (mul_pos hr hy).le,
    mul_pos (pow_pos hr 2) hy]

lemma boostReturn {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (h4 : (W.N 4).card ≤ 1) {m d L : ℕ} (he : m+d=4) (_hl : d ≤ L)
    (hm : 4+L ≤ 8) (hp : 0 < L)
    (hb : L=d ∨ L=d+1 ∧ 89/100*R ≤ W.D m)
    (hu : (W.N m).card ≤ 1) (hg : 29/100*R^d*W.X m ≤ W.col8 4 (W.v m))
    (hn : W.v 4 ∈ W.N (4+L)) : False := by
  let w := W.v 4
  let v := W.v m
  have hr := h.pos
  have hx := W.xp m (by omega)
  have hw := W.xp 4 (by decide)
  have hv : 0 < W.col8 4 v := (by positivity : 0 < 29/100*R^d*W.X m).trans_le hg
  have hne : w ≠ v := by
    intro e
    have hh : W.col8 4 w < 0 := W.neg 4 (by decide)
    rw [e] at hh
    exact hh.not_ge hv.le
  have hbad : (W.A^L) w v*W.col8 4 v + (W.A^L) w w * (-W.X 4) < 0 := by
    rw [show -W.X 4 = W.col8 4 w from neg_neg _]
    have hh := pair_lower (fun r => (W.A^L) w r * W.col8 4 r) v w hne.symm (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hh => hr
        (card_le_one.mp h4 r (W.inN.mpr hh) w (W.v_in 4 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 4+1+L=4+L+1 by omega]
    exact W.inN.mp hn
  have ha : W.X 4 ≤ (W.A^d) w v*W.X m := by
    have hh := W.simpleSum (by omega) hu d w
    rw [he,neg_mul] at hh
    change -W.col8 4 w ≤ _
    exact neg_le.mp hh
  have hcost := hc w 4 (4+L) (by decide) (by omega) hm (W.v_in 4 (by decide)) hn
  rw [show 4+L-4=L by omega] at hcost
  have hpay : R^L * W.X 4 ≤ 4*((W.A^L) w v*W.col8 4 v) := by
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hr.le _)).trans ?_
    rcases hb with e|⟨e,hb⟩
    · rw [e]
      linarith only [mul_le_mul_of_nonneg_left hg (powers_nn W.ha d w v),
        mul_nonneg (powers_nn W.ha d w v) hv.le]
    have hk : (W.A^d) w v*(89/100*R) ≤ (W.A^L) w v := by
      rw [e,pow_succ,Matrix.mul_apply]
      exact (mul_le_mul_of_nonneg_left hb (powers_nn W.ha d w v)).trans
        (single_le_sum (f:=fun r => (W.A^d) w r * W.A r v)
          (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ v))
    rw [show R^L=R^d*R by rw [e,pow_succ]]
    linarith only [mul_le_mul hk hg (by positivity) (powers_nn W.ha L w v),mul_nonneg (powers_nn W.ha L w v) hv.le]
  linarith only [hpay,hbad,mul_le_mul_of_nonneg_right hcost hw.le]

lemma boostX {R : ℝ} (hr : 0 < R) (hs : 89/100*R ≤ W.s)
    {x : Fin 6} (ha : 89/100*R ≤ W.A x x) (hx : x ≠ W.v 1)
    (he : W.v 3 ≠ W.v 1) (hx2 : x ∈ W.N 2) (h1 : (W.N 1).card ≤ 1)
    (h3 : (W.N 3).card ≤ 1)
    (hp : W.s*W.A x (W.v 3) ≤ W.A x (W.v 1)*W.A (W.v 1) (W.v 3))
    (hg : 71/100*R^2*W.X 1 + W.A (W.v 1) (W.v 3)*W.col8 2 (W.v 3) ≤ W.col8 3 (W.v 1)) :
    4/3*R^2*(-W.col8 2 x) ≤ W.col8 4 x := by
  let v := W.v 1
  let e := W.v 3
  have hpos : 0 ≤ W.col8 2 e :=
    le_of_not_gt fun hh => W.near (W.inN.mpr hh) (W.v_in 3 (by decide))
  have hpair (u) : 0 ≤ W.col8 3 u + W.s*W.col8 2 u := by
    unfold col8
    rw [lev_pair W.hd W.hs]
    exact powers_nn W.ha _ _ _
  have keep : W.A x v*W.col8 3 v + W.A x e*W.col8 3 e +
      W.A x x*W.col8 3 x ≤ W.col8 4 x := by
    let T : Finset (Fin 6) := {v,e,x}
    have hh : (∑ r ∈ T, W.A x r*W.col8 3 r) ≤ ∑ r, W.A x r*W.col8 3 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inl
        (card_le_one.mp h3 r (W.inN.mpr h') e (W.v_in 3 (by decide))))))
    have hv : v ≠ e := he.symm
    have hvx : v ≠ x := hx.symm
    have hex : e ≠ x := fun h => W.near hx2 (h ▸ W.v_in 3 (by decide))
    simp only [T,sum_insert,mem_insert,mem_singleton,hv,hvx,hex,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    rw [add_assoc]
    exact hh
  change W.s*W.A x e ≤ W.A x v*W.A v e at hp
  change 71/100*R^2*W.X 1 + W.A v e*W.col8 2 e ≤ W.col8 3 v at hg
  have hn : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hx2)
  have hl := W.simpleSum (by decide) h1 1 x
  rw [pow_one] at hl
  change -W.A x v*W.X 1 ≤ W.col8 2 x at hl
  have hh := mul_le_mul ha hs (by positivity) (W.ha x x)
  linarith only [keep,mul_le_mul_of_nonneg_left hg (W.ha x v),
    mul_le_mul_of_nonneg_right hp hpos,mul_nonneg (W.ha x e) (hpair e),
    mul_nonneg (W.ha x x) (hpair x),mul_le_mul_of_nonneg_right hh hn.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg R),mul_pos (pow_pos hr 2) hn]

lemma boostShare {R : ℝ} (hr : 0 < R)
    {x : Fin 6} (hi : x ≠ W.v 2)
    (he : W.v 3 ≠ W.v 1) (hx2 : x ∈ W.N 2)
    (hb : 89/100*R ≤ W.D 1)
    (h1 : (W.N 1).card ≤ 1) (h2 : W.N 2 ⊆ {x,W.v 2})
    (h3 : (W.N 3).card ≤ 1)
    (hc : (W.A^3) (W.v 2) (W.v 2) ≤ 22/100*R^3)
    (hg : 71/100*R^2*W.X 1 + W.A (W.v 1) (W.v 3)*W.col8 2 (W.v 3) ≤ W.col8 3 (W.v 1))
    (hbad : W.col8 4 (W.v 1) < 29/100*R^3*W.X 1) :
    W.X 4 ≤ 3*(W.A^2) (W.v 4) x*(-W.col8 2 x) := by
  let v := W.v 1
  let e := W.v 3
  let i := W.v 2
  let w := W.v 4
  have hp := W.xp 1 (by decide)
  have hx : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hx2)
  have hpos : 0 ≤ W.col8 2 e :=
    le_of_not_gt fun hh => W.near (W.inN.mpr hh) (W.v_in 3 (by decide))
  have hh : 71/100*R^2*W.X 1 ≤ W.col8 3 v :=
    (le_add_of_nonneg_right (mul_nonneg (W.ha v e) hpos)).trans hg
  have hv : 33/100*R^3*W.X 1 < W.A v e*W.X 3 := by
    have hu := W.only_lower (W.v_in 3 (by decide)) h3 he.symm
    change W.A v v*W.col8 3 v + W.A v e*W.col8 3 e ≤ W.col8 4 v at hu
    change 89/100*R ≤ W.A v v at hb
    change W.col8 4 v < _ at hbad
    change _ < W.A v e*(-W.col8 3 e)
    linarith only [hu,hbad,mul_le_mul hb hh (by positivity) (W.ha v v),mul_pos (pow_pos hr 3) hp]
  have hve := pos_of_mul_pos_left ((by positivity : 0 < 33/100*R^3*W.X 1).trans hv) (W.xp 3 (by decide)).le
  have hcost : W.A v e*W.A e i*W.A i v ≤ 22/100*R^3 := by
    have hle : W.A i v*(W.A^2) v i ≤ (W.A^3) i i := by
      rw [show 3=2+1 by decide,pow_succ' W.A 2,Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A i r*(W.A^2) r i)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (square_edge W.ha v e i) (W.ha i v)).trans (hle.trans hc)
  have hz : W.X 3 ≤ 3*W.A e x*(-W.col8 2 x) := by
    have hu := pair_lower (fun r => W.A e r*W.col8 2 r) x i hi (by
      intro r hrx hri
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => ?_)
      have ht := h2 (W.inN.mpr hn)
      rw [mem_insert,mem_singleton] at ht
      exact ht.elim hrx hri)
    unfold col8 at hu
    rw [← Matrix.mul_apply,← lev_next W.hd] at hu
    change W.A e x*W.col8 2 x + W.A e i*W.col8 2 i ≤ W.col8 3 e at hu
    have hl := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hl
    change -W.A i v*W.X 1 ≤ W.col8 2 i at hl
    apply le_of_mul_le_mul_left _ hve
    change W.A v e*(-W.col8 3 e) ≤ _
    change _ < W.A v e*(-W.col8 3 e) at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hcost hp.le,
      mul_le_mul_of_nonneg_left hu hve.le,
      mul_le_mul_of_nonneg_left hl (mul_nonneg hve.le (W.ha e i))]
  have hl : W.X 4 ≤ W.A w e*W.X 3 := W.simple_drop (by decide : 3 < 8) h3
  change W.X 4 ≤ 3*(W.A^2) w x*(-W.col8 2 x)
  linarith only [hl,mul_le_mul_of_nonneg_left hz (W.ha w e),
    mul_le_mul_of_nonneg_right (square_edge W.ha w e x) hx.le]

lemma payX {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    {x : Fin 6} (hx : x ∈ W.N 2) (ha : 89/100*R ≤ W.A x x)
    (h4 : (W.N 4).card ≤ 1)
    (hg : 4/3*R^2*(-W.col8 2 x) ≤ W.col8 4 x)
    (hd : W.X 4 ≤ 3*(W.A^2) (W.v 4) x*(-W.col8 2 x))
    {q : ℕ} (hq : 6 ≤ q) (hm : q ≤ 8) (hn : W.v 4 ∈ W.N q) : False := by
  let w := W.v 4
  let L := q-4
  let d := 89/100*R
  have hr := h.pos
  have hx' : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hx)
  have hg' := (by positivity : 0 < 4/3*R^2*(-W.col8 2 x)).trans_le hg
  have hw := W.xp 4 (by decide)
  have hne : x ≠ w := fun e => hg'.not_ge (e.symm ▸ (show W.col8 4 w ≤ 0 from (W.neg 4 (by decide)).le))
  have hbad : (W.A^L) w x*W.col8 4 x + (W.A^L) w w * (-W.X 4) < 0 := by
    rw [show -W.X 4 = W.col8 4 w from neg_neg _]
    have hh := pair_lower (fun r => (W.A^L) w r * W.col8 4 r) x w hne (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hh => hr
        (card_le_one.mp h4 r (W.inN.mpr hh) w (W.v_in 4 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 4+1+L=q+1 by unfold L; omega]
    exact W.inN.mp hn
  have hc' : 4*(W.A^L) w w ≤ R^L :=
    hc w 4 q (by decide) (by omega) hm (W.v_in 4 (by decide)) hn
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hpush (k : ℕ) : d^k*(W.A^2) w x ≤ (W.A^(2+k)) w x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (2+k),Matrix.mul_apply]
      refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(2+k)) w r*W.A r x)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
      rw [mul_comm _ (W.A x x)]
      exact mul_le_mul ha ih (mul_nonneg (pow_nonneg hd0 _) (powers_nn W.ha _ _ _)) (W.ha x x)
  have hl : 2 ≤ L := by unfold L; omega
  have he := hpush (L-2)
  rw [Nat.add_sub_of_le hl] at he
  have hf := mul_le_mul he hg (by positivity) (powers_nn W.ha L w x)
  have hcoef : 3*R^L ≤ 4*(d^(L-2)*(4/3*R^2)) := by
    rw [show R^L=R^(L-2)*R^2 by rw [← pow_add,Nat.sub_add_cancel hl]]
    have hm' : L-2 ≤ 2 := by unfold L; omega
    have hh : (3:ℝ) ≤ 4*((89/100)^(L-2)*(4/3)) := by
      have hu : L-2=0 ∨ L-2=1 ∨ L-2=2 := by omega
      rcases hu with hh|hh|hh <;> rw [hh] <;> norm_num
    unfold d
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R^(L-2)*R^2)]
  change W.X 4 ≤ 3*(W.A^2) w x*(-W.col8 2 x) at hd
  linarith only [hf,hbad,mul_le_mul_of_nonneg_right hc' hw.le,
    mul_le_mul_of_nonneg_left hd (pow_nonneg hr.le L),
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg (powers_nn W.ha 2 w x) hx'.le)]

lemma noHighStart {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hw : W.AllShiftCost R) (hf : W.FineCost R) (hs : 4/5*R ≤ W.s)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    ∃ y ∈ W.N 1, y ∈ W.suffix 2 := by
  by_contra! hd
  obtain ⟨x,hx,hi,he',ht,h0,h1,h2,hx2,h3,hc',h4',hb,hl⟩ := W.highFrame h hc hw hs hq hm he hd
  have hr := h.pos
  have hp := W.xp 1 (by decide)
  have hs' := hb.trans (W.highShiftLimit h hc hw hs hq hm he hd).le
  have hxe : x ≠ W.v 3 := fun e => W.near hx2 (e.symm ▸ W.v_in 3 (by decide))
  have ha : 89/100*R ≤ W.A x x := by
    linarith only [ht,h.small,show W.D 1 ≤ ρ from h.diag _]
  obtain ⟨hsi,hci⟩ := hf hs' (W.v 2) 2 q le_rfl hq hm (W.v_in 2 (by decide)) (he ▸ W.v_in q hm)
  have hv := W.fineFour h hs' hx hi hb h1 h2 (W.fineMass h hf hs' hq hm he hd hx hi hx2) hci
  have hg := W.boostThird h hs' hx hi ht h1 h2 he' hxe.symm (W.different 2 (by decide)) hsi
  have gain (i) (hn : i ∈ W.N 2) : R^2/2*(-W.col8 2 i) ≤ W.col8 4 i := by
    have hh := W.protectedFour h hs hx hi he' ht h0 h1 h2 hx2 h3 hc' i hn
    have hu := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hu
    change -W.A i (W.v 1)*W.X 1 ≤ W.col8 2 i at hu
    linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg R),
      mul_nonneg (sq_nonneg R) (mul_nonneg (W.ha i (W.v 1)) hp.le)]
  have dis (i) (hn : i ∈ W.N 2) : i ∉ W.N 4 := by
    have hn' : 0 < -W.col8 2 i := neg_pos.mpr (W.inN.mp hn)
    exact fun h' => (W.inN.mp h').not_ge ((by positivity : 0 ≤ R^2/2*(-W.col8 2 i)).trans (gain i hn))
  have h4 : (W.N 4).card ≤ 1 := by
    have uniq (i) (hn : i ∈ W.N 4) : i = W.v 4 := by
      have hh := h4' hn
      rw [mem_insert,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|e
      · exact False.elim (dis _ hx2 hn)
      · exact False.elim ((W.inN.mp hn).not_ge hv)
      exact e
    exact card_le_one.mpr fun i hi j hj => (uniq i hi).trans (uniq j hj).symm
  have hn4 : W.v 4 ∉ W.N 2 := fun hh => dis _ hh (W.v_in 4 (by decide))
  obtain ⟨r,hr4,hr8,hr'⟩ := hl (W.noHighFour h hc hw hs hq hm he hd)
  have h5 : r ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) hr'
  rcases lt_or_ge (W.col8 4 (W.v 1)) (29/100*R^3*W.X 1) with hu|hu
  · have hpx := W.protectEntry h hx he' hxe ht h0 h1 hx2 _ hx2
    have hxg := W.boostX hr hs' ha hx he' hx2 h1 h3 hpx hg
    have hxc := W.boostShare hr hi he' hx2 hb h1 h2 h3 hci hg hu
    exact W.payX h hc hx2 ha h4 hxg hxc (q:=r) (by omega) hr8 hr'
  rcases (show r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl
  · exact W.jointFour h hc h4 hn4 gain hr'
  · exact W.boostReturn h hc h4 (m:=1) (d:=3) (L:=3) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h1 hu hr'
  exact W.boostReturn h hc h4 (m:=1) (d:=3) (L:=4) rfl (by decide) (by decide)
    (by decide) (.inr ⟨rfl,hb⟩) h1 hu hr'

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem midLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    4/5 * R ≤ s →
    6*f p ≤ R*(108/100*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(108/100*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(108/100*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(108/100*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (108/100)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 700000 in
theorem midUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hshift : 4/5 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^2) i i ≤ 85/1000 ∧ (A^3) i i ≤ 24/100 := by
  let f := fun m => lev S l s m i j
  let R := l a+l b+l c+l d
  have hpos (m) (hm : f (m+1) < 0) : 0 < f m := by
    apply pos_of_mul_pos_right _ hs.le
    unfold f at *
    linarith only [hm,powers_nn ha m i j,lev_pair hd hs m i j]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 < f (p+2) := by
    unfold f at *
    linarith only [mul_neg_of_pos_of_neg hs hnp,lev_pair hd hs (p+1) i j,powers_nn ha (p+1) i j]
  have ha' := hl a
  have hb' := hl b
  have hc' := hl c
  have hd' := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨h1,h2,h3,hj0⟩ := midLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(108/100*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(108/100*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(108/100*f (p-1)) at h3
  have hb0 : 0 < 108/100*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(108/100*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 8*f (p+3) ≤ 108/100*f (p-1) := by
    by_cases he : q=p+2
    · subst q
      change f (p+3) < 0 at hnq
      linarith only [hnq,hb0]
    obtain ⟨hz,hw,hq1,hq2⟩ := recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
    linarith only [hz,hw,hq1,hq2,hb0]
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  rw [show p-1+1=p by omega] at he₂
  have push (n : ℕ) : (A^n) i i * (A^(p-1)) i j ≤ (A^(n+(p-1))) i j := by
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^n) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  have hys : 16*f (p+2) ≤ 108/100*f (p-1) := by linarith only [hj0,hx]
  constructor
  · have hh := push 2
    rw [show 2+(p-1)=p+1 by omega] at hh
    apply le_of_mul_le_mul_right _ (mul_pos hs h0)
    linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha 2 i i),hh,pair (p+1),
      hys,mul_neg_of_pos_of_neg hs (show f (p+1) < 0 from hnp),mul_le_mul_of_nonneg_right hshift h0.le,h0]
  have hh := push 3
  rw [show 3+(p-1)=p+2 by omega] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha 3 i i),hh,pair (p+2),
    hw,mul_le_mul_of_nonneg_left hys hs.le,mul_le_mul_of_nonneg_right hshift h0.le,h0]

theorem midCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    4/5*(l a+l b+l c+l d) ≤ s →
    let R := l a+l b+l c+l d
    (A^2) i i ≤ 85/1000*R^2 ∧ (A^3) i i ≤ 24/100*R^3 := by
  intro hshift
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let r := R⁻¹
  have hc : 0 < r := inv_pos.mpr hr
  have hd' : IsNonnegDiagonalization (r • A) S (fun k => r*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => r * l k) = r • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (r • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hn (m : ℕ) (hh : lev S l s (m+1) i j < 0) :
      lev S (fun k => r*l k) (r*s) (m+1) i j < 0 := by
    have heq : lev S (fun k => r*l k) (r*s) (m+1) i j = r^m * lev S l s (m+1) i j := by
      rw [lev,lev,spec_apply,spec_apply,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add,mul_pow,pow_succ r, mul_assoc (r^m), mul_div_assoc (r^m), mul_div_mul_left _ _ hc.ne']
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) hh
  have he : r*l a+r*l b+r*l c+r*l d=1 := by
    rw [← mul_add,← mul_add,← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hsh : 4/5 ≤ r*s := by
    change 4/5*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := midUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^2) i i ≤ 85/1000 ∧ ((r • A)^3) i i ≤ 24/100 at hw
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,r,inv_pow,← div_eq_inv_mul] at hw
  exact ⟨(div_le_iff₀ (pow_pos hr 2)).mp hw.1,(div_le_iff₀ (pow_pos hr 3)).mp hw.2⟩

end NLA.Statements.MF15
