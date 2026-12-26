import MF15Proof.OutsidePair

/-! Use the diagonal cost and the predecessor of a return to restrict large shifts. -/

namespace NLA.Statements.MF15
open Finset Matrix
theorem correctedDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    6*f p ≤ R*((1+R/(16*s))*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*((1+R/(16*s))*f (p-1)) ∧ 16*f (p+2) ≤ R^3*((1+R/(16*s))*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*((1+R/(16*s))*f (p-1)) := by
  classical
  let f := fun m => lev S l s m i j
  let G := dropTerm (l a) f
  have pair (m : ℕ) : f (m+1) + s*f m = (A^m) i j := lev_pair hd hs m i j
  have flags (k : ℕ) (hk : f (k+1) < 0) : 0 < f k ∧ G k < 0 ∧ 0 < G (k+1) := by
    have hleft : 0 < f k := pos_of_mul_pos_right
      (by linarith only [pair k,hk,powers_nn ha k i j] : 0 < s*f k) hs.le
    refine ⟨hleft,?_,?_⟩ <;> unfold G dropTerm
    · linarith only [hk,mul_pos (hl a) hleft]
    · linarith only [mul_neg_of_pos_of_neg hs hk, pair (k+1),powers_nn ha (k+1) i j,
        mul_neg_of_pos_of_neg (hl a) hk]
  obtain ⟨hfp,hpn,hpp⟩ := flags p hnp
  obtain ⟨_,hqn,hqp⟩ := flags q hnq
  let z := fun i' => S i i' * S⁻¹ i' j / (s+l i')
  have hf (m : ℕ) : f m = ∑ i' ∈ univ, z i' * l i'^m := by
    rw [show f m = _ from spec_apply S (fun k => l k^m/(s+l k)) i j]
    exact sum_congr rfl fun k _ => by unfold z; ring
  have ht := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  have hz := drop_pattern G (l b) (l c) (l d) (hl b) (hl c) (hl d)
    (by omega : 2 ≤ p) hq hpn hpp hqn hqp (by
      refine ⟨(((univ.erase a).erase b).erase c).erase d,
        (fun k => z k*(l k-l a)*(l k-l b)*(l k-l c)*(l k-l d)),fun k => Real.log (l k),?_,?_⟩
      · simp [card_erase_of_mem,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
      · intro m
        rw [show dropTerm (l d) (dropTerm (l c) (dropTerm (l b) G)) m = _ from ht m]
        refine sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_def_of_pos (hl k), Real.rpow_natCast])
  have hpos : -s*f (p+1) ≤ f (p+2) := by linarith only [pair (p+1),powers_nn ha (p+1) i j]
  have hnn (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ p) : 0 ≤ f m := by
    rw [← Nat.sub_add_cancel hm]
    exact no_third ha hd hl hs hnp hnq hq.ne _ (by omega) (by omega)
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 ≤ f (p+2) := by linarith only [hpos,mul_pos hs hx]
  have hb := hnn (p-1) (by omega) (by omega)
  intro _ _
  let R := l a+l b+l c+l d
  have hr : 0 < R := by unfold R; have := hl a; have := hl b; have := hl c; have := hl d; positivity
  have hz0 : 0 ≤ R/(16*s) := by positivity
  refine tight_drop _ _ _ _ ((1+R/(16*s))*f (p-1)) (f p) (-f (p+1)) (f (p+2)) (hl a) (hl b) (hl c) (hl d)
    (by positivity) hfp.le hx.le hy ?_
  unfold G dropTerm at hz
  simp only [show p-2+1=p-1 by omega,show p-1+1=p by omega] at hz
  have ha0 := hl a
  have hb0 := hl b
  have hc0 := hl c
  have hd0 := hl d
  rcases hz with he|he
  · left
    linarith only [he,show 0 ≤ l a*l b*l c*(R/(16*s))*f (p-1) by positivity]
  right
  let F := cubicSum (l a) (l b) (l c) (l d)
  let P := l a*l b*l c*l d
  have hF : 0 ≤ F := by unfold F cubicSum; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hh : 16*P ≤ (l a+l b+l c+l d)*F := by
    unfold P F cubicSum
    linarith only [mul_nonneg (mul_pos ha0 hb0).le (sq_nonneg (l c-l d)),
      mul_nonneg (mul_pos ha0 hc0).le (sq_nonneg (l b-l d)),
      mul_nonneg (mul_pos ha0 hd0).le (sq_nonneg (l b-l c)),
      mul_nonneg (mul_pos hb0 hc0).le (sq_nonneg (l a-l d)),
      mul_nonneg (mul_pos hb0 hd0).le (sq_nonneg (l a-l c)),
      mul_nonneg (mul_pos hc0 hd0).le (sq_nonneg (l a-l b))]
  have ht : P ≤ (R/(16*s))*(s*F) := by
    rw [show R/(16*s)*(s*F)=R*F/16 by field_simp]
    unfold R
    linarith only [hh]
  have hu := pair (p-2)
  rw [show p-2+1=p-1 by omega] at hu
  have hl : -(P*f (p-2)) ≤ (R/(16*s))*(F*f (p-1)) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_right ht hb,mul_le_mul_of_nonneg_left
      (show 0 ≤ f (p-1)+s*f (p-2) by linarith only [hu,powers_nn ha (p-2) i j]) hP]
  unfold P F cubicSum at hl
  unfold cubicSum pairSum
  linarith only [he,hl]

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix
theorem relaxDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    ∀ c₀ : ℝ, 1+R/(16*s) ≤ c₀ →
    6*f p ≤ R*(c₀*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(c₀*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(c₀*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(c₀*f (p-1)) := by
  intro f R c₀ hc₀
  have hb : 0 ≤ f (p-1) := by
    have hh := no_third ha hd hl hs hnp hnq hq.ne (p-2) (by omega) (by omega)
    rw [show p-2+1=p-1 by omega] at hh
    exact hh
  obtain ⟨h1,h2,h3,h4⟩ := correctedDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  have hr : 0 ≤ R := by unfold R; have := hl a; have := hl b; have := hl c; have := hl d; positivity
  have le := mul_le_mul_of_nonneg_right hc₀ hb
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left le hr),
    h2.trans (mul_le_mul_of_nonneg_left le (sq_nonneg R)),
    h3.trans (mul_le_mul_of_nonneg_left le (pow_nonneg hr 3)),
    h4.trans (mul_le_mul_of_nonneg_left le (pow_nonneg hr 3))⟩

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix
theorem highLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    4/5 * R ≤ s →
    6*f p ≤ R*(4/3*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(4/3*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(4/3*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(4/3*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (4/3)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 700000 in
theorem highUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hshift : 4/5 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    5*(A^(q-p)) i i ≤ 2 := by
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
  obtain ⟨h1,h2,h3,hj0⟩ := highLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(4/3*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(4/3*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(4/3*f (p-1)) at h3
  have hb0 : 0 < 4/3*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(4/3*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 8*f (q-1) ≤ 4/3*f (p-1) ∧ 8*f q ≤ 4/3*f (p-1) := by
    by_cases he : q=p+2
    · subst q
      change 8*f (p+1) ≤ _ ∧ 8*f (p+2) ≤ _
      constructor <;> linarith only [hj0,hx,hb0]
    obtain ⟨hz,hw,hq1,hq2⟩ := recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
    constructor <;> linarith only [hz,hw,hq1,hq2,hb0]
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  have he₄ := pair (q-1)
  rw [show p-1+1=p by omega] at he₂
  rw [show q-1+1=q by omega] at he₄
  have push : (A^(q-p)) i i * (A^(p-1)) i j ≤ (A^(q-1)) i j := by
    rw [show q-1=(q-p)+(p-1) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^(q-p)) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push,
    he₄,hw.2,mul_le_mul_of_nonneg_left hw.1 hs.le,mul_le_mul_of_nonneg_right hshift h0.le,h0]

theorem highCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+2 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    4/5*(l a+l b+l c+l d) ≤ s →
    5*(A^(q-p)) i i ≤ 2*(l a+l b+l c+l d)^(q-p) := by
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
  have hw := highUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change 5*((r • A)^(q-p)) i i ≤ 2 at hw
  rw [smul_pow, Matrix.smul_apply,smul_eq_mul] at hw
  unfold r at hw
  rw [inv_pow,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (pow_pos hr _)] at hw
  change 5*(A^(q-p)) i i ≤ 2*R^(q-p)
  linarith only [hw,pow_pos hr (q-p)]
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def AllShiftCost (R : ℝ) : Prop :=
  4/5*R ≤ W.s → ∀ i p q, 2 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
    5*(W.A^(q-p)) i i ≤ 2*R^(q-p)

lemma highReturn {m q : ℕ} {i : Fin 6} (hi : i ∈ W.N (m+1)) (hq : m+1 < q)
    (hj : i ∈ W.N q) (hu : (W.N (m+1)).card ≤ 1)
    {d : ℝ} (hd : 0 ≤ d) (hlarge : ∀ x ∈ W.N m, d ≤ W.A x x) :
    W.s*d^(q-(m+2)) < (W.A^(q-(m+1))) i i := by
  let k := q-(m+2)
  let c := W.s*d^k
  have hc : 0 ≤ c := mul_nonneg W.hs.le (pow_nonneg hd _)
  have hl (x) (hx : x ∈ W.N m) (n : ℕ) : W.A i x*d^n ≤ (W.A^(n+1)) i x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ d,← mul_assoc,pow_succ W.A (n+1),Matrix.mul_apply]
      exact (mul_le_mul ih (hlarge x hx) hd (powers_nn W.ha _ _ _)).trans
        (single_le_sum (f:=fun r => (W.A^(n+1)) i r*W.A r x)
          (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
  have low (x) (hx : x ∈ univ.erase i) :
      -c * (W.A i x*W.col8 m x) ≤ (W.A^(k+1)) i x*W.col8 (m+1) x := by
    have hnn : 0 ≤ W.col8 (m+1) x := le_of_not_gt fun hn =>
      (mem_erase.mp hx).1 (card_le_one.mp hu x (W.inN.mpr hn) i hi)
    rcases le_or_gt 0 (W.col8 m x) with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (mul_nonneg (W.ha _ _) h)).trans
        (mul_nonneg (powers_nn W.ha _ _ _) hnn)
    have hy : W.s*(-W.col8 m x) ≤ W.col8 (m+1) x := by
      unfold col8
      linarith only [lev_pair W.hd W.hs (m+1) x W.j,powers_nn W.ha (m+1) x W.j]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hl x (W.inN.mpr h) k) hy
      (mul_nonneg W.hs.le (neg_nonneg.mpr h.le)) (powers_nn W.ha _ _ _))
    unfold c; ring
  have ht := sum_le_sum low
  rw [← mul_sum] at ht
  have h1 : W.col8 (m+1) i = W.A i i*W.col8 m i +
      ∑ x ∈ univ.erase i, W.A i x*W.col8 m x := by
    rw [add_sum_erase _ (fun x => W.A i x*W.col8 m x) (mem_univ i)]
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have h2 : W.col8 q i = (W.A^(k+1)) i i*W.col8 (m+1) i +
      ∑ x ∈ univ.erase i, (W.A^(k+1)) i x*W.col8 (m+1) x := by
    rw [add_sum_erase _ (fun x => (W.A^(k+1)) i x*W.col8 (m+1) x) (mem_univ i)]
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show m+1+1+(k+1)=q+1 by unfold k; omega]
  have hn : 0 ≤ W.col8 m i := le_of_not_gt fun h => W.near (W.inN.mpr h) hi
  rw [show q-(m+1)=k+1 by unfold k; omega]
  change c < _
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ -W.col8 (m+1) i from (neg_pos.mpr (W.inN.mp hi)).le)
  linarith only [ht,h2,show W.col8 q i < 0 from W.inN.mp hj,congrArg (fun x => c*x) h1,
    mul_nonneg hc (mul_nonneg (W.ha i i) hn)]

lemma lowPredecessor {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllShiftCost R)
    (hs : 4/5*R ≤ W.s) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q) (hm : q ≤ 8)
    {i : Fin 6} (hi : i ∈ W.N p) (hj : i ∈ W.N q) (hu : (W.N p).card ≤ 1) :
    ∃ x ∈ W.N (p-1), W.A x x < 89/100*R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  by_contra! hall
  rw [Nat.succ_sub_one] at hall
  have hr := h.pos
  have hh := W.highReturn (m:=m) hi hq hj hu (by positivity : 0 ≤ 89/100*R) hall
  have hk := hc hs i (m+1) q hp hq hm hi hj
  let k := q-(m+2)
  have he : (2:ℝ) ≤ 4*(89/100)^k := by
    have : k ≤ 5 := by unfold k; omega
    interval_cases k <;> norm_num
  rw [show q-(m+1)=k+1 by unfold k; omega,pow_succ R k] at hk
  rw [show q-(m+2)=k from rfl,mul_pow,show q-(m+1)=k+1 by unfold k; omega] at hh
  linarith only [hh,hk,mul_le_mul_of_nonneg_right he (mul_nonneg (pow_pos hr k).le hr.le),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (89/100:ℝ)^k*R^k),
    pow_succ R k]

lemma highOutside {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hq : p < q) (hm : q ≤ 8) (he : W.v q = W.v p) (hb : (W.suffix p).card = 4)
    {x : Fin 6} (hx : x ∉ W.suffix p) : 89/100*R ≤ W.A x x := by
  have hs := sum_add_sum_compl (W.suffix p) (fun i => W.A i i)
  rw [W.tr,← add_sum_erase _ _ (mem_compl.mpr hx)] at hs
  have hr := h.pos
  have ht : (∑ m ∈ Icc p 8, W.D m) ≤ 36/100*R := by
    by_contra! hn
    linarith only [h.thin p q hp hq hm he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hn.le 2]
  have hu := sum_le_sum (s:=((W.suffix p)ᶜ.erase x)) (fun i _ => h.diag i)
  rw [sum_const,card_erase_of_mem (mem_compl.mpr hx),card_compl,hb] at hu
  norm_num at hu
  linarith only [h.small,hu,hs,(W.suffix_cost p).trans ht]

lemma firstInside {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllShiftCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8)
    (he : W.v q = W.v 2) (hu : (W.N 2).card ≤ 1) :
    ∃ x ∈ W.N 1, x ∈ W.suffix 2 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨x,hx,hd⟩ := W.lowPredecessor h hc hs le_rfl hq hm (W.v_in 2 (by decide))
    (he ▸ W.v_in _ hm) hu
  exact ⟨x,hx,by by_contra hn; exact hd.not_ge (W.highOutside h le_rfl hq hm he hb hn)⟩

lemma highThirdGain {R ρ : ℝ} (h : W.Spectral R ρ)
    (hs : 4/5*R ≤ W.s) {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2)
    (ht : 1-36/100*R ≤ W.A x x + W.D 1)
    (h1 : (W.N 1).card ≤ 1) (h2 : W.N 2 ⊆ {x,W.v 2})
    (hc : 9*(W.A^2) (W.v 2) (W.v 2) ≤ R^2) :
    3/5*R^2*W.X 1 ≤ W.col8 3 (W.v 1) := by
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
  have loss : -(R^2/9*W.X 1) ≤ W.A v i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i v*W.X 1 ≤ W.col8 2 i at hh
    change 9*(W.A^2) i i ≤ R^2 at hc
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha v i),
      mul_le_mul_of_nonneg_right (square_edge W.ha i v i) hy.le,
      mul_le_mul_of_nonneg_right hc hy.le]
  have keep : b*W.col8 2 v + W.A v x*W.col8 2 x + W.A v i*W.col8 2 i ≤ W.col8 3 v := by
    let B : Finset (Fin 6) := {v,x,i}
    have hh : (∑ r ∈ B, W.A v r*W.col8 2 r) ≤ ∑ r, W.A v r*W.col8 2 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (h2 (W.inN.mpr h')))
    have hv : v ≠ i := (W.different 1 (by decide)).symm
    have hvx : v ≠ x := hx.symm
    have hxi : x ≠ i := hi
    simp only [B,sum_insert,mem_insert,mem_singleton,hv,hvx,hxi,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    rw [add_assoc]
    exact hh
  unfold d at gain
  linarith only [gain,loss,keep,mul_le_mul_of_nonneg_right hs (mul_pos hr hy).le,
    mul_pos (pow_pos hr 2) hy]

lemma repeatThird {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (ht : 89/100*R ≤ W.D 1)
    (hg : 3/5*R^2*W.X 1 ≤ W.col8 3 (W.v 1)) (h1 : (W.N 1).card ≤ 1)
    {q : ℕ} (hq : 3 < q) (hm : q ≤ 8) (he : W.v 3 ∈ W.N q) :
    1 < (W.N 3).card := by
  by_contra! hu

  let v := W.v 1
  let z := W.v 3
  let L := q-3
  let d := 77/100*R
  have hr := h.pos
  have hd : 0 < d := by unfold d; positivity
  have hq' : q ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) he
  have hl : 2 ≤ L := by unfold L; omega
  have hl' : L ≤ 5 := by unfold L; omega
  have hv : d ≤ W.A v v := by
    change 77/100*R ≤ W.D 1
    linarith only [ht,hr]
  have hρ := hv.trans (h.diag v)
  have hx := W.xp 1 (by decide)
  have hz := W.xp 3 (by decide)
  have hpay : d^2 * W.X 1 ≤ W.col8 3 v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hx.le) hg
    unfold d
    linarith only [sq_nonneg R]
  have hn : v ∉ W.N 3 := fun h' => (W.inN.mp h').not_ge ((by positivity : 0 ≤ d^2*W.X 1).trans hpay)
  have hcost : (W.A^L) z z ≤ d^L := by
    have hpow : R^L ≤ 4*d^L := by
      unfold d
      rw [mul_pow,← mul_assoc]
      have hh : (1:ℝ) ≤ 4*(77/100:ℝ)^L := by
        interval_cases L <;> norm_num
      exact le_mul_of_one_le_left (pow_nonneg hr.le _) hh
    exact le_of_mul_le_mul_left ((hc z 3 q le_rfl hq hm (W.v_in 3 (by decide)) he).trans hpow)
      (by norm_num : (0:ℝ) < 4)
  have hvz : v ≠ z := fun e => hn (by rw [e]; exact W.v_in 3 (by decide))
  have hbad : (W.A^L) z v*W.col8 3 v + (W.A^L) z z * (-W.X 3) < 0 := by
    rw [show -W.X 3 = W.col8 3 z from neg_neg _]
    have hh := pair_lower (fun r => (W.A^L) z r * W.col8 3 r) v z hvz (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hh => hr
        (card_le_one.mp hu r (W.inN.mpr hh) z (W.v_in 3 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 3+1+L=q+1 by unfold L; omega]
    exact W.inN.mp he
  have hpush (k : ℕ) : d^k*(W.A^2) z v ≤ (W.A^(2+k)) z v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (2+k),Matrix.mul_apply]
      refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(2+k)) z r*W.A r v)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ v))
      rw [mul_comm _ (W.A v v)]
      exact mul_le_mul hv ih (mul_nonneg (pow_nonneg hd.le _) (powers_nn W.ha _ _ _)) (W.ha v v)
  have ha : W.X 3 ≤ (W.A^2) z v*W.X 1 := by
    have hh := W.simpleSum (by decide) h1 2 z
    change -(W.A^2) z v * W.X 1 ≤ W.col8 3 z at hh
    change -W.col8 3 z ≤ _
    linarith only [hh]
  have he' := hpush (L-2)
  rw [show 2+(L-2)=L by omega] at he'
  have hfinal : d^L*W.X 3 ≤ (W.A^L) z v*W.col8 3 v := by
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hd.le _)).trans ?_
    refine le_trans ?_ (mul_le_mul he' hpay (mul_nonneg (sq_nonneg d) hx.le) (powers_nn W.ha _ _ _))
    rw [show d^L = d^(L-2)*d^2 by rw [← pow_add,Nat.sub_add_cancel hl]]
    exact le_of_eq (by ring)
  linarith only [hfinal,hbad,mul_le_mul_of_nonneg_right hcost hz.le]

lemma shiftSquare {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 4/5*R ≤ W.s)
    {i : Fin 6} {p q : ℕ} (hp : 2 ≤ p) (hq : p < q) (hi : i ∈ W.N p) (hj : i ∈ W.N q) :
    9*(W.A^2) i i ≤ R^2 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hn := W.inN.mp hi
  have hm := W.inN.mp hj
  have hh := next_loss8 W.ha W.hd W.hl W.hs i W.j hp hq hn hm a b c d hab hac had hbc hbd hcd
  rw [← hR] at hh
  have hr := h.pos
  have hf := hh (by linarith only [hs,hr])
  have h0 := no_third W.ha W.hd W.hl W.hs hn hm hq.ne (p-2) (by omega) (by omega)
  rw [show p-2+1=p-1 by omega] at h0
  have h1 := lev_pair W.hd W.hs (p-1) i W.j
  rw [show p-1+1=p by omega] at h1
  have h2 : 0 < lev W.S W.l W.s p i W.j := pos_of_mul_pos_right
    (by linarith only [lev_pair W.hd W.hs p i W.j,hn,powers_nn W.ha p i W.j] :
      0 < W.s*lev W.S W.l W.s p i W.j) W.hs.le
  have hy : W.s*lev W.S W.l W.s (p-1) i W.j < (W.A^(p-1)) i W.j := by linarith only [h1,h2]
  have hp' := (mul_nonneg W.hs.le h0).trans_lt hy
  have ht := single_le_sum (s:=univ) (f:=fun r => (W.A^2) i r*(W.A^(p-1)) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 2+(p-1)=p+1 by omega] at ht
  apply le_of_mul_le_mul_right _ (mul_pos hr hp')
  linarith only [mul_le_mul_of_nonneg_left ht W.hs.le,mul_le_mul_of_nonneg_left hf W.hs.le,
    mul_lt_mul_of_pos_left hy (pow_pos hr 3),
    mul_le_mul_of_nonneg_right (show 9*R ≤ 12*W.s by linarith only [hs,hr])
      (mul_nonneg (powers_nn W.ha 2 i i) hp'.le),
    mul_le_mul_of_nonneg_left (show (W.A^(p+1)) i W.j ≤ lev W.S W.l W.s (p+2) i W.j by
      linarith only [lev_pair W.hd W.hs (p+1) i W.j,mul_neg_of_pos_of_neg W.hs hn]) W.hs.le]

end NLA.Statements.MF15.Eight
