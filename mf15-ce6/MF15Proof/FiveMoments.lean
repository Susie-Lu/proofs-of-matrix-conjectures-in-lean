import MF15Proof.TinyLoss

/-! Compare short loops with five-root moment bounds. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma monoScalar {R r x m T : ℝ} (hr : 89/100*R ≤ r) (hR : 0 < R) (hx : 0 ≤ x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    6*(336/1000*r+915/10000*R)*R^2 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 6*(336/1000*r+915/10000*R)*R^2 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxr hx) hR.le,
        mul_le_mul_of_nonneg_right hxr (sq_nonneg R),mul_le_mul_of_nonneg_right hr (sq_nonneg R),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hx) hR.le,mul_nonneg hx (sq_nonneg R),pow_pos hR 3]
    · rw [hm,min_eq_right h]
      have hx' := sub_nonneg.mpr h
      have hr' := sub_nonneg.mpr (h.trans hxr)
      linarith only [mul_nonneg (mul_nonneg hr' hx') hR.le,
        mul_nonneg hr' (sq_nonneg R),mul_nonneg hx' (sq_nonneg R),pow_pos hR 3]
  have hT : L ≤ T := ht
  have hq : 0 ≤ T^2+T*L+L^2-3*(r^2+x^2+m*R) := by
    linarith only [he,pow_le_pow_left₀ hL hT 2,mul_le_mul_of_nonneg_right hT hL]
  linarith only [hlow,mul_nonneg (sub_nonneg.mpr hT) hq]

variable (W : Eight)
lemma monoSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 89/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    6*(336/1000*W.l z+915/10000*R)*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+82/100*R ≤ T := by linarith only [ht,hn]
  have hm : m ≤ W.l u := min_le_left _ _
  have hs : ∑ i ∈ B, (3*T*W.l i^2-2*W.l i^3) ≤ (3*T*m-2*m^2)*R := by
    rw [← he,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl : W.l i ≤ m := by
      refine le_min (hx i (mem_erase.mp hi).2) ?_
      rw [← he]
      exact single_le_sum (f:=W.l) (fun j _ => (W.hl j).le) hi
    have hd : 0 ≤ 3*T-2*(m+W.l i) := by
      linarith only [ht',hz,hm,hl,hR,W.hl u]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) (W.hl i).le]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  linarith only [hs,monoScalar hr hR (W.hl u).le hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix

/-- Amount besides the two-cycle which we retain in the determinant bound. -/
noncomputable def monoFee (R ρ s : ℝ) := (336/1000*ρ-96/1000*R-s)*R^2

lemma monoPos {R ρ s : ℝ} (hr : 0 < R) (hp : 89/100*R ≤ ρ) (hs : s ≤ 1/5*R) :
    0 ≤ monoFee R ρ s := by
  exact mul_nonneg (by linarith only [hr,hp,hs]) (sq_nonneg R)

lemma monoScalarPay {R ρ s : ℝ} (hr : 0 < R) (hp : 89/100*R ≤ ρ) (hs : 0 < s) :
    let d := 89/100*R
    d*(ρ+s)*(172/1000*R^2-s*d) ≤ (d-s)*monoFee R ρ s := by
  dsimp only [monoFee]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_pos hr 3).le,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hs.le (sq_nonneg R)),
    mul_nonneg (sq_nonneg R) (sq_nonneg (s-152/1000*R)),
    mul_nonneg (pow_pos hr 3).le hs.le, pow_pos hr 4]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 1300000 in
theorem monoUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hshift : s ≤ 1/5) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^(q-p)) i i ≤ 12/100 := by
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
  obtain ⟨h1,h2,h3,hj0⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  change 6*f p ≤ R*(f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(f (p-1)) at h3
  have hb0 : 0 < f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 10*f (p+3) ≤ f (p-1) ∧ 10*f (p+4) ≤ f (p-1) ∧ 10*f (q-1) ≤ f (p-1) ∧ 10*f q ≤ f (p-1) := by
    exact recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
  have hqm : 10*f (q-2) ≤ f (p-1) := by
    rcases (show q-2=p+2 ∨ q-2=p+3 by omega) with e|e
    · rw [e]; linarith only [hj0,hx,hy]
    rw [e]; exact hw.1
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have pair (m : ℕ) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₁ := pair (p-2)
  have he₃ := pair (q-2)
  rw [show p-2+1=p-1 by omega] at he₁
  rw [show q-2+1=q-1 by omega] at he₃
  change 0 ≤ f (p-2) at hn
  have push : (A^(q-p)) i i * (A^(p-2)) i j ≤ (A^(q-2)) i j := by
    rw [show q-2=(q-p)+(p-2) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^(q-p)) i r*(A^(p-2)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : f (p-1) ≤ (A^(p-2)) i j := by linarith only [he₁,mul_nonneg hs.le hn]
  apply le_of_mul_le_mul_right _ hb0
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push,
    he₃,hw.2.2.1,mul_le_mul_of_nonneg_left hqm hs.le,mul_le_mul_of_nonneg_right hshift hb0.le]

theorem monoLoop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    s ≤ (l a+l b+l c+l d)/5 →
    let R := l a+l b+l c+l d
    (A^(q-p)) i i ≤ 12/100*R^(q-p) := by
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
  have hsh : r*s ≤ 1/5 := by
    change s ≤ R/5 at hshift
    unfold r
    rw [← div_eq_inv_mul,div_le_iff₀ hr]
    linarith only [hshift]
  have hw := monoUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^(q-p)) i i ≤ 12/100 at hw
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul] at hw
  unfold r at hw
  rw [inv_pow,← div_eq_inv_mul,
    div_le_iff₀ (pow_pos hr _)] at hw
  exact hw
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma monoDet {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    {q : ℕ} (hq : 6 ≤ q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.l z+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R (W.l z) W.s < W.detOut u v t := by
  intro R
  obtain ⟨h,-,-,-,-,-,-,-,hdet⟩ := W.duoAt hz hx hx'
  have hq2 : 2 < q := by omega
  have hs := W.loopBelow hz hx hx' hq2 hm he
  have hi : W.v 2 ∈ W.N q := he ▸ W.v_in q hm
  have h0 : W.v 2 ∉ W.N (q-2) := fun hh => (W.inN.mp hh).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide)) (W.inN.mp hi) hq2.ne _ (by omega) (by omega))
  have hh := W.freshCube hz hx hq hi h0 (by linarith only [hs])
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hti : t ≠ i := fun e => W.near hn (e.symm ▸ W.v_in 2 (by decide))
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq2 hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  obtain ⟨hmass,hb'⟩ := W.innerMass h hq2 hm he ht hn
  rw [he'] at hmass
  simp [huv,hut,hvt,← add_assoc] at hmass
  rw [← sub_le_iff_le_add] at hmass

  have ha := W.highOutside h le_rfl hq2 hm he hb hu
  have hg := W.monoSpectral hx (hz x) hx' (show ∑ i ∈ (univ.erase z).erase x, W.l i = R from rfl)
    (ha.trans (h.diag u)) h.pos hmass
  have hl := W.triCut (W.innerSet t)
  rw [he'] at hl
  have hii : i ∈ W.innerSet t := mem_erase.mpr ⟨hti.symm,hi⟩
  rw [← add_sum_erase _ _ hii] at hl
  have hB := W.loopCube h hq2 hm he ht hn
  let T := W.A u u+W.A v v+W.A t t
  have hp : 0 ≤ T := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hT : W.l z+W.s ≤ T := by
    unfold T
    linarith only [hmass,hs,h.small,h.pos]
  have h1 := mul_le_mul_of_nonneg_left (W.loopSquare i u v t huv hut hui hvt hvi hti) hp
  have h2 := mul_le_mul_of_nonneg_right hT (mul_nonneg (W.ha i t) (W.ha t i))
  have h3 := mul_nonneg hp (sq_nonneg (W.A i i))
  unfold T i at h1 h2 h3
  unfold i at hl
  unfold monoFee R at *
  linarith only [hg,hl,hB,hh.trans (min_le_left _ _),W.triFormula u v t huv hut hvt,h1,h2,h3]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
variable (A : Matrix (Fin 6) (Fin 6) ℝ)
noncomputable def lowTwo (S : Finset (Fin 6)) (i j : Fin 6) :=
  ∑ x ∈ S, A i x*A x j
noncomputable def lowThree (S : Finset (Fin 6)) (i j : Fin 6) :=
  ∑ x ∈ S, A i x*lowTwo A S x j
noncomputable def lowFour (S : Finset (Fin 6)) (i j : Fin 6) :=
  ∑ x ∈ S, ∑ z ∈ S, A i x * (lowTwo A S x z * A z j)

set_option maxHeartbeats 3500000 in
lemma lowFourPoly (ha : ∀ i j, 0 ≤ A i j) (i t e x j : Fin 6)
    (hit : i ≠ t) (hie : i ≠ e) (hix : i ≠ x) (hte : t ≠ e) (htx : t ≠ x) (hex : e ≠ x)
    (hj : j ∈ ({i,t,e,x} : Finset _)) (hne : j ≠ i) :
    let S : Finset _ := {i,t,e,x}
    lowFour A S i j ≤ (∑ r ∈ S, A r r)*lowThree A S i j+
      (A i t*A t i+lowTwo A S e e+lowTwo A S x x)*lowTwo A S i j+
      (lowThree A S e e+lowThree A S x x)*A i j := by
  intro S
  simp only [mem_insert,mem_singleton] at hj
  have hii0 := ha i i
  have hit0 := ha i t
  have hie0 := ha i e
  have hix0 := ha i x
  have hti0 := ha t i
  have htt0 := ha t t
  have hte0 := ha t e
  have htx0 := ha t x
  have hei0 := ha e i
  have het0 := ha e t
  have hee0 := ha e e
  have hex0 := ha e x
  have hxi0 := ha x i
  have hxt0 := ha x t
  have hxe0 := ha x e
  have hxx0 := ha x x
  rcases hj with h|rfl|rfl|rfl
  · contradiction
  all_goals
    simp [lowFour,lowThree,lowTwo,S,hit,hie,hix,hte,htx,hex]
    apply sub_nonneg.mp
    ring_nf
    positivity

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A : Matrix (Fin 6) (Fin 6) ℝ} (ha : ∀ i j, 0 ≤ A i j)

include ha
lemma lowTwoBound (S : Finset (Fin 6)) (i j : Fin 6) :
    0 ≤ lowTwo A S i j ∧ lowTwo A S i j ≤ (A^2) i j := by
  rw [sq,Matrix.mul_apply]
  exact ⟨sum_nonneg fun _ _ => mul_nonneg (ha _ _) (ha _ _),
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => mul_nonneg (ha _ _) (ha _ _))⟩

lemma lowThreeBound (S : Finset (Fin 6)) (i j : Fin 6) :
    lowThree A S i j ≤ (A^3) i j := by
  rw [show 3=2+1 from rfl,pow_succ' A 2,Matrix.mul_apply]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (lowTwoBound ha S x j).2 (ha _ _)

lemma insertMiddle {S : Finset (Fin 6)} {d : ℝ} (high : ∀ r ∉ S, d ≤ A r r)
    (x z : Fin 6) : d*(A^2) x z ≤ (A^3) x z +
      (if x ∈ S then if z ∈ S then d * lowTwo A S x z else 0 else 0) := by
  by_cases hx : x ∈ S
  · simp only [ite_eq_left hx]
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz,show 3=2+1 from rfl,pow_succ' A 2,Matrix.mul_apply]
      conv_lhs => rw [sq,Matrix.mul_apply,← sum_add_sum_compl S,mul_add]
      rw [add_comm]
      apply add_le_add_left
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ)
        (fun _ _ _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)))
      refine sum_le_sum fun y hy => ?_
      have hh := single_le_sum (f:=fun r => A y r*A r z)
        (fun _ _ => mul_nonneg (ha _ _) (ha _ _)) (mem_univ y)
      rw [← Matrix.mul_apply,← sq] at hh
      linarith only [mul_le_mul_of_nonneg_left hh (ha x y),
        mul_le_mul_of_nonneg_right (high y (mem_compl.mp hy)) (mul_nonneg (ha x y) (ha y z))]
    rw [ite_eq_right hz,add_zero,show 3=2+1 from rfl,pow_succ A 2,Matrix.mul_apply,mul_comm]
    exact (mul_le_mul_of_nonneg_left (high z hz) (powers_nn ha _ _ _)).trans
      (single_le_sum (f:=fun r => (A^2) x r*A r z)
        (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (ha _ _)) (mem_univ z))
  rw [ite_eq_right hx,add_zero,show 3=2+1 from rfl,pow_succ' A 2,Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_right (high x hx) (powers_nn ha _ _ _)).trans
    (single_le_sum (f:=fun r => A x r*(A^2) r z)
      (fun _ _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ x))

lemma surround (i j : Fin 6) (k : ℕ) :
    (A^(k+2)) i j = ∑ x, ∑ z, A i x*((A^k) x z*A z j) := by
  rw [pow_succ' A (k+1),Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_succ,Matrix.mul_apply,mul_sum]

lemma insertHigh {S : Finset (Fin 6)} {d : ℝ} (high : ∀ r ∉ S, d ≤ A r r)
    (i j : Fin 6) : d*((A^4) i j-lowFour A S i j) ≤ (A^5) i j := by
  have he : d*lowFour A S i j = ∑ x, ∑ z, A i x*
      ((if x ∈ S then if z ∈ S then d*lowTwo A S x z else 0 else 0)*A z j) := by
    rw [lowFour,mul_sum]
    refine Eq.trans ?_ (sum_subset (subset_univ S) (fun x _ hx => by simp [hx]))
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine Eq.trans ?_ (sum_subset (subset_univ S) (fun z _ hz => by simp [hz]))
    refine sum_congr rfl fun z hz => ?_
    rw [ite_eq_left hx,ite_eq_left hz]
    ring
  rw [mul_sub,sub_le_iff_le_add,he,show 4=2+2 from rfl,surround ha i j 2,
    show 5=3+2 from rfl,surround ha i j 3,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (insertMiddle ha high x z) (mul_nonneg (ha i x) (ha z j))]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
set_option maxHeartbeats 800000 in
lemma fiveScalar {R s E a b c f g z : ℝ} (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/5)
    (ha : 0 < a) (he : 0 ≤ E) (hb : b ≤ s*a) (hc : 16*s^2*c ≤ R^3*(s+R/16)*a)
    (hg : g < s*f) (hE : E^2*a ≤ g) (hz : z*a ≤ g)
    (hf : 89/100*R*(f-(3/2*s*c+(E+2*R^2/9)*b+R^3/8*a)) ≤ g) :
    z ≤ 89/100*R*(s+R/16)*R^2 := by
  have hE' : R^2*E*a ≤ g+R^4/4*a := by
    linarith only [hE,mul_nonneg (sq_nonneg (E-R^2/2)) ha.le]
  have hsq := pow_le_pow_left₀ hs.le hs' 2
  have h1 : s^2*(E+2*R^2/9)*a ≤ g/25+19/1000*R^4*a := by
    linarith only [hE',mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ (E+2*R^2/9)*a by positivity),mul_pos (pow_pos hr 4) ha]
  have h2 : 0 ≤ g := (mul_nonneg (sq_nonneg E) ha.le).trans hE
  apply le_of_mul_le_mul_right _ ha
  refine hz.trans ?_
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hf hs.le,
    mul_lt_mul_of_pos_left hg hr,mul_le_mul_of_nonneg_right hs' h2,
    mul_le_mul_of_nonneg_left hc hr.le,mul_le_mul_of_nonneg_left h1 hr.le,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ R*s*(E+2*R^2/9) by positivity),
    mul_pos (mul_pos hs (pow_pos hr 4)) ha,mul_pos (pow_pos hr 5) ha]
end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
theorem fiveLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    ∀ H : ℝ, 0 ≤ H → (0 ≤ f (p-2) ∨ R ≤ 16*H*s) →
    6*f p ≤ R*((1+H)*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*((1+H)*f (p-1)) ∧ 16*f (p+2) ≤ R^3*((1+H)*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*((1+H)*f (p-1)) := by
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
    by_contra! hn
    let t : Finset ℕ := {m-1,p,q}
    have hn' : lev S l s (m-1+1) i j < 0 := by rw [Nat.sub_add_cancel hm]; exact hn
    have hneg (r) (hr : r ∈ t) : lev S l s (r+1) i j < 0 := by
      simp [t] at hr
      rcases hr with rfl|rfl|rfl <;> assumption
    have hi := lev_capacity ha hd hl hs i j t hneg (by simp [t])
    have hu : (univ.image l).card ≤ 6 := card_image_le.trans (by simp)
    have ht : t.card = 3 := by simp [t,show m-1 ≠ p by omega,hq.ne,show m-1 ≠ q by omega]
    omega
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 ≤ f (p+2) := by linarith only [hpos,mul_pos hs hx]
  have hb := hnn (p-1) (by omega) (by omega)
  intro _ _ H hH hr
  refine tight_drop _ _ _ _ ((1+H)*f (p-1)) _ _ _ (hl a) (hl b) (hl c) (hl d)
    (by positivity) hfp.le hx.le hy ?_
  unfold G dropTerm at hz
  simp only [show p-2+1=p-1 by omega,show p-1+1=p by omega] at hz
  have ha0 := hl a
  have hb0 := hl b
  have hc0 := hl c
  have hd0 := hl d
  rcases hz with he|he
  · left
    linarith only [he,show 0 ≤ l a*l b*l c*H*f (p-1) by positivity]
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
  have hg : 0 ≤ H*(F*f (p-1)) := by positivity
  have hl : -(P*f (p-2)) ≤ H*(F*f (p-1)) := by
    rcases hr with hr|hr
    · exact (neg_nonpos.mpr (mul_nonneg hP hr)).trans hg
    have ht : P ≤ H*(s*F) := by
      linarith only [hh,mul_le_mul_of_nonneg_right hr hF]
    have hu := pair (p-2)
    rw [show p-2+1=p-1 by omega] at hu
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_right ht hb,mul_le_mul_of_nonneg_left
      (show 0 ≤ f (p-1)+s*f (p-2) by linarith only [hu,powers_nn ha (p-2) i j]) hP]
  unfold P F cubicSum at hl
  unfold cubicSum pairSum
  linarith only [he,hl]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

lemma fiveMoment (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i j : Fin 6}
    (h2 : lev S l s (2+1) i j < 0) (h5 : lev S l s (5+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let R := l a+l b+l c+l d
    0 < A i j ∧ (A^2) i j ≤ s*A i j ∧
    16*s^2*(A^3) i j ≤ R^3*(s+R/16)*A i j ∧ (A^5) i j < s*(A^4) i j := by
  intro R
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let f := fun n => lev S l s n i j
  have hn := no_third ha hd hl hs h2 h5 (by decide) 0 (by decide) (by decide)
  have h3 := no_third ha hd hl hs h2 h5 (by decide) 3 (by decide) (by decide)
  have hp (n) : f (n+1) + s*f n = (A^n) i j := lev_pair hd hs _ _ _
  have h1 := hp 1
  rw [pow_one] at h1
  change f (2+1) < 0 at h2
  change f (5+1) < 0 at h5
  change 0 ≤ f 1 at hn
  change 0 ≤ f 4 at h3
  have hy : s*f 1 ≤ A i j := by
    have hx : 0 < f 2 := pos_of_mul_pos_right
      (by linarith only [hp 2,h2,powers_nn ha 2 i j] : 0 < s*f 2) hs.le
    linarith only [h1,hx]
  have hlt : (A^2) i j < s*A i j := by
    linarith only [hp 2,h2,congrArg (fun z => s*z) h1,
      mul_nonneg (sq_nonneg s) hn]
  refine ⟨pos_of_mul_pos_right ((powers_nn ha _ _ _).trans_lt hlt) hs.le,hlt.le,?_,?_⟩
  · let H := R/(16*s)
    have he : 16*H*s=R := by unfold H; field_simp
    have hh := (fiveLocal ha hd hl hs i j le_rfl (by decide : 2 < 5) h2 h5
      a b c d hab hac had hbc hbd hcd H (by unfold H; positivity) (Or.inr he.ge)).2.2.1
    change 16*f 4 ≤ R^3*((1+H)*f 1) at hh
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg s),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ R^3*(s+R/16) by positivity),
      congrArg (fun z => z*(R^3*s*f 1)) he,
      mul_le_mul_of_nonneg_left (show (A^3) i j ≤ f 4 by
        linarith only [hp 3,mul_neg_of_pos_of_neg hs h2]) (sq_nonneg s)]
  linarith only [hp 5,h5,congrArg (fun z => s*z) (hp 4),mul_nonneg (sq_nonneg s) h3]

end NLA.Statements.MF15
