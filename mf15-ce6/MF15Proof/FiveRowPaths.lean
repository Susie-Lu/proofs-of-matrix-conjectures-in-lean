import MF15Proof.FiveMoments

/-! Bound paths visiting all five other rows and exclude a fresh fifth-level dip. -/

namespace NLA.Statements.MF15
open Matrix Finset

lemma hamSquareScalar {R s E F G a b c x y w : ℝ}
    (hr : 0 < R) (_hs : 0 < s) (hs' : s ≤ 6/100*R)
    (hE : 0 ≤ E) (he : 8*E ≤ 3*R^2)
    (hF : 0 ≤ F) (hf : 16*F ≤ R^3) (hG : 0 ≤ G) (hg : 256*G ≤ R^4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbx : R^2/8*b ≤ x) (hxw : R^2/8*x ≤ w)
    (hd : w < s*y)
    (hstep : y-R*x+E*c-F*b+G*a ≤ 0 ∨ 0 ≤ w-R*y+E*x-F*c+G*b) : False := by
  have h1 : 2*(R*x) < y := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hxw,hd,mul_le_mul_of_nonneg_right hs' hy,mul_nonneg hr.le hy]
  rcases hstep with h|h
  · linarith only [h,h1,mul_nonneg hE hc,mul_nonneg hG ha,
      mul_le_mul_of_nonneg_right hf hb,mul_le_mul_of_nonneg_left hbx hr.le,mul_nonneg hr.le hx]
  linarith only [h,hd,mul_le_mul_of_nonneg_right hs' hy,mul_nonneg hF hc,
    mul_le_mul_of_nonneg_right he hx,mul_le_mul_of_nonneg_right hg hb,
    mul_le_mul_of_nonneg_left hbx (sq_nonneg R),mul_lt_mul_of_pos_left h1 hr,
    mul_nonneg hr.le hy]

theorem hamSquareDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j p : Fin 6) (hp : p = i ∨ p = j)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) (hdrop : (A^(m+6)) i j < s*(A^(m+5)) i j)
    (hs' : s ≤ 6/100*(l a+l b+l c+l d)) :
    let R := l a+l b+l c+l d
    (A^2) p p ≤ R^2/8 := by
  intro R
  let y := fun k => (A^k) i j
  let g := diff4 (l a) (l b) (l c) (l d) y
  have step (k) : 0 < g k → 0 < g (k+1) :=
    powerDiffStep8 ha hd hl i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu k
  have hsg : (g m ≤ 0 ∧ g (m+1) ≤ 0) ∨ (0 ≤ g (m+1) ∧ 0 ≤ g (m+2)) := by
    rcases le_or_gt (g (m+1)) 0 with h|h
    · exact .inl ⟨le_of_not_gt fun hh => h.not_gt (step m hh),h⟩
    exact .inr ⟨h.le,(step (m+1) h).le⟩
  simp only [g,diff4_apply] at hsg
  have h1 := hl a
  have h2 := hl b
  have h3 := hl c
  have h4 := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨he,hef⟩ := powerCubeCoeff h1 h2 h3 h4
  obtain ⟨hf,hg⟩ := sym_bounds _ _ _ _ h1 h2 h3 h4
  have non (n) : 0 ≤ y (m+n) := powers_nn ha _ _ _

  by_contra! hn
  have push (k) : R^2/8 * y (m+k) ≤ y (m+k+2) := by
    refine le_trans (mul_le_mul_of_nonneg_right hn.le (non k)) ?_
    unfold y
    rcases hp with hp|hp <;> subst p
    · rw [Nat.add_comm (m+k) 2,pow_add A 2 (m+k),Matrix.mul_apply]
      exact single_le_sum (f:=fun r => (A^2) i r*(A^(m+k)) r j)
        (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
    rw [pow_add A (m+k) 2,Matrix.mul_apply,mul_comm]
    exact single_le_sum (f:=fun r => (A^(m+k)) i r*(A^2) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ j)
  refine hamSquareScalar hr hs hs' (by unfold pairSum; positivity) he
    (by unfold cubicSum; positivity) hf (by positivity) hg
    (non 1) (non 2) (non 3) (non 4) (non 5)
    (push 2) (push 4) hdrop ?_
  exact hsg.imp And.right And.right

end NLA.Statements.MF15
namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma freshHamSquare {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    {i p : Fin 6} (hp : p = i ∨ p = W.j) {q : ℕ} (hq : 6 ≤ q) (hi : i ∈ W.N q) (h0 : i ∉ W.N (q-2))
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i)) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^2) p p ≤ R^2/8 := by
  let B := (univ.erase z).erase x
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hx]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (i) (hi : i ∈ B) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hd := hn d (by rw [ht]; simp)
  let R := W.l a+W.l b+W.l c+W.l d
  have hEq : ∑ i ∈ B, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
  unfold B at hEq
  rw [hEq] at hs ⊢
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm 6 m] at hi h0
  have hprev : 0 ≤ lev W.S W.l W.s (m+5) i W.j :=
    le_of_not_gt fun hn => h0 (W.inN.mpr hn)
  refine hamSquareDrop W.ha W.hd W.hl W.hs i W.j p hp a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz m ?_ hs
  linarith only [W.inN.mp hi,lev_pair W.hd W.hs (m+6) i W.j,
    congrArg (fun y => W.s*y) (lev_pair W.hd W.hs (m+5) i W.j),mul_nonneg (sq_nonneg W.s) hprev]

lemma hamSquare {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i : Fin 6} (hi : W.cutRow i) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^2) i i ≤ R^2/8 := by
  intro R
  have hh : W.SquareLow R := (W.duoAt hz hx hx').2.2.2.1
  have hr : 0 < R := (W.duoAt hz hx hx').1.pos
  change W.s ≤ 6/100*R at hs
  have twice {p q : ℕ} (hp : 3 ≤ p) (hq : p < q) (hi : i ∈ W.N p) (hj : i ∈ W.N q) :
      (W.A^2) i i ≤ R^2/8 := by
    linarith only [hh i p q hp hq hi hj,sq_nonneg R]
  rcases hi with he|⟨q,hq,hi⟩|⟨p,q,hp,hq,hi,hj⟩
  · subst i
    have fresh : ∃ q, 6 ≤ q ∧ W.v 8 ∈ W.N q ∧ W.v 8 ∉ W.N (q-2) := by
      by_cases h6 : W.v 8 ∈ W.N 6
      · exact ⟨6,le_rfl,h6,fun h4 => (W.inN.mp h4).not_ge (no_third W.ha W.hd W.hl W.hs
          (W.inN.mp h6) (W.neg 8 le_rfl) (by decide) 4 (by decide) (by decide))⟩
      exact ⟨8,by decide,W.v_in 8 le_rfl,h6⟩
    obtain ⟨q,hq,hn,h0⟩ := fresh
    exact W.freshHamSquare hz hx (Or.inr rfl) hq hn h0 hs
  · by_cases h0 : i ∈ W.N (q-2)
    · exact twice (by omega) (by omega) h0 hi
    exact W.freshHamSquare hz hx (Or.inl rfl) hq hi h0 hs
  exact twice hp hq hi hj

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset
variable (A : Matrix (Fin 6) (Fin 6) ℝ)

noncomputable def hamPath (i j e x : Fin 6) :=
  A i e*A e x*A x j + A i x*A x e*A e j

noncomputable def hamTrace (i j e x : Fin 6) :=
  A i i + A j j + A e e + A x x

noncomputable def hamH (i j e x : Fin 6) :=
  ((hamTrace A i j e x)^2 + A i i^2+A j j^2+A e e^2+A x x^2)/2

set_option maxHeartbeats 3000000 in
lemma hamUpperPoly (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x) :
    let S : Finset (Fin 6) := {i,j,e,x}
    let T := hamTrace A i j e x
    let B := A i j*A j i+lowTwo A S e e+lowTwo A S x x
    lowFour A S i j ≤ T*hamPath A i j e x+
      (B+T^2)*lowTwo A S i j+(lowThree A S e e+lowThree A S x x+T*B)*A i j := by
  dsimp only
  have hii0 := ha i i
  have hit0 := ha i j
  have hie0 := ha i e
  have hix0 := ha i x
  have hti0 := ha j i
  have htt0 := ha j j
  have hte0 := ha j e
  have htx0 := ha j x
  have hei0 := ha e i
  have het0 := ha e j
  have hee0 := ha e e
  have hex0 := ha e x
  have hxi0 := ha x i
  have hxt0 := ha x j
  have hxe0 := ha x e
  have hxx0 := ha x x
  simp [lowFour,lowThree,lowTwo,hamTrace,hamPath,hij,hie,hix,hje,hjx,hex]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
lemma hamFirstPoly (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (_hij : i ≠ j) (_hie : i ≠ e) (_hix : i ≠ x) (_hje : j ≠ e) (_hjx : j ≠ x) (hex : e ≠ x) :
    hamPath A i j e x ≤ lowThree A {e,x} i j := by
  have hii0 := ha i i
  have hit0 := ha i j
  have hie0 := ha i e
  have hix0 := ha i x
  have hti0 := ha j i
  have htt0 := ha j j
  have hte0 := ha j e
  have htx0 := ha j x
  have hei0 := ha e i
  have het0 := ha e j
  have hee0 := ha e e
  have hex0 := ha e x
  have hxi0 := ha x i
  have hxt0 := ha x j
  have hxe0 := ha x e
  have hxx0 := ha x x
  simp [lowThree,lowTwo,hamPath,hex]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
lemma hamLowerPoly (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (_hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x) :
    hamH A i j e x * hamPath A i j e x ≤
      lowTwo A {i} i i * hamPath A i j e x +
      lowTwo A {i,e,x} i e * lowThree A {j,e,x} e j +
      lowTwo A {i,e,x} i x * lowThree A {j,e,x} x j := by
  have hii0 := ha i i
  have hit0 := ha i j
  have hie0 := ha i e
  have hix0 := ha i x
  have hti0 := ha j i
  have htt0 := ha j j
  have hte0 := ha j e
  have htx0 := ha j x
  have hei0 := ha e i
  have het0 := ha e j
  have hee0 := ha e e
  have hex0 := ha e x
  have hxi0 := ha x i
  have hxt0 := ha x j
  have hxe0 := ha x e
  have hxx0 := ha x x
  simp [lowThree,lowTwo,hamH,hamTrace,hamPath,hie,hix,hje,hjx,hex]
  apply sub_nonneg.mp
  ring_nf
  positivity

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset
variable {A : Matrix (Fin 6) (Fin 6) ℝ}

lemma hamLower (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x) :
    hamPath A i j e x ≤ (A^3) i j ∧
    5*(hamTrace A i j e x)^2*hamPath A i j e x ≤ 8*(A^5) i j := by
  have hp := (hamFirstPoly A ha i j e x hij hie hix hje hjx hex).trans (lowThreeBound ha _ _ _)
  have hn : 0 ≤ hamPath A i j e x := add_nonneg
    (mul_nonneg (mul_nonneg (ha _ _) (ha _ _)) (ha _ _))
    (mul_nonneg (mul_nonneg (ha _ _) (ha _ _)) (ha _ _))
  refine ⟨hp,?_⟩
  have ht : 5*(hamTrace A i j e x)^2 ≤ 8*hamH A i j e x := by
    unfold hamH hamTrace
    linarith only [sq_nonneg (A i i-A j j),sq_nonneg (A i i-A e e),sq_nonneg (A i i-A x x),
      sq_nonneg (A j j-A e e),sq_nonneg (A j j-A x x),sq_nonneg (A e e-A x x)]
  have hw : hamH A i j e x*hamPath A i j e x ≤ (A^5) i j := by
    rw [show 5=2+3 from rfl,pow_add,Matrix.mul_apply]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({i,e,x} : Finset _))
      (fun _ _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)))
    rw [sum_insert (by simp [hie,hix] : i ∉ ({e,x} : Finset _)),sum_pair hex,← add_assoc]
    have step (r : Fin 6) :
        lowTwo A {i,e,x} i r*lowThree A {j,e,x} r j ≤ (A^2) i r*(A^3) r j :=
      (mul_comm _ _).le.trans ((mul_le_mul (lowThreeBound ha {j,e,x} r j) (lowTwoBound ha {i,e,x} i r).2
         (lowTwoBound ha _ _ _).1 (powers_nn ha _ _ _)).trans_eq (mul_comm _ _))
    exact (hamLowerPoly A ha i j e x hij hie hix hje hjx hex).trans
      (add_le_add (add_le_add (mul_le_mul (lowTwoBound ha _ _ _).2 hp hn (powers_nn ha _ _ _))
        (step e)) (step x))
  linarith only [mul_le_mul_of_nonneg_right ht hn,hw]

lemma hamUpper (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x)
    {R : ℝ} (hr : 0 < R) (hT : hamTrace A i j e x ≤ 24/100*R)
    (high : ∀ r ∉ ({i,j,e,x} : Finset _), R ≤ A r r)
    (hj2 : (A^2) j j ≤ R^2/8) (he2 : (A^2) e e ≤ R^2/8) (hx2 : (A^2) x x ≤ R^2/8)
    (he3 : (A^3) e e ≤ R^3/8) (hx3 : (A^3) x x ≤ R^3/8) :
    R*((A^4) i j-(hamTrace A i j e x*hamPath A i j e x+
      R^2/2*(A^2) i j+2/5*R^3*A i j)) ≤ (A^5) i j := by
  let S : Finset (Fin 6) := {i,j,e,x}
  let B := A i j*A j i+lowTwo A S e e+lowTwo A S x x
  let T := hamTrace A i j e x
  have ht : 0 ≤ T := add_nonneg (add_nonneg (add_nonneg (ha _ _) (ha _ _)) (ha _ _)) (ha _ _)
  have h1 : A i j*A j i ≤ (A^2) j j := by
    rw [sq,Matrix.mul_apply,mul_comm]
    exact single_le_sum (f:=fun r => A j r*A r j)
      (fun _ _ => mul_nonneg (ha _ _) (ha _ _)) (mem_univ i)
  have hb : B ≤ 3/8*R^2 := by
    unfold B
    linarith only [h1,hj2,he2,hx2,(lowTwoBound ha S e e).2,(lowTwoBound ha S x x).2]
  refine le_trans ?_ (insertHigh ha high i j)
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply sub_le_sub_left
  have hh := hamUpperPoly A ha i j e x hij hie hix hje hjx hex
  dsimp only at hh
  refine hh.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine mul_le_mul ?_ (lowTwoBound ha S i j).2 (lowTwoBound ha S i j).1 (by positivity)
    change B+T^2 ≤ R^2/2
    linarith only [hb,pow_le_pow_left₀ ht hT 2,sq_nonneg R]
  apply mul_le_mul_of_nonneg_right _ (ha _ _)
  change lowThree A S e e+lowThree A S x x+T*B ≤ _
  linarith only [he3,hx3,lowThreeBound ha S e e,lowThreeBound ha S x x,
    mul_le_mul_of_nonneg_left hb ht,mul_le_mul_of_nonneg_right hT (sq_nonneg R),pow_pos hr 3]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 1200000 in
lemma hamRecurrence {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (hd : IsNonnegDiagonalization A S l) (hs : 0 < s) (i j : Fin 6) (hij : i ≠ j)
    (z u a b c d : Fin 6) (_hu : u ∈ univ.erase z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : (univ.erase z).erase u = {a,b,c,d}) :
    let r := l z
    let x := l u
    let R := l a+l b+l c+l d
    let E := pairSum (l a) (l b) (l c) (l d)
    let F := cubicSum (l a) (l b) (l c) (l d)
    let G := l a*l b*l c*l d
    let Q := (r+s)*(x+s)
    let D := Q*(G+s*F+s^2*E+s^3*R+s^4)
    let P₂ := Q+(s+r+x)*R+E
    let e₃ := r*x*R+(r+x)*E+F
    let P₄ := s^2*P₂+s*e₃+(r*x*E+(r+x)*F+G)
    (-D)*lev S l s 0 i j = (A^5) i j-(s+r+x+R)*(A^4) i j+
      P₂*(A^3) i j-(s*P₂+e₃)*(A^2) i j+P₄*A i j := by
  intro r x R E F G Q D P₂ e₃ P₄
  let f := fun k => lev S l s k i j
  let w := fun k => S i k * S⁻¹ k j / (s+l k)
  have hf (m : ℕ) : f m = ∑ k ∈ univ, w k*l k^m := by
    rw [show f m = _ from spec_apply S (fun k => l k^m/(s+l k)) i j]
    refine sum_congr rfl fun k _ => ?_
    unfold w
    ring
  have hh := erase_drop (erase_drop (erase_drop (erase_drop (erase_drop (erase_drop hf z) u) a) b) c) d 0
  have hnil : (((((univ.erase z).erase u).erase a).erase b).erase c).erase d = ∅ := by
    rw [he]
    simp [hab,hac,had,hbc,hbd,hcd]
  rw [hnil,sum_empty] at hh
  change diff4 (l a) (l b) (l c) (l d) (dropTerm x (dropTerm r f)) 0 = 0 at hh
  rw [diff4_apply] at hh
  change dropTerm x (dropTerm r f) 4-R*dropTerm x (dropTerm r f) 3+
    E*dropTerm x (dropTerm r f) 2-F*dropTerm x (dropTerm r f) 1+
    G*dropTerm x (dropTerm r f) 0 = 0 at hh
  have h (k : ℕ) : f (k+1) = (A^k) i j-s*f k := by
    unfold f
    linarith only [lev_pair hd hs k i j]
  have h0 := h 0
  rw [pow_zero,Matrix.one_apply_ne hij,zero_sub] at h0
  simp only [dropTerm] at hh
  norm_num only [Nat.reduceAdd] at hh
  rw [show f 6 = _ from h 5,show f 5 = _ from h 4,show f 4 = _ from h 3,
    show f 3 = _ from h 2,show f 2 = _ from h 1,pow_one,show f 1 = _ from h0] at hh
  change -D*f 0 = _
  unfold D P₄ e₃ P₂ Q
  linarith only [hh]

end NLA.Statements.MF15

namespace NLA.Statements.MF15

set_option maxHeartbeats 900000 in
lemma hamCoeff {s r x R E F G : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hs' : s ≤ 6/100*R) (hr : 2*R ≤ r) (hx : R/4 ≤ x)
    (he : 8*E ≤ 3*R^2) (hf : 16*F ≤ R^3) (hg : 256*G ≤ R^4) :
    let Q := (r+s)*(x+s)
    let P₂ := Q+(s+r+x)*R+E
    let e₃ := r*x*R+(r+x)*E+F
    let P₄ := s^2*P₂+s*e₃+(r*x*E+(r+x)*F+G)
    R^2/2 ≤ Q ∧ P₂ ≤ 25/4*Q ∧ P₄ ≤ R^2*Q := by
  intro Q P₂ e₃ P₄
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hq : r*x ≤ Q := mul_le_mul (le_add_of_nonneg_right hs.le)
    (le_add_of_nonneg_right hs.le) hx0.le (by positivity)
  have hq0 : 0 < Q := (mul_pos hr0 hx0).trans_le hq
  have h1 : R^2/2 ≤ Q := by
    linarith only [mul_le_mul hr hx (by positivity) hr0.le,hq]
  have h2 : (s+r+x)*R ≤ 9/2*Q := by
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hx hr0.le,mul_le_mul_of_nonneg_right hr hx0.le,
      mul_le_mul_of_nonneg_right hr hs.le,mul_pos hx0 hs,sq_nonneg s,mul_pos hs hR]
  have h3 : (r+x)*R ≤ 9/2*Q := by linarith only [h2,mul_pos hs hR]
  have h4 : P₂ ≤ 25/4*Q := by unfold P₂; linarith only [h2,h1,he]
  have h5 : e₃ ≤ 3*R*Q := by
    unfold e₃
    linarith only [mul_le_mul_of_nonneg_right hq hR.le,mul_le_mul_of_nonneg_left he (add_pos hr0 hx0).le,
      mul_le_mul_of_nonneg_right h3 hR.le,hf,mul_le_mul_of_nonneg_right h1 hR.le,mul_pos hR hq0]
  refine ⟨h1,h4,?_⟩
  unfold P₄
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg s),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) hq0.le,
    mul_le_mul_of_nonneg_left h5 hs.le,mul_le_mul_of_nonneg_right hs' (mul_pos hR hq0).le,
    mul_le_mul_of_nonneg_left he (mul_pos hr0 hx0).le,mul_le_mul_of_nonneg_right hq (sq_nonneg R),
    mul_le_mul_of_nonneg_left hf (add_pos hr0 hx0).le,mul_le_mul_of_nonneg_right h3 (sq_nonneg R),
    hg,mul_le_mul_of_nonneg_right h1 (sq_nonneg R),mul_nonneg (sq_nonneg R) hq0.le]

lemma hamError {s R Q D f y₅ y₃ y₁ : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hs' : s ≤ 6/100*R) (hq : R^2/2 ≤ Q) (hd : s^3*R*Q ≤ D)
    (h5 : 0 ≤ y₅) (h3 : 0 ≤ y₃) (h1 : 0 ≤ y₁)
    (hf : -D*f ≤ y₅+25/4*Q*y₃+R^2*Q*y₁) :
    -(s^6)*f ≤ y₅/100+2/5*s^2*y₃+s^3*R*y₁ := by
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hQ : s^3 ≤ R*Q/100 := by
    linarith only [pow_le_pow_left₀ hs.le hs' 3,mul_le_mul_of_nonneg_left hq hR.le,pow_pos hR 3]
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hd
  apply le_of_mul_le_mul_left _ hd0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hf (pow_pos hs 6).le,
    mul_le_mul_of_nonneg_right hQ (show 0 ≤ s^3*y₅ by positivity),
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ s^5*Q*y₃ by positivity),
    show 0 ≤ s^5*R*Q*y₃ by positivity]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 900000 in
lemma hamPrice {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R : ℝ} (hR : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hs : W.s ≤ 6/100*R) (hr : 2*R ≤ W.l z)
    {i : Fin 6} (hi : i ≠ W.j) :
    99/100*(W.A^5) i W.j-W.s*(W.A^4) i W.j+3/5*W.s^2*(W.A^3) i W.j-
      W.s^3*(W.A^2) i W.j-W.s^3*R*W.A i W.j ≤ W.col8 5 i := by
  let B := (univ.erase z).erase u
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hu]; simp
  have hx : R/4 ≤ W.l u := by
    have hh : ∑ i ∈ B, W.l i ≤ ∑ _i ∈ B, W.l u := sum_le_sum fun i hi => hu' i (mem_erase.mp hi).2
    rw [sum_const,hc,nsmul_eq_mul] at hh
    norm_num at hh
    unfold B at hh
    linarith only [hR,hh]
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have he : W.l a+W.l b+W.l c+W.l d = R := by
    change ∑ i ∈ B, W.l i = R at hR
    rw [ht] at hR
    simpa [hab,hac,had,hbc,hbd,hcd,add_assoc] using hR
  have heq := hamRecurrence W.hd W.hs i W.j hi z u a b c d hu hab hac had hbc hbd hcd ht
  dsimp only at heq
  rw [he] at heq
  have h1 := W.hl a
  have h2 := W.hl b
  have h3 := W.hl c
  have h4 := W.hl d
  have h5 := W.hl z
  have h6 := W.hl u
  have hR0 : 0 < R := by rw [← he]; positivity
  have hE := (powerCubeCoeff h1 h2 h3 h4).1
  obtain ⟨hF,hG⟩ := sym_bounds _ _ _ _ h1 h2 h3 h4
  rw [he] at hE hF hG
  obtain ⟨hq,hp2,hp4⟩ := hamCoeff W.hs hR0 hs hr hx hE hF hG
  let Q := (W.l z+W.s)*(W.l u+W.s)
  let E := pairSum (W.l a) (W.l b) (W.l c) (W.l d)
  let F := cubicSum (W.l a) (W.l b) (W.l c) (W.l d)
  let G := W.l a*W.l b*W.l c*W.l d
  let D := Q*(G+W.s*F+W.s^2*E+W.s^3*R+W.s^4)
  have hs0 := W.hs
  have hq0 : 0 < Q := by unfold Q; positivity
  have he0 : 0 < E := by unfold E pairSum; positivity
  have hf0 : 0 < F := by unfold F cubicSum; positivity
  have hg0 : 0 < G := by unfold G; positivity
  have hd : W.s^3*R*Q ≤ D := by
    unfold D
    rw [mul_comm Q]
    apply mul_le_mul_of_nonneg_right _ hq0.le
    linarith only [hg0,mul_pos hs0 hf0,mul_pos (pow_pos hs0 2) he0,pow_pos hs0 4]
  have hn (k : ℕ) := powers_nn W.ha k i W.j
  have hl := W.ha i W.j
  have ha : -D*lev W.S W.l W.s 0 i W.j ≤ (W.A^5) i W.j+25/4*Q*(W.A^3) i W.j+R^2*Q*W.A i W.j := by
    rw [show -D*lev W.S W.l W.s 0 i W.j = _ from heq]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hp4 hl)
    refine le_trans (sub_le_self _ (mul_nonneg ?_ (hn 2))) ?_
    · unfold pairSum cubicSum
      positivity
    exact add_le_add (sub_le_self _ (mul_nonneg (by positivity) (hn 4)))
      (mul_le_mul_of_nonneg_right hp2 (hn 3))
  have he' := hamError W.hs hR0 hs hq hd (hn 5) (hn 3) hl ha
  have step (k : ℕ) : lev W.S W.l W.s (k+1) i W.j =
      (W.A^k) i W.j-W.s*lev W.S W.l W.s k i W.j := by
    linarith only [lev_pair W.hd W.hs k i W.j]
  unfold col8
  rw [step 5,show lev W.S W.l W.s 5 i W.j = _ from step 4,
    show lev W.S W.l W.s 4 i W.j = _ from step 3,
    show lev W.S W.l W.s 3 i W.j = _ from step 2,
    show lev W.S W.l W.s 2 i W.j = _ from step 1,
    show lev W.S W.l W.s 1 i W.j = _ from step 0,pow_one,pow_zero,Matrix.one_apply_ne hi]
  linarith only [he',mul_nonneg (pow_pos hs0 4).le hl]

lemma hamLarge {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (h : W.Spectral R (W.l z)) (hj : W.SquareBound R (W.l z))
    {v w i : Fin 6} (hvw : v ≠ w) (hvi : v ≠ i) (hwi : w ≠ i)
    (ht : 1-24/100*R ≤ W.A v v+W.A w w) : 2*R ≤ W.l z := by
  have hR := h.pos
  have hxt : R/4 ≤ W.l u := by
    have hh : ∑ i ∈ (univ.erase z).erase u, W.l i ≤ ∑ _i ∈ (univ.erase z).erase u, W.l u :=
      sum_le_sum fun i hi => hx i (mem_erase.mp hi).2
    rw [he,sum_const,card_erase_of_mem hu,card_erase_of_mem (mem_univ z),nsmul_eq_mul] at hh
    norm_num at hh
    linarith only [hh]
  have hn := W.norm
  rw [← add_sum_erase _ W.l (mem_univ z),← add_sum_erase _ W.l hu,he] at hn
  have hs : (W.A v v+W.A w w)^2 ≤ 2*(W.A^2).trace := by
    linarith only [W.triSquare v w i hvw hvi hwi,sq_nonneg (W.A v v-W.A w w),sq_nonneg (W.A i i),
      mul_nonneg (W.ha v w) (W.ha w v),mul_nonneg (W.ha w i) (W.ha i w),
      mul_nonneg (W.ha v i) (W.ha i v)]
  have hh : W.l z+W.l u+76/100*R ≤ W.A v v+W.A w w := by linarith only [ht,hn]
  have h0 : 0 ≤ W.l z-W.l u-76/100*R := by linarith only [hh,h.diag v,h.diag w]
  by_contra! hl
  have h1 : W.l z-W.l u-76/100*R ≤ 11/10*R := by linarith only [hl,hxt,hR]
  have h2 : 0 ≤ W.l z+W.l u+76/100*R := by linarith only [W.hl z,W.hl u,hR]
  unfold SquareBound at hj
  rw [← hn] at hj
  linarith only [pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ h2 hh 2,hs,hj,
    mul_le_mul_of_nonneg_right hxt hR.le,pow_pos hR 2]

lemma hamFinalScalar {R s P T a b c f g : ℝ} (hr : 0 < R) (hs : 0 < s)
    (hs' : s ≤ 6/100*R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hp : 0 ≤ P)
    (h1 : 2/5*R^4*a ≤ g) (h2 : 2/5*R^3*b ≤ g)
    (h3 : P ≤ c) (h5 : 5*T^2*P ≤ 8*g)
    (h4 : R*(f-(T*P+R^2/2*b+2/5*R^3*a)) ≤ g) :
    0 ≤ 99/100*g-s*f+3/5*s^2*c-s^3*b-s^3*R*a := by
  have ht : s*(T*P) ≤ 3/5*s^2*c+2/3*g := by
    linarith only [mul_nonneg (sq_nonneg (6*s-5*T)) hp,h5,
      mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]
  have hx : s*(R^2/2*b)+s^3*b ≤ 1/10*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg R) hb),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 3) hb,h2,hg]
  have hy : s*(2/5*R^3*a)+s^3*R*a ≤ 1/10*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' (show 0 ≤ R^3*a by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 3) (mul_nonneg hr.le ha),h1,hg]
  apply nonneg_of_mul_nonneg_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h4 hs.le,mul_le_mul_of_nonneg_right hs' hg,
    mul_le_mul_of_nonneg_right ht hr.le,mul_le_mul_of_nonneg_right hx hr.le,
    mul_le_mul_of_nonneg_right hy hr.le,mul_nonneg hr.le hg]

lemma hamFresh {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i e x : Fin 6} (hij : i ≠ W.j) (hie : i ≠ e) (hix : i ≠ x)
    (hje : W.j ≠ e) (hjx : W.j ≠ x) (hex : e ≠ x)
    (he : W.cutRow e) (hx : W.cutRow x)
    (h3 : i ∉ W.N 3) (h5 : i ∈ W.N 5) : False := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  let S : Finset (Fin 6) := {i,W.j,e,x}
  have h := (W.duoAt hz hy hy').1
  have hr : 0 < R := h.pos
  have hc : Sᶜ.card = 2 := by rw [card_compl]; simp [S,hij,hie,hix,hje,hjx,hex]
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hc
  have hi : i ∈ S := by simp [S]
  have hui : u ≠ i := by
    intro heq
    exact mem_compl.mp (show i ∈ Sᶜ by rw [hpair,← heq]; simp) hi
  have hvi : v ≠ i := by
    intro heq
    exact mem_compl.mp (show i ∈ Sᶜ by rw [hpair,← heq]; simp) hi
  have hd := W.fresh_lt (m:=3) h5 h3
  have hrow (r : Fin 6) (hm : r ∈ S) (hne : r ≠ i) : W.cutRow r := by
    simp only [S,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · contradiction
    · exact Or.inl rfl
    · exact he
    exact hx
  have ha (r : Fin 6) (hm : r ∉ ({u,v,i} : Finset _)) : W.cutRow r := by
    simp only [mem_insert,mem_singleton,not_or] at hm
    apply hrow r _ hm.2.2
    by_contra hn
    have ht := mem_compl.mpr hn
    rw [hpair] at ht
    simp [hm.1,hm.2.1] at ht
  obtain ⟨hu,hv,ht⟩ := W.deepCut hz hy hy' hs huv hui hvi hd.le ha
  have high (r : Fin 6) (hm : r ∉ S) : R ≤ W.A r r := by
    have hh := mem_compl.mpr hm
    rw [hpair,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact hu
    exact hv
  have hts : (∑ r ∈ S, W.A r r) ≤ 4*W.s := by
    have hh : (∑ r ∈ S, W.A r r) ≤ ∑ _r ∈ S, W.s := by
      refine sum_le_sum fun r hm => ?_
      by_cases hn : r = i
      · exact hn.symm ▸ hd.le
      exact (W.cutRowBound hz hy hy' hs (hrow r hm hn)).1.le
    simpa [S,hij,hie,hix,hje,hjx,hex] using hh
  have hsum := sum_add_sum_compl S fun r => W.A r r
  rw [hpair,sum_pair huv,W.tr] at hsum
  change 2/5*R^3 < W.crossTri i u v at ht
  have hs' : W.s ≤ 6/100*R := hs
  have hlarge := W.hamLarge hy hy' (rfl : ∑ i ∈ (univ.erase z).erase y, W.l i = R) h
    (W.duoAt hz hy hy').2.2.1 huv hui hvi (by linarith only [hts,hs',hsum])
  have hcost := W.hamPrice hy hy' rfl hs hlarge hij
  have hT : hamTrace W.A i W.j e x ≤ 24/100*R := by
    simp only [S,sum_insert (by simp [hij,hie,hix] : i ∉ ({W.j,e,x} : Finset _)),
      sum_insert (by simp [hje,hjx] : W.j ∉ ({e,x} : Finset _)),sum_pair hex] at hts
    unfold hamTrace
    linarith only [hts,hs']
  have h4 := hamUpper W.ha i W.j e x hij hie hix hje hjx hex hr hT high
    (W.hamSquare hz hy hy' hs (Or.inl rfl)) (W.hamSquare hz hy hy' hs he) (W.hamSquare hz hy hy' hs hx)
    (W.cutRowBound hz hy hy' hs he).2 (W.cutRowBound hz hy hy' hs hx).2
  obtain ⟨hP,hT5⟩ := hamLower W.ha i W.j e x hij hie hix hje hjx hex
  have hy1 : 2/5*R^4*W.A i W.j ≤ (W.A^5) i W.j := by
    have hh := W.crossFourth hr.le huv hu hv i
    have hb : 2/5*R^4 ≤ (W.A^4) i i := by linarith only [mul_lt_mul_of_pos_left ht hr,hh]
    rw [show 5=4+1 from rfl,pow_succ W.A 4,Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right hb (W.ha _ _)).trans
      (single_le_sum (f:=fun r => (W.A^4) i r*W.A r W.j)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ i))
  have hy2 : 2/5*R^3*(W.A^2) i W.j ≤ (W.A^5) i W.j := by
    have hb : W.crossTri i u v ≤ (W.A^3) i i := by
      refine le_trans ?_ (lowThreeBound W.ha {u,v} i i)
      simp only [crossTri,lowThree,lowTwo,sum_pair huv]
      linarith only [mul_nonneg (W.ha i u) (mul_nonneg (W.ha u u) (W.ha u i)),
        mul_nonneg (W.ha i v) (mul_nonneg (W.ha v v) (W.ha v i))]
    rw [show 5=3+2 from rfl,pow_add,Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right (ht.le.trans hb) (powers_nn W.ha _ _ _)).trans
      (single_le_sum (f:=fun r => (W.A^3) i r*(W.A^2) r W.j)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i))
  have hp : 0 ≤ hamPath W.A i W.j e x := add_nonneg
    (mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _))
    (mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _))
  exact (W.inN.mp h5).not_ge ((hamFinalScalar hr W.hs hs' (W.ha _ _) (powers_nn W.ha _ _ _)
    (powers_nn W.ha _ _ _) hp hy1 hy2 hP hT5 h4).trans hcost)

end NLA.Statements.MF15.Eight
