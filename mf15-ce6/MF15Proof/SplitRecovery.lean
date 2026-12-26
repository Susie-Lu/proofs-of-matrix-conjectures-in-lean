import MF15Proof.SecondVisit

/-! Move predecessor estimates through a split layer.
Use a small complement to force a singleton at level three. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma backwardBoost8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {a b c d z : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (hr : 0 < R) (hA : R/4 ≤ W.l a) (hB : R/4 ≤ W.l b) :
    (W.s*(R/2)+R^2/16)*(-W.col8 q r) ≤ W.col8 (q+2) r ∧
    (W.s*(3*R^2/16)+R^3/32)*(-W.col8 q r) ≤ W.col8 (q+3) r := by
  let X := -W.col8 q r
  let M := W.l a+W.l b
  let B := W.l a*W.l b
  have hs := W.hs
  have hx : 0 < X := neg_pos.mpr (W.inN.mp h2)
  have hm : 0 < M := add_pos (W.hl a) (W.hl b)
  have hb : 0 < B := mul_pos (W.hl _) (W.hl _)
  have h := W.backwardSecond8 hk h1 h2 hz hab hac had hbc hbd hcd hza hzb hzc hzd
  have h3 : W.s*X ≤ W.col8 (q+1) r := by
    unfold X col8
    linarith only [lev_pair W.hd hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h4 : M*W.col8 (q+1) r+B*X ≤ W.col8 (q+2) r := by
    have he := h (q+1) (by omega)
    unfold dropTerm at he
    unfold M B X col8
    linarith! only [he]
  have h5 : M*W.col8 (q+2) r-B*W.col8 (q+1) r ≤ W.col8 (q+3) r := by
    have he := h (q+2) (by omega)
    unfold dropTerm at he
    unfold M B col8
    linarith! only [he]
  have hsum : R/2 ≤ W.l a+W.l b := by linarith only [hA,hB]
  have hB' : R^2/16 ≤ B := by
    unfold B
    linarith only [
      mul_le_mul hA hB (by positivity) (W.hl a).le]
  have hMB : R^3/32 ≤ M*B := by
    linarith only [mul_le_mul (show R/2 ≤ M from hsum) hB' (by positivity) hm.le]
  have hl : 3*R^2/16 ≤ M^2-B := by
    unfold M B
    linarith only [sq_nonneg (W.l a-W.l b),pow_le_pow_left₀ (by positivity) hsum 2]
  change R/2 ≤ M at hsum
  change (W.s*(R/2)+R^2/16)*X ≤ _ ∧ (W.s*(3*R^2/16)+R^3/32)*X ≤ _
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hsum (mul_pos hs hx).le,
      mul_le_mul_of_nonneg_left h3 hm.le,h4,mul_le_mul_of_nonneg_right hB' hx.le]
  · linarith only [mul_le_mul_of_nonneg_left h4 hm.le,h5,mul_le_mul_of_nonneg_right hMB hx.le,
      mul_le_mul_of_nonneg_right hl (mul_pos hs hx).le,
      mul_le_mul_of_nonneg_left h3 ((by positivity : 0 ≤ 3*R^2/16).trans hl)]

lemma backwardStrong8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) :
    (W.s*(R/2)+R^2/16)*(-W.col8 q r) ≤ W.col8 (q+2) r ∧
    (W.s*(3*R^2/16)+R^3/32)*(-W.col8 q r) ≤ W.col8 (q+3) r := by
  let T := (univ.erase z).erase y
  have hc : T.card=4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,ha,ham⟩ := exists_max_image T W.l (card_pos.mp (by omega))
  obtain ⟨b,c,d,hbc,hbd,hcd,ht⟩ := card_eq_three.mp
    (show (T.erase a).card = 3 by rw [card_erase_of_mem ha,hc])
  have hn (x) (hx : x ∈ T) : z ≠ x ∧ y ≠ x :=
    ⟨(mem_erase.mp (mem_erase.mp hx).2).1.symm,(mem_erase.mp hx).1.symm⟩
  have hb := mem_erase.mp (show b ∈ T.erase a by rw [ht]; simp)
  have hc' := mem_erase.mp (show c ∈ T.erase a by rw [ht]; simp)
  have hd := mem_erase.mp (show d ∈ T.erase a by rw [ht]; simp)
  have he : R = W.l a+W.l b+W.l c+W.l d := by
    change R = ∑ i ∈ T, W.l i at hR
    rw [hR,← insert_erase ha,ht]
    simp [hb.1.symm,hc'.1.symm,hd.1.symm,hbc,hbd,hcd,add_assoc]
  have hm : R/4 ≤ W.l a := by linarith only [he,ham b hb.2,ham c hc'.2,ham d hd.2]
  exact W.backwardBoost8 hk h1 h2 hz (hn a ha).2 (hn b hb.2).2 (hn c hc'.2).2
    hb.1.symm hc'.1.symm hbc (mem_erase.mp hy).1.symm (hn a ha).1 (hn b hb.2).1 (hn c hc'.2).1
    (show 0 < R by rw [he]; exact add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _))
    (hm.trans (hy' a (mem_erase.mp ha).2)) hm
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
lemma backwardDebit8 {p q L : ℕ} (hqp : q ≤ p) (hpq : p ≤ q+L)
    {x z : Fin 6} (hxz : x ≠ z) (hn : W.N p = {x,z})
    {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ r ∈ W.N q, C*(-W.col8 q r) ≤ W.col8 (q+L) r)
    {i : Fin 6} (hi : i ∈ W.N (p+L)) :
    C*(-W.col8 p i) < (W.A^L) i x*(-W.col8 p x)+(W.A^L) i z*(-W.col8 p z) := by
  let d := p-q
  let m := L-d
  have e1 : q+d=p := by unfold d; omega
  have e2 : d+m=L := by unfold m d; omega
  have hpos (r : Fin 6) : 0 ≤ W.col8 (q+L) r + C*W.col8 q r -
      ((W.A^m) r x*W.col8 p x+(W.A^m) r z*W.col8 p z) := by
    by_cases hr : r ∈ W.N q
    · have h1 : W.col8 p x < 0 := W.inN.mp (by rw [hn]; simp)
      have h2 : W.col8 p z < 0 := W.inN.mp (by rw [hn]; simp)
      linarith only [hg r hr,mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha m r x) h1.le,
        mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha m r z) h2.le]
    have ht : (∑ t ∈ ({x,z} : Finset (Fin 6)), (W.A^m) r t * W.col8 p t) ≤
        ∑ t, (W.A^m) r t * W.col8 p t := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ ht =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => ht ?_)
      rw [← hn]
      exact W.inN.mpr h
    rw [sum_pair hxz,W.mixSum,show p+m=q+L by omega] at ht
    exact sub_nonneg.mpr (ht.trans (le_add_of_nonneg_right
      (mul_nonneg hc (le_of_not_gt fun h => hr (W.inN.mpr h)))))
  have ht := sum_nonneg (s:=univ) fun r _ => mul_nonneg (powers_nn W.ha d i r) (hpos r)
  simp only [mul_sub,mul_add,← mul_assoc] at ht
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,W.mixSum,← sum_mul,← sum_mul,
    ← Matrix.mul_apply,← Matrix.mul_apply,← pow_add,e2,show q+L+d=p+L by omega] at ht
  have heq : ∑ r, (W.A^d) i r * C * W.col8 q r = C * W.col8 p i := by
    conv => rhs; rw [← e1,← W.mixSum q d i,mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [heq] at ht
  have hneg : W.col8 (p+L) i < 0 := W.inN.mp hi
  linarith only [ht,hneg]

lemma backwardSplitCost8 {s R a b c d X Z : ℝ}
    (hs : 0 < s) (hr : 0 < R) (hb : 0 ≤ b) (hX : 0 < X) (hZ : 0 < Z)
    (ha : a ≤ s*(R/6)) (hd : d ≤ s*(R^2/12)) (hbc : 2*(b*c) ≤ s*(R/2)^4)
    (h1 : (s*(R/2)+R^2/16)*X < a*X + b*Z)
    (h2 : (s*(3*R^2/16)+R^3/32)*Z < c*X + d*Z) : False := by
  have h3 : (s*R/3+R^2/16)*X < b*Z := by linarith only [h1,mul_le_mul_of_nonneg_right ha hX.le]
  have h4 : (5*s*R^2/48+R^3/32)*Z < c*X := by linarith only [h2,mul_le_mul_of_nonneg_right hd hZ.le]
  have h5 := mul_lt_mul_of_pos_left h3 (show 0 < 5*s*R^2/48+R^3/32 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h4.le hb
  have h7 : s*R^4/32*X < b*c*X := by
    linarith only [h5,h6,mul_nonneg (sq_nonneg (160*s-33*R)) (show 0 ≤ R^3*X by positivity),
      show 0 < R^5*X by positivity]
  linarith only [h7,mul_le_mul_of_nonneg_right hbc hX.le]

lemma backwardSplit8 {p q : ℕ} (hp : 4 ≤ p) (hqp : q ≤ p) (hpq : p ≤ q+2)
    {x z : Fin 6} (hxz : x ≠ z) (hn : W.N p = {x,z})
    (hx : x ∈ W.N (p+2)) (hz : z ∈ W.N (p+3)) :
    ∃ r ∈ W.N q, ∀ t < q, r ∉ W.N t := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨v,hv,hv'⟩ := exists_max_image (univ.erase u) W.l (card_pos.mp (by simp))
  let R := ∑ a ∈ (univ.erase u).erase v,W.l a
  have hem (a) := hu a (mem_univ a)
  have h : W.Spectral R (W.l u) := (W.duoAt hem hv hv').1
  have hr := h.pos
  have hs := W.hs
  have hx' : x ∈ W.N p := by rw [hn]; simp
  have hz' : z ∈ W.N p := by rw [hn]; simp
  by_contra! he
  have hg (r) (hrr : r ∈ W.N q) :
      (W.s*(R/2)+R^2/16)*(-W.col8 q r) ≤ W.col8 (q+2) r ∧
      (W.s*(3*R^2/16)+R^3/32)*(-W.col8 q r) ≤ W.col8 (q+3) r := by
    obtain ⟨t,ht,ht'⟩ := he r hrr
    exact W.backwardStrong8 ht ht' hrr hem hv hv' rfl
  have h1 := W.backwardDebit8 hqp hpq hxz hn (C:=W.s*(R/2)+R^2/16) (by positivity)
    (fun r hr => (hg r hr).1) hx
  have h2 := W.backwardDebit8 hqp (by omega : p ≤ q+3) hxz hn
    (C:=W.s*(3*R^2/16)+R^3/32) (by positivity) (fun r hr => (hg r hr).2) hz
  obtain ⟨m,rfl⟩ : ∃ m, p=m+3 := ⟨p-3,by omega⟩
  have hm : 1 ≤ m := by omega
  have hsq := (W.mixLoop h hm hx' (by omega : m+3 < m+3+2) hx).1
  have hcu := (W.mixLoop h hm hz' (by omega : m+3 < m+3+3) hz).2
  have hf := W.dipLongLoops8 hem hv hv' (R:=R) rfl hm hx' hx (k:=5) (Or.inr rfl)
  have hw := single_le_sum (f:=fun r => (W.A^2) x r*(W.A^3) r x)
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ z)
  rw [← Matrix.mul_apply,← pow_add] at hw
  exact backwardSplitCost8 hs hr (powers_nn W.ha _ _ _) (neg_pos.mpr (W.inN.mp hx'))
    (neg_pos.mpr (W.inN.mp hz')) hsq hcu (by exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans hf) h1 h2

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma twiceEarly8 {W : Eight} {x : Fin 6} (h : W.TwiceFrom8 x) {k : ℕ} (hk : k ≤ 2) :
    x ∉ W.N k := by
  obtain ⟨m,n,hm,hmn,_,hx,hy⟩ := h
  intro hn
  have := twiceOnly8 hmn hx hy hn
  omega

namespace CommonPlace8
variable {W : Eight} {p j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 p j z y R)
include D
lemma thin : ∃ t ∈ W.suffix 5, ¬ W.TwiceFrom8 t ∧ t ∉ W.N 3 ∧ t ∉ W.N 4 := by
  obtain ⟨t,ht,h1,h2,h3,_⟩ := W.thinSuffix8 D.hz D.hy D.hy' D.hR D.two D.three D.P D.hp D.card
  exact ⟨t,ht,h1,h2,h3⟩

lemma fullB {x y' : Fin 6} (hx : x ∈ W.suffix 5) (hy : y' ∈ W.suffix 5)
    (hne : x ≠ y') (htx : W.TwiceFrom8 x) (hty : W.TwiceFrom8 y') :
    ∃ t, W.suffix 5 = {x,y',t} ∧ t ∉ W.N 3 ∧ t ∉ W.N 4 ∧ ¬ W.TwiceFrom8 t := by
  obtain ⟨t,ht,hn,h3,h4⟩ := D.thin
  have hxt : x ≠ t := by rintro rfl;exact hn htx
  have hyt : y' ≠ t := by rintro rfl;exact hn hty
  refine ⟨t,Eq.symm (eq_of_subset_of_card_le (insert_subset hx
    (insert_subset hy (singleton_subset_iff.mpr ht))) ?_),h3,h4,hn⟩
  simp [D.card,hne,hxt,hyt]

lemma fullOut {w : Fin 6} (hw : w ∉ W.suffix 5) (ha : W.v 2 ≠ w) (hb : W.v 3 ≠ w)
    {r : Fin 6} (hr : r ∉ W.suffix 5) :
    r=W.v 2 ∨ r=W.v 3 ∨ r=w := by
  have h := mem_compl.mpr hr
  rwa [D.triple hw ha hb,mem_insert,mem_insert,mem_singleton] at h

end CommonPlace8
namespace CommonPlace8
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 5 j z y R)
include D
lemma out4 : W.v 4 ∉ W.suffix 5 := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact D.four rfl k hl hu (he ▸ W.v_in k hu)

lemma ne24 : W.v 2 ≠ W.v 4 := fun e => D.two 4 (by decide) (by decide) (e.symm ▸ W.v_in 4 (by decide))

lemma outside {r : Fin 6} (hr : r ∉ W.suffix 5) :
    r=W.v 2 ∨ r=W.v 3 ∨ r=W.v 4 :=
  D.fullOut D.out4 D.ne24 (W.different 3 (by decide)).symm hr

lemma fifthIn : W.N 5 ⊆ W.suffix 5 := by
  intro r hr
  by_contra h
  rcases D.outside h with rfl|rfl|rfl
  · exact D.two 5 (by decide) (by decide) hr
  · exact D.three 5 (by decide) (by decide) hr
  exact W.near (W.v_in 4 (by decide)) hr

lemma fifthLater {r : Fin 6} (hr : r ∈ W.N 5) :
    r=W.v 7 ∨ r=W.v 8 := by
  obtain ⟨k,hk,he⟩ := mem_image.mp (D.fifthIn hr)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have e6 : k ≠ 6 := by rintro rfl; exact W.near hr (he ▸ W.v_in 6 (by decide))
  rcases (show k=5 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl
  · have hj := D.P.lt
    have hu' := D.P.hi
    have hj6 : j ≠ 6 := by rintro rfl; exact W.near (W.v_in 5 (by decide)) D.returnAt
    have he' := he.symm.trans D.P.eq.symm
    rcases (show j=7 ∨ j=8 by omega) with rfl|rfl
    · exact .inl he'
    exact .inr he'
  · exact .inl he.symm
  exact .inr he.symm
end CommonPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
def Omit8 (W : Eight) (R : ℝ) (x : Fin 6) : Prop :=
  W.Low8 R x ∧ ∀ m ≤ 2, x ∉ W.N m

lemma Ready8.omitEarly {W : Eight} {R : ℝ} {q : ℕ} {r : Fin 6} (h : W.Ready8 R q r) (hq : 3 ≤ q) :
    W.Omit8 R r := ⟨h.2.1,fun m hm => h.1 m (by omega)⟩

namespace CommonPlace8
variable {W : Eight} {p j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 p j z y R)
include D
lemma omitTwice {x : Fin 6} (ht : W.TwiceFrom8 x) : W.Omit8 R x :=
  ⟨W.twiceLow8 D.spec (D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').2.2.2.1) ht,
   fun _ hm => twiceEarly8 ht hm⟩

lemma highTriple {i l k : Fin 6} (hil : i ≠ l) (hik : i ≠ k) (hlk : l ≠ k)
    (hi : W.Omit8 R i) (hl : W.Omit8 R l) (hk : W.Omit8 R k)
    {w : Fin 6} (hw : w ∈ W.N 3) :
    W.A w w+W.A (W.v 2) (W.v 2) < 1-0.48*R := by
  by_contra! hm
  let Q := ({i,l,k} : Finset _)ᶜ
  have hc : Q.card=3 := by unfold Q; rw [card_compl,Fintype.card_fin]; simp [hil,hik,hlk]
  have hlow (x) (hx : x ∉ Q) : W.Omit8 R x := by
    simp only [Q,mem_compl,not_not,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hN (m) (hm : m ≤ 2) : W.N m ⊆ Q := by
    intro x hx
    by_contra h
    exact (hlow x h).2 m hm hx
  have hw' : w ∈ Q := by
    by_contra hh
    have hd := D.spec
    have hb : 0.77*R ≤ W.A w w := by linarith only [hm,hd.small,hd.diag (W.v 2)]
    linarith only [(hlow w hh).1.2,powers_nn W.ha 3 w w,mul_le_mul_of_nonneg_left hb (sq_nonneg R),
      pow_pos hd.pos 3]
  have hwa : w ≠ W.v 2 := fun e => D.two 3 (by decide) (by decide) (e ▸ hw)
  have ha : W.v 2 ∈ Q.erase w := mem_erase.mpr ⟨hwa.symm,hN 2 le_rfl (W.v_in 2 (by decide))⟩
  obtain ⟨a,he⟩ := card_eq_one.mp (show ((Q.erase w).erase (W.v 2)).card=1 by
    rw [card_erase_of_mem ha,card_erase_of_mem hw',hc])
  have hA := mem_erase.mp (show a ∈ (Q.erase w).erase (W.v 2) by rw [he];simp)
  have heq : Q = {w,W.v 2,a} := by
    calc
      Q = insert w (Q.erase w) := (insert_erase hw').symm
      _ = _ := by rw [← insert_erase ha,he]
  obtain ⟨hE,hF,hG⟩ := W.towerDet8 hwa (mem_erase.mp hA.2).1.symm hA.1.symm
    D.hz D.hy D.hy' D.hR hm (fun x hx => (hlow x (by rw [heq]; exact mem_compl.mp hx)).1)
  exact W.blockSign8 hwa (mem_erase.mp hA.2).1.symm hA.1.symm hE.le hF hG
    (by rw [← heq]; exact hN) hw

lemma afterReady {b : Fin 6} (hb : W.N 3 = {b}) (h : W.Ready8 R 3 b)
    {i : Fin 6} {k : ℕ} (hk : 4 ≤ k) (hi : i ∈ W.N k) : 4*W.A i i < R := by
  have hc : W.Corrected (R^2/16) 2 := by
    intro r
    by_cases hr : r ∈ W.N 3
    · rw [hb,mem_singleton] at hr
      subst r
      change 0 ≤ W.s*W.col8 3 b + R^2/16*(W.A^(3-1)) b W.j
      linarith only [h.2.2.2]
    exact add_nonneg (mul_nonneg W.hs.le (le_of_not_gt fun hn => hr (W.inN.mpr hn)))
      (mul_nonneg (by positivity) (powers_nn W.ha _ _ _))
  have he := W.correctedLight hc (by positivity) (show 2 ≤ k-2 by omega)
    (i:=i) (by rw [Nat.sub_add_cancel (by omega : 2 ≤ k)];exact hi)
  by_contra! hn
  linarith only [he,pow_le_pow_left₀ D.spec.pos.le hn 2]
end CommonPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure DimFrame8 (W : Eight) (B : Finset (Fin 6)) (z y : Fin 6) (R : ℝ) : Prop where
  card : B.card = 3
  mass : (∑ i ∈ B, W.A i i) ≤ 0.31*R
  omitRow : ∀ i ∈ B, W.Omit8 R i
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i

namespace DimFrame8
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.DimFrame8 B z y R)
noncomputable def c (_ : W.DimFrame8 B z y R) := R-∑ i ∈ B,W.A i i
noncomputable def γ (D : W.DimFrame8 B z y R) := W.l y+D.c
include D

lemma spec : W.Spectral R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').1

lemma norm : W.l z+W.l y+R=1 := by
  linarith only [D.hR,add_sum_erase univ W.l (mem_univ z), W.norm,add_sum_erase _ W.l D.hy]
lemma secondRoot : R/4 ≤ W.l y := by linarith only [D.spec.small,D.norm]
lemma light : 0.69*R ≤ D.c := by unfold c; linarith only [D.mass]
lemma large : 0.94*R ≤ D.γ := by unfold γ; linarith only [D.light,D.secondRoot]
lemma pos : 0 < D.γ := by linarith only [D.large,D.spec.pos]

lemma early {m : ℕ} (hm : m < 3) : W.N m ⊆ Bᶜ := by
  intro i hi
  refine mem_compl.mpr fun hb => ?_
  exact (D.omitRow i hb).2 m (by omega) hi

lemma complete {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ B) (hu : u ∉ B) :
    ∃ a, w ≠ a ∧ u ≠ a ∧ (B)ᶜ = {w,u,a} := by
  have hc : (B)ᶜ.card=3 := by rw [card_compl,D.card];decide
  have h : ¬ (B)ᶜ ⊆ {w,u} := by
    intro h
    have h' := card_le_card h
    rw [hc,card_pair hwu] at h'
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h
  simp only [mem_insert,mem_singleton,not_or] at ha'
  change a ≠ w ∧ a ≠ u at ha'
  refine ⟨a,ha'.1.symm,ha'.2.symm,?_⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hw)
    (insert_subset (mem_compl.mpr hu) (singleton_subset_iff.mpr ha))) ?_
  simp [hc,hwu,ha'.1.symm,ha'.2.symm]

lemma trace {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) :
    W.A w w+W.A u u+W.A a a = W.l z+D.γ := by
  have h := sum_add_sum_compl (B) (fun i => W.A i i)
  rw [hq,W.tr,sum_insert (show w ∉ ({u,a} : Finset _) by simp [hwu,hwa]),sum_pair hua] at h
  unfold γ c
  linarith only [h,D.norm]

lemma pair {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ B) (hu : u ∉ B) :
    D.γ ≤ W.A w w+W.A u u := by
  obtain ⟨a,hwa,hua,hq⟩ := D.complete hwu hw hu
  linarith only [D.trace hwu hwa hua hq,D.spec.diag a]

lemma coeff {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*D.γ ≤ E ∧ W.l z*R^2/15 < F ∧ F < (D.c+0.1*R)*E ∧
      R^3/16 < D.γ*E-F := by
  refine W.dimDet8 hwu hwa hua D.hz D.hy D.hy' D.hR D.light ?_ ?_
  · rw [D.trace hwu hwa hua hq,γ,add_assoc]
  intro i hi
  exact (D.omitRow i (by rwa [← hq,compl_compl] at hi)).1

lemma support {w u a : Fin 6} (hq : (B)ᶜ = {w,u,a}) (m : ℕ) (hm : m ≤ 2) :
    W.N m ⊆ {w,u,a} := hq ▸ D.early (by omega : m < 3)
end DimFrame8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.DimFrame8
open Finset Matrix
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.DimFrame8 B z y R)
include D
lemma gain {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) (hw : w ∈ W.N 1) :
    0 < W.col8 3 w ∧ (D.γ ≤ W.A w w → D.γ*(W.s*(-W.col8 1 w)) ≤ W.col8 3 w) := by
  obtain ⟨he,hf,_,_⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  obtain ⟨h1,h2⟩ := W.satGain8 hwu hwa hua hr D.pos (D.trace hwu hwa hua hq) he
    (lt_trans (by positivity) hf) (W.col8 1) W.hs (W.inN.mp hw)
    (W.blockPos8 (D.support hq 0 (by decide)))
  have h3 := W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl) w
  exact ⟨h1.trans_le h3,fun hh => (h2 hh).trans h3⟩

lemma noOne {w : Fin 6} (hw : w ∈ W.N 1) : w ∉ W.N 3 := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hw (e.symm ▸ hu)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he (mem_compl.mp (D.early (by decide : 1 < 3) hw))
    (mem_compl.mp (D.early (by decide : 2 < 3) hu))
  exact fun hn => (W.inN.mp hn).not_ge (D.gain he hwa hua hq hw).1.le

lemma outside {w : Fin 6} (hw : w ∈ W.N 3) (hb : w ∉ B) :
    W.A w w < W.s*(D.c+0.1*R)/(W.s+(D.c+0.1*R)) ∧
      -W.col8 3 w ≤ (W.s*(D.c+0.1*R)/(W.s+(D.c+0.1*R))-W.A w w)*((W.A^2) w W.j) := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hu (e ▸ hw)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he hb (mem_compl.mp (D.early (by decide : 2 < 3) hu))
  obtain ⟨hE,hF,hh,_⟩ := D.coeff he hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  exact W.satOutside8 he hwa hua (by linarith only [D.light,hR])
    ((mul_pos hr D.pos).trans_le hE) (lt_trans (by positivity) hF) hh (D.support hq) hw
end NLA.Statements.MF15.Eight.DimFrame8

namespace NLA.Statements.MF15.Eight.DimFrame8
open Finset Matrix
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.DimFrame8 B z y R)
include D

lemma cube {i : Fin 6} (hi : i ∈ B) : (W.A^3) i i ≤ R^3/16 := by
  have hs := (D.omitRow i hi).1.2
  linarith only [hs,mul_nonneg (sq_nonneg R) (W.ha i i)]

lemma keep {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) {i : Fin 6} (hib : i ∈ B)
    (h3 : W.N 3 ⊆ insert i {w,u,a}) (h1 : W.N 1 = {w}) (hb : W.A w w ≤ W.s) :
    0 ≤ W.col8 4 w := by
  let Q : Finset _ := {w,u,a}
  let C := W.blockAct8 Q
  let V := -W.col8 1 w
  have hx : 0 < V := neg_pos.mpr (W.inN.mp (by simp [h1]))
  obtain ⟨he,hf,_,hm⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hr' := D.spec.pos
  have hρ : 0.94*R ≤ 2*W.l z := by
    linarith only [D.trace hwu hwa hua hq,D.spec.diag w,D.spec.diag u,D.spec.diag a,D.large,hr']
  have hg : R^3/16*V ≤ C (C (C (W.col8 1))) w :=
    W.wideFourth8 hwu hwa hua hr' hρ (by linarith only [D.large,hr']) (D.trace hwu hwa hua hq)
      (D.spec.diag u) (D.spec.diag a) ((mul_pos hr D.pos).trans_le he) hf.le hm.le
      (W.col8 1) W.hs hb (W.blockPos8 (D.support hq 0 (by decide)))
  have hl : R^3/16*V ≤ C (W.col8 3) w :=
    hg.trans (W.satMono8 (W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl)) w)
  have hcost : W.A w i*(-W.col8 3 i) ≤ R^3/16*V := by
    have hp : (W.A^2) i w*W.A w i ≤ (W.A^3) i i := by
      rw [pow_succ,Matrix.mul_apply]
      exact single_le_sum (f:=fun j => (W.A^2) i j*W.A j i)
        (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ _)
    have hu : -W.col8 3 i ≤ (W.A^2) i w*V := W.freshOne (k:=2) h1 i
    have hh : (W.A^2) i w*W.A w i ≤ R^3/16 := hp.trans (D.cube hib)
    linarith only [mul_le_mul_of_nonneg_left hu (W.ha w i),mul_le_mul_of_nonneg_right hh hx.le]
  have hi : i ∉ Q := by unfold Q; rw [← hq,notMem_compl]; exact hib
  have hh := W.blockStep8 h3 w
  unfold blockAct8 at hh
  rw [sum_insert hi] at hh
  change W.A w i*W.col8 3 i+C (W.col8 3) w ≤ W.col8 4 w at hh
  linarith only [hh,hl,hcost]

lemma start (hb : W.v 3 ∉ B) :
    W.N 1 = {W.v 1} ∧ W.N 2 = {W.v 2} ∧ Bᶜ = {W.v 1,W.v 2,W.v 3} := by
  have h1 := W.v_in 1 (by decide)
  have h2 := W.v_in 2 (by decide)
  have h3 := W.v_in 3 (by decide)
  have h12 := (W.different 1 (by decide)).symm
  have h13 : W.v 1 ≠ W.v 3 := fun e => D.noOne h1 (e.symm ▸ h3)
  have h23 := (W.different 2 (by decide)).symm
  have hc : Bᶜ = {W.v 1,W.v 2,W.v 3} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (D.early (by decide) h1)
      (insert_subset (D.early (by decide) h2) (singleton_subset_iff.mpr (mem_compl.mpr hb)))) ?_
    rw [card_compl,D.card]
    simp [h12,h13,h23]
  refine ⟨?_,?_,hc⟩
  · ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ h1⟩
    have h := D.early (by decide) hr
    rw [hc,mem_insert,mem_insert,mem_singleton] at h
    exact h.resolve_right (fun h => h.elim (fun e => W.near hr (e.symm ▸ h2))
      (fun e => D.noOne hr (e.symm ▸ h3)))
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ h2⟩
  have h := D.early (by decide) hr
  rw [hc,mem_insert,mem_insert,mem_singleton] at h
  exact (h.resolve_left (fun e => W.near h1 (e ▸ hr))).resolve_right (fun e => W.near hr (e.symm ▸ h3))

lemma noFourth (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1) : W.v 1 ∉ W.N 4 := by
  intro h4
  obtain ⟨h1,h2,hq⟩ := D.start hb
  have he : W.v 1 ≠ W.v 3 := fun e => D.noOne (W.v_in 1 (by decide)) (e.symm ▸ W.v_in 3 (by decide))
  have hf := W.fresh_lt (m:=2) h4 (by simp [h2,(W.different 1 (by decide)).symm])
  obtain ⟨i,hib,hs⟩ : ∃ i ∈ B, W.N 3 ∩ B ⊆ {i} := by
    by_cases h : (W.N 3 ∩ B).Nonempty
    · obtain ⟨i,he⟩ := card_eq_one.mp (show (W.N 3 ∩ B).card=1 by have := card_pos.mpr h;omega)
      exact ⟨i,(mem_inter.mp (show i ∈ W.N 3 ∩ B by simp [he])).2,he.subset⟩
    obtain ⟨i,hi⟩ := card_pos.mp (by rw [D.card];decide : 0 < B.card)
    exact ⟨i,hi,fun x hx => (h ⟨x,hx⟩).elim⟩
  refine (W.inN.mp h4).not_ge (D.keep (W.different 1 (by decide)).symm he
    (W.different 2 (by decide)).symm hq hib ?_ h1 hf.le)
  intro x hx
  rw [← hq,mem_insert]
  by_cases h : x ∈ B
  · exact .inl (mem_singleton.mp (hs (mem_inter.mpr ⟨hx,h⟩)))
  exact .inr (mem_compl.mpr h)

lemma within (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1)
    (two : W.v 2 ∉ W.N 4) : W.N 4 ⊆ B := by
  intro i hi'
  by_contra hh
  have hm := mem_compl.mpr hh
  rw [(D.start hb).2.2,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact D.noFourth hb hi hi'
  · exact two hi'
  exact W.near (W.v_in 3 (by decide)) hi'

lemma close (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1)
    (two : W.v 2 ∉ W.N 4)
    (hret : ∀ r ∈ W.N 4 ∩ B, ∃ q, 4 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h := D.spec
  have hr := h.pos
  obtain ⟨h1,h2,hq⟩ := D.start hb
  have h12 := (W.different 1 (by decide)).symm
  have h23 := (W.different 2 (by decide)).symm
  have h13 : W.v 1 ≠ W.v 3 := fun e => D.noOne (W.v_in 1 (by decide)) (e.symm ▸ W.v_in 3 (by decide))
  let a := W.A (W.v 2) (W.v 2)
  let b := W.A (W.v 3) (W.v 3)
  let P := 0.5*R^2+0.94*R*(W.s-b)
  have hc : D.c ≤ R := sub_le_self _ (sum_nonneg fun i _ => W.ha i i)
  have hab := D.pair h23 (mem_compl.mp (D.early (by decide) (W.v_in 2 (by decide)))) hb
  obtain ⟨hbs,hb',ha,hw⟩ := deepWidth8 hr W.hs (W.ha _ _) D.light hc
    ((add_le_add_left D.secondRoot D.c).trans hab) (D.outside (W.v_in 3 (by decide)) hb).1
  have hp : 0.5*R^2 ≤ P := le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hbs))
  have hp' : 0.5*R^2+0.94*R*(W.s-1.1*R) ≤ P :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hb' W.s) (by positivity)) _
  obtain ⟨hp2,hp3,hp4⟩ := deepBand8 hr W.hs ha hw hp hp'
  have hs : W.SquareBound R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').2.2.1
  have ht := D.trace h12 h13 h23 hq
  unfold γ at ht
  have hg := W.deepGain8 h hs h12 h13 h23 (by linarith only [ht,D.norm,D.light]) hbs h1 h2
  exact W.deepMaximum8 D.hz D.hy D.hy' D.hR (by linarith only [ha,hr]) hp2 hp3 hp4 h2
    le_rfl hg (fun r h => hret r (mem_inter.mpr ⟨h,D.within hb hi two h⟩))

end NLA.Statements.MF15.Eight.DimFrame8
