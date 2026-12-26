import MF15Proof.SecondReturn

/-! Label the six rows for small shifts and derive the structural restrictions. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

structure Tiny (z y : Fin 6) : Prop where
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i)

def lateSlot (i : Fin 6) : Prop :=
  (∃ q, 6 ≤ q ∧ i ∈ W.N q) ∨ W.shiftDouble i

lemma lateSlot.cut {W : Eight} {i : Fin 6} (h : W.lateSlot i) : W.cutRow i :=
  .inr h

lemma thirdBan {i : Fin 6} {p q r : ℕ} (hp : i ∈ W.N p) (hq : i ∈ W.N q)
    (hpq : p ≠ q) (hpr : r ≠ p) (hqr : r ≠ q) : i ∉ W.N r :=
  fun hh => (W.inN.mp hh).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.inN.mp hp) (W.inN.mp hq) hpq r hpr.symm hqr.symm)

lemma lateFresh {p : ℕ} (hp : 4 ≤ p) (hp' : p ≤ 8) {i : Fin 6} (hi : i ∈ W.N p) :
    i ∈ W.freshUnion := by
  apply mem_insert_of_mem
  by_cases he : i ∈ W.N (p-2)
  · refine mem_biUnion.mpr ⟨p-4,mem_range.mpr (by omega),mem_sdiff.mpr ⟨?_,?_⟩⟩
    · rwa [show p-4+2=p-2 by omega]
    exact W.thirdBan hi he (by omega) (by omega) (by omega)
  refine mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),mem_sdiff.mpr ⟨?_,he⟩⟩
  rwa [Nat.sub_add_cancel (show 2 ≤ p by omega)]

variable {W} {z y : Fin 6}
namespace Tiny
variable (D : W.Tiny z y)
include D
lemma small : W.s ≤ (∑ i ∈ (univ.erase z).erase y, W.l i)/5 :=
  by linarith only [D.hs,(W.duoAt D.hz D.hy D.hy').1.pos]

lemma start : W.v 2 ∈ W.N 0 := by
  by_contra hf
  obtain ⟨h,hc,hq,-⟩ := W.duoAt D.hz D.hy D.hy'
  obtain ⟨q,hq,hm,he⟩ := W.freshTwoForcesReturn h hq hc D.small hf
  exact W.noReturnTwo hq hm he

lemma freshSize : W.freshUnion.card ≤ 4 :=
  (W.freshUnionBound (W.duoAt D.hz D.hy D.hy').1 D.small).1

lemma latePair : ∃ r p q, 4 ≤ p ∧ p < q ∧ r ∈ W.N p ∧ r ∈ W.N q := by
  have hsub : (Icc 4 8).image W.v ⊆ W.freshUnion := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact W.lateFresh (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 (W.v_in p (mem_Icc.mp hp).2)
  have hc := (card_le_card hsub).trans D.freshSize
  by_contra hn
  have hin : Set.InjOn W.v (↑(Icc 4 8) : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_Icc.mp hp
    obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
    rcases lt_trichotomy p q with h|h|h
    · exact False.elim (hn ⟨W.v p,p,q,hp,h,W.v_in p hp',he.symm ▸ W.v_in q hq'⟩)
    · exact h
    exact False.elim (hn ⟨W.v q,q,p,hq,h,W.v_in q hq',he ▸ W.v_in p hp'⟩)
  rw [card_image_of_injOn hin] at hc
  exact (by decide : ¬ (Icc (4:ℕ) 8).card ≤ 4) hc

open scoped Classical in
lemma cutSize : (univ.filter W.cutRow).card ≤ 3 := by
  classical
  by_contra! hbig
  obtain ⟨r,p,q,hp,hq,hn,hm⟩ := D.latePair
  let F := univ.filter W.cutRow
  have hr : r ∈ F := mem_filter.mpr ⟨mem_univ _,.inr (.inr ⟨p,q,by omega,hq,hn,hm⟩)⟩
  have hf : 3 < F.card := hbig
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (F.erase r).card by rw [card_erase_of_mem hr]; omega)
  have hru : r ∉ U := fun hh => (mem_erase.mp (hu hh)).1 rfl
  refine W.cutFour D.hz D.hy D.hy' D.hs (U:=insert r U)
    (by rw [card_insert_of_notMem hru,hc]) ?_ (mem_insert_self _ _) hp hq hn hm
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact (mem_filter.mp hr).2
  exact (mem_filter.mp (mem_erase.mp (hu hi)).2).2

end Tiny
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}

def tailRow (W : Eight) (i : Fin 6) : Prop := ∃ p, 4 ≤ p ∧ p ≤ 8 ∧ i ∈ W.N p

lemma tailRow.low {i : Fin 6} (h : W.tailRow i) : i ∈ W.freshUnion := by
  obtain ⟨p,hp,hm,hn⟩ := h
  exact W.lateFresh hp hm hn

lemma tailRow.neStart {i : Fin 6} (h : W.tailRow i) (h0 : a ∈ W.N 0) (h2 : a ∈ W.N 2) :
    a ≠ i := by
  obtain ⟨p,hp,_,hn⟩ := h
  rintro rfl
  exact W.thirdBan h0 h2 (by decide) (by omega) (by omega) hn

lemma tailExtra (hx : x ∈ W.N 6) (he : e ∈ W.N 7) :
    ∃ i, W.tailRow i ∧ i ≠ e ∧ i ≠ x := by
  have h4 := W.v_in 4 (by decide)
  have h5 := W.v_in 5 (by decide)
  have h8 := W.v_in 8 le_rfl
  by_cases h5e : W.v 5 = e
  case neg =>
    exact ⟨_,⟨5,by decide,by decide,h5⟩,h5e,fun h => W.near h5 (h.symm ▸ hx)⟩
  by_cases h4x : W.v 4 = x
  case neg =>
    exact ⟨_,⟨4,by decide,by decide,h4⟩,fun h => W.near h4 ((h5e.trans h.symm) ▸ h5),h4x⟩
  exact ⟨_,⟨8,by decide,le_rfl,h8⟩,fun h => W.near he (h ▸ h8),
    fun h => W.thirdBan (show x ∈ W.N 4 by rwa [← h4x]) hx (by decide)
      (by decide : 8 ≠ 4) (by decide) (h ▸ h8)⟩

structure Layout (W : Eight) (a b c t e x : Fin 6) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  at' : a ≠ t
  ae : a ≠ e
  ax : a ≠ x
  bc : b ≠ c
  bt : b ≠ t
  be : b ≠ e
  bx : b ≠ x
  ct : c ≠ t
  ce : c ≠ e
  cx : c ≠ x
  te : t ≠ e
  tx : t ≠ x
  ex : e ≠ x
  cover : ∀ i : Fin 6, i = a ∨ i = b ∨ i = c ∨ i = t ∨ i = e ∨ i = x
  h0 : a ∈ W.N 0
  h2 : a ∈ W.N 2
  h6 : x ∈ W.N 6
  h7 : e ∈ W.N 7
  outside : b ∉ W.freshUnion
  tail : W.tailRow c
  priority : ∀ i, W.tailRow i → W.lateSlot i → i ≠ e → i ≠ x → W.lateSlot c

namespace Tiny
variable (D : W.Tiny z y)
include D

lemma cutCover (hce : c ≠ e) (hcx : c ≠ x) (hex : e ≠ x)
    (hc : W.cutRow c) (he : W.cutRow e) (hx : W.cutRow x)
    {i : Fin 6} (hi : W.cutRow i) : i = c ∨ i = e ∨ i = x := by
  classical
  let F := univ.filter W.cutRow
  have hsub : ({c,e,x} : Finset _) ⊆ F := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  have heq := eq_of_subset_of_card_le hsub
    (D.cutSize.trans (by simp [hce,hcx,hex]))
  have hm : i ∈ F := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [← heq] at hm
  simpa using hm

set_option maxHeartbeats 600000 in
lemma layout : ∃ a b c t e x, W.Layout a b c t e x := by
  let a := W.v 2
  let e := W.v 7
  let x := W.v 6
  have h0 : a ∈ W.N 0 := D.start
  have h2 : a ∈ W.N 2 := W.v_in 2 (by decide)
  have hx : x ∈ W.N 6 := W.v_in 6 (by decide)
  have he : e ∈ W.N 7 := W.v_in 7 (by decide)
  have hex : e ≠ x := fun h => W.near hx (h ▸ he)
  have hxe : W.tailRow x := ⟨6,by decide,by decide,hx⟩
  have hee : W.tailRow e := ⟨7,by decide,by decide,he⟩
  have choice : ∃ c, W.tailRow c ∧ c ≠ e ∧ c ≠ x ∧
      ∀ i, W.tailRow i → W.lateSlot i → i ≠ e → i ≠ x → W.lateSlot c := by
    by_cases h : ∃ i, W.tailRow i ∧ W.lateSlot i ∧ i ≠ e ∧ i ≠ x
    · obtain ⟨i,h1,h2',h3,h4⟩ := h
      exact ⟨i,h1,h3,h4,fun _ _ _ _ _ => h2'⟩
    obtain ⟨i,hi,hi1,hi2⟩ := tailExtra hx he
    exact ⟨i,hi,hi1,hi2,fun j h1 h2' h3 h4 => False.elim (h ⟨j,h1,h2',h3,h4⟩)⟩
  obtain ⟨c,hc,hce,hcx,hprio⟩ := choice
  have hax := hxe.neStart h0 h2
  have hae := hee.neStart h0 h2
  have hac := hc.neStart h0 h2
  have hh : 0 < (W.freshUnionᶜ.erase a).card := by
    rw [card_erase_eq_ite,card_compl,Fintype.card_fin]
    have := D.freshSize
    split <;> omega
  obtain ⟨b,hb⟩ := card_pos.mp hh
  have hab := (mem_erase.mp hb).1.symm
  have hout := mem_compl.mp (mem_erase.mp hb).2
  have hbc : b ≠ c := fun h => hout (h.symm ▸ hc.low)
  have hbe : b ≠ e := fun h => hout (h.symm ▸ hee.low)
  have hbx : b ≠ x := fun h => hout (h.symm ▸ hxe.low)
  let B : Finset (Fin 6) := {a,b,c,e,x}
  have hb5 : B.card = 5 := by simp [B,hab,hac,hae,hax,hbc,hbe,hbx,hce,hcx,hex]
  have hb1 : Bᶜ.card = 1 := by rw [card_compl,hb5]; decide
  obtain ⟨t,ht⟩ := card_eq_one.mp hb1
  have hnt := mem_compl.mp (show t ∈ Bᶜ by rw [ht]; simp)
  simp only [B,mem_insert,mem_singleton,not_or] at hnt
  refine ⟨a,b,c,t,e,x,hab,hac,Ne.symm hnt.1,hae,hax,hbc,Ne.symm hnt.2.1,hbe,hbx,
    Ne.symm hnt.2.2.1,hce,hcx,hnt.2.2.2.1,hnt.2.2.2.2,hex,?_,h0,h2,hx,he,hout,hc,hprio⟩
  intro i
  by_cases hi : i ∈ B
  · simp only [B,mem_insert,mem_singleton] at hi
    rcases hi with ha|hb|hc|he
    · exact .inl ha
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl hc))
    exact .inr (.inr (.inr (.inr he)))
  have hm : i ∈ Bᶜ := mem_compl.mpr hi
  rw [ht,mem_singleton] at hm
  exact .inr (.inr (.inr (.inl hm)))
end Tiny
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.Layout
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x)
include F

lemma noFresh {k : ℕ} (hk : k ≤ 6) (h : b ∈ W.N (k+2)) : b ∈ W.N k := by
  by_contra hn
  exact F.outside (mem_insert_of_mem (mem_biUnion.mpr
    ⟨k,mem_range.mpr (by omega),mem_sdiff.mpr ⟨h,hn⟩⟩))

lemma bLate {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8) : b ∉ W.N k :=
  fun h => F.outside (W.lateFresh hk hk' h)

lemma eCut : W.cutRow e := .inr (.inl ⟨7,by decide,F.h7⟩)
lemma xCut : W.cutRow x := .inr (.inl ⟨6,by decide,F.h6⟩)

lemma cEarly (hn : ¬ W.lateSlot c) : c ∈ W.N 4 ∨ c ∈ W.N 5 := by
  obtain ⟨k,hk,_,hi⟩ := F.tail
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|h
  · exact .inl hi
  · exact .inr hi
  exact False.elim (hn (.inl ⟨k,h,hi⟩))

variable (D : W.Tiny z y)
include D

lemma tBan (ht : W.tailRow t) : ¬ W.lateSlot t := by
  intro h
  have hc := F.priority t ht h F.te F.tx
  rcases D.cutCover F.ce F.cx F.ex hc.cut F.eCut F.xCut h.cut with h|h|h
  · exact F.ct h.symm
  · exact F.te h
  exact F.tx h

lemma tFive (hc : W.lateSlot c) : t ∉ W.N 5 := by
  intro h5
  have ht : W.tailRow t := ⟨5,by decide,by decide,h5⟩
  have h3 : t ∉ W.N 3 := fun h => F.tBan D ht (.inr ⟨3,5,le_rfl,by decide,h,h5⟩)
  have hj : t ≠ W.j := fun h =>
    (D.cutCover F.ce F.cx F.ex hc.cut F.eCut F.xCut (i:=t) (Or.inl h)).elim
      F.ct.symm (fun h => h.elim F.te F.tx)
  rcases D.cutCover F.ce F.cx F.ex hc.cut F.eCut F.xCut (i:=W.j) (Or.inl rfl) with h|h|h
  · exact W.hamFresh D.hz D.hy D.hy' D.hs hj F.te F.tx (h.symm ▸ F.ce)
      (h.symm ▸ F.cx) F.ex F.eCut F.xCut h3 h5
  · exact W.hamFresh D.hz D.hy D.hy' D.hs hj F.ct.symm F.tx (h.symm ▸ F.ce.symm)
      (h.symm ▸ F.ex) F.cx hc.cut F.xCut h3 h5
  exact W.hamFresh D.hz D.hy D.hy' D.hs hj F.ct.symm F.te (h.symm ▸ F.cx.symm)
    (h.symm ▸ F.ex.symm) F.ce hc.cut F.eCut h3 h5
end NLA.Statements.MF15.Eight.Layout

namespace NLA.Statements.MF15.Eight.Layout
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x) (D : W.Tiny z y)
include F

lemma each {P : Fin 6 → Prop} (ha : P a) (hb : P b) (hc : P c) (ht : P t)
    (he : P e) (hx : P x) (i : Fin 6) : P i := by
  rcases F.cover i with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

lemma nonempty (k : ℕ) (hk : k ≤ 8)
    (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k)
    (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) : False :=
  F.each (P:=fun i => i ∉ W.N k) ha hb hc ht he hx (W.v k) (W.v_in k hk)

lemma into (k : ℕ) (S : Finset (Fin 6))
    (ha : a ∈ W.N k → a ∈ S) (hb : b ∈ W.N k → b ∈ S) (hc : c ∈ W.N k → c ∈ S)
    (ht : t ∈ W.N k → t ∈ S) (he : e ∈ W.N k → e ∈ S) (hx : x ∈ W.N k → x ∈ S) :
    W.N k ⊆ S := fun i => F.each (P:=fun i => i ∈ W.N k → i ∈ S) ha hb hc ht he hx i

lemma avoids (k : ℕ) (hc : c ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k ⊆ ({c,e,x} : Finset (Fin 6))ᶜ := by
  intro i hi
  apply mem_compl.mpr
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl) <;> contradiction

lemma tripleCard : ({c,e,x} : Finset (Fin 6)).card = 3 := by simp [F.ce,F.cx,F.ex]

lemma eligible (h : W.lateSlot c) : ∀ i ∈ ({c,e,x} : Finset (Fin 6)), W.cutRow i := by
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h.cut
  · exact F.eCut
  exact F.xCut

omit F in
lemma one {k : ℕ} {i : Fin 6} (h : W.N k ⊆ {i}) (hm : i ∈ W.N k) : W.N k = {i} :=
  Subset.antisymm h (singleton_subset_iff.mpr hm)

omit F in
lemma two {k : ℕ} {i j : Fin 6} (h : W.N k ⊆ {i,j}) (hi : i ∈ W.N k) (hj : j ∈ W.N k) :
    W.N k = {i,j} := Subset.antisymm h (insert_subset hi (singleton_subset_iff.mpr hj))

omit F in
lemma between {k : ℕ} {S : Finset (Fin 6)} (h : W.N k ⊆ S) (h' : W.N (k+1) ⊆ S) :
    ∀ i, k ≤ i → i ≤ k+1 → W.N i ⊆ S := by
  intro i hi hi'
  rcases (show i = k ∨ i = k+1 by omega) with rfl|rfl <;> assumption

omit F in
lemma fresh {i : Fin 6} {k : ℕ} (hk : k ≤ 6) (hi : i ∈ W.N (k+2)) (h : i ∉ W.N k) :
    i ∈ W.freshUnion := mem_insert_of_mem (mem_biUnion.mpr
      ⟨k,mem_range.mpr (by omega),mem_sdiff.mpr ⟨hi,h⟩⟩)

omit F in
lemma laterCut {i : Fin 6} (h : W.lateSlot i) :
    W.shiftDouble i ∨ (∃ q, 6 ≤ q ∧ i ∈ W.N q ∧ i ∉ W.N (q-2)) := by
  rcases h with ⟨q,hq,hn⟩|h
  · by_cases h1 : i ∈ W.N (q-2)
    · exact .inl ⟨q-2,q,by omega,by omega,h1,hn⟩
    exact .inr ⟨q,hq,hn,h1⟩
  exact .inl h

end NLA.Statements.MF15.Eight.Layout

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma pairBoostTiny {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ} {v x : Fin 6}
    (hv : v ∈ W.N (m+1)) (hx : x ≠ v) (hd : ρ+2/5*R ≤ W.A x x+W.A v v)
    (hs : W.s ≤ 2/5*R)
    (hsubset : W.N (m+1) ⊆ {x,v}) (hq : W.N (m+2) ∩ W.N m ⊆ {x,v}) :
    2/5*R*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+3) v := by
  let d := 2/5*R
  let a := W.A x x
  let b := W.A v v
  let V := -W.col8 (m+1) v
  have hp : 0 < V := neg_pos.mpr (W.inN.mp hv)
  have ha : 0 ≤ a := W.ha _ _
  have hb : 0 ≤ b := W.ha _ _
  have hsp := W.hs
  have hr := h.pos
  have hd0 : 0 ≤ b-d := by unfold b d; linarith only [hd,h.diag x]
  have hs' : W.s ≤ b := by unfold b; linarith only [hd,h.diag x,hs]
  have hc : W.A v x*W.A x v ≤ a*(b-d) := by
    unfold a b d
    linarith only [W.two_sum h hx,
      mul_le_mul_of_nonneg_left hd (by linarith only [h.rho] : 0 ≤ ρ),
      mul_le_mul_of_nonneg_right (h.diag x) hr.le]
  have hlow : a*W.col8 (m+1) x-W.A x v*V ≤ W.col8 (m+2) x := by
    have hh := pair_lower (fun r => W.A x r*W.col8 (m+1) r) x v hx (by
      intro r hr hr'
      exact mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => by
        have hh := hsubset (W.inN.mpr hn)
        simp [hr,hr'] at hh))
    unfold a V col8 at *
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    linarith only [hh]
  have hpair (r) : W.col8 (m+2) r + W.s*W.col8 (m+1) r = (W.A^(m+2)) r W.j :=
    lev_pair W.hd W.hs (m+2) r W.j
  have hl : -((b-d)*W.s*V) ≤ W.A v x*W.col8 (m+2) x := by
    have hz : -(W.s*W.A x v*V) ≤ (a+W.s)*W.col8 (m+2) x := by
      linarith only [mul_le_mul_of_nonneg_left hlow hsp.le,
        congrArg (fun z => a*z) (hpair x),mul_nonneg ha (powers_nn W.ha (m+2) x W.j)]
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hsp)
    linarith only [mul_le_mul_of_nonneg_left hz (W.ha v x),
      mul_le_mul_of_nonneg_right hc (mul_pos hsp hp).le,mul_nonneg (mul_nonneg hd0 (sq_nonneg W.s)) hp.le]
  let F := fun r => W.A v r*(W.col8 (m+2) r+b*(W.A^(m+1)) r W.j)
  have hsum : F v+F x ≤ ∑ r, F r := by
    refine pair_lower F v x hx.symm fun r _ hr => mul_nonneg (W.ha _ _) ?_
    by_cases hn : r ∈ W.N (m+2)
    · have hr0 : r ∉ W.N m := fun hh => hr ((mem_insert.mp (hq (mem_inter.mpr ⟨hn,hh⟩))).resolve_right
        (fun he => W.near hv ((mem_singleton.mp he) ▸ hn)))
      exact W.highBackLoss h hb hn hr0 (Or.inl hs')
    exact add_nonneg (le_of_not_gt fun ht => hn (W.inN.mpr ht))
      (mul_nonneg hb (powers_nn W.ha _ _ _))
  have he : ∑ r, F r = W.col8 (m+3) v+b*(W.A^(m+2)) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) b,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  unfold F at hsum
  change b*(_+_)+_ ≤ _ at hsum
  have he' : W.col8 (m+2) v = (W.A^(m+2)) v W.j + W.s*V := by
    unfold V
    linarith only [hpair v]
  change d*(W.s*V) ≤ _
  linarith only [hsum,hl,congrArg (fun z => b*z) he',
    mul_nonneg (sq_nonneg b) (powers_nn W.ha (m+1) v W.j),
    mul_nonneg (W.ha v x) (mul_nonneg hb (powers_nn W.ha (m+1) x W.j))]

lemma pairRotateTiny {R ρ : ℝ} (h : W.Spectral R ρ) {m p r L t : ℕ} {x v : Fin 6}
    (hap : m+1 < p) (hpr : p ≤ r) (hr : r ≤ m+1+L) (ht : L < t)
    (hL : 2 ≤ L) (hL' : L ≤ 5) (hp : p+L ≤ 8)
    (hx : x ≠ v) (hd : ρ+2/5*R ≤ W.A x x+W.A v v) (hs : W.s ≤ 2/5*R)
    (h1 : W.N (m+1) ⊆ {x,v}) (h2 : W.N (m+2) ∩ W.N m ⊆ {x,v})
    (hlate : ∀ i ∈ W.N r, i ∈ W.N t ∧ ∃ q, t < q ∧ i ∈ W.N q)
    (hret : W.N p ⊆ W.N (p+L)) : False := by
  have high (y) (hy : y ∈ W.N (m+1)) : 2/5*R ≤ W.A y y := by
    have hh := h1 hy
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with e|e <;> rw [e] <;> linarith only [hd,h.diag x,h.diag v]
  refine W.rotateCommon h hap hpr hr ht hL hL' hp high ?_ hlate hret
  intro y hy
  have hb : 2/5*R*(W.s*(-W.col8 (m+1) y)) ≤ W.col8 (m+3) y := by
    have hh := h1 hy
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with h'|h' <;> subst y
    · exact W.pairBoostTiny h hy hx.symm (by rwa [add_comm (W.A v v)]) hs
        (by rwa [pair_comm]) (by rwa [pair_comm])
    exact W.pairBoostTiny h hy hx hd hs h1 h2
  have hg := W.rotatePair h hy (high y hy) hs hb (r-(m+1)-1)
  rwa [show m+2+(r-(m+1)-1)=r by omega] at hg

end NLA.Statements.MF15.Eight
