import MF15Proof.Layout

/-! Apply the matrix estimates to subsets of the six labelled rows. -/

namespace NLA.Statements.MF15.Eight.Layout
open Matrix Finset
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x) (D : W.Tiny z y)
include F D

lemma mass (ht : t ∈ W.freshUnion) :
    W.l z + 2/5*(∑ i ∈ (univ.erase z).erase y, W.l i) ≤ W.A a a + W.A b b := by
  let S : Finset (Fin 6) := {c,t,e,x}
  have hn : S ⊆ W.freshUnion := by
    intro i hi
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact F.tail.low
    · exact ht
    · exact W.lateFresh (p:=7) (by decide) (by decide) F.h7
    exact W.lateFresh (p:=6) (by decide) (by decide) F.h6
  have hs : S.card = 4 := by simp [S,F.ct,F.ce,F.cx,F.te,F.tx,F.ex]
  have hsub : ({a,b} : Finset _) ⊆ Sᶜ := by
    rw [insert_subset_iff,singleton_subset_iff,mem_compl,mem_compl]
    simp [S,F.ac,F.at',F.ae,F.ax,F.bc,F.bt,F.be,F.bx]
  have hc := eq_of_subset_of_card_le hsub (by rw [card_compl,hs]; simp [F.ab])
  have hf := eq_of_subset_of_card_le hn (D.freshSize.trans hs.ge)
  have hspec := (W.duoAt D.hz D.hy D.hy').1
  have hm := ((W.freshUnionBound hspec D.small).2 (hf ▸ hs)).1
  rw [← hf,← hc,sum_pair F.ab] at hm
  linarith only [hm,hspec.pos]

lemma base (ht : t ∈ W.freshUnion) (h0 : W.N 0 ⊆ {a,b}) (h1 : W.N 1 ⊆ {a,b}) : False := by
  have h1' : W.N 1 ⊆ {b} := by
    intro i hi
    exact (mem_insert.mp (h1 hi)).resolve_left (fun h => W.near F.h0 (h ▸ hi))
  have hv1 := mem_singleton.mp (h1' (W.v_in 1 (by decide)))
  have hb : b ∈ W.N 1 := hv1 ▸ W.v_in 1 (by decide)
  have h0' : W.N 0 ⊆ {a} := by
    intro i hi
    apply mem_singleton.mpr
    exact (mem_insert.mp (h0 hi)).resolve_right (fun h => W.near
      (show b ∈ W.N 0 from mem_singleton.mp h ▸ hi) hb)
  have hv0 := mem_singleton.mp (h0' (W.v_in 0 (by decide)))
  have hs := (W.duoAt D.hz D.hy D.hy').1
  have h := W.returnZ hs (m:=0) (by decide)
    ((card_le_card h0').trans (by simp)) ((card_le_card h1').trans (by simp)) le_rfl W.hs
    (by rw [hv0,zero_mul,add_zero]; exact W.inN.mp F.h2)
  change W.A (W.v 0) (W.v 0)+W.A (W.v 1) (W.v 1)+0 ≤ W.l z at h
  rw [hv0,hv1] at h
  linarith only [h,F.mass D ht,hs.pos]

lemma back (ht : t ∈ W.freshUnion) (h1 : W.N 1 ⊆ {b}) (h3 : b ∈ W.N 3)
    (h2 : W.N 2 ∩ W.N 0 ⊆ {a,b}) : False := by
  have hv := mem_singleton.mp (h1 (W.v_in 1 (by decide)))
  have hb : b ∈ W.N 1 := hv ▸ W.v_in 1 (by decide)
  have h := (W.duoAt D.hz D.hy D.hy').1
  apply (W.inN.mp h3).not_ge
  refine W.highBack h (m:=0) hb ((card_le_card h1).trans (by simp)) F.ab
    (by linarith only [F.mass D ht,h.pos]) ?_
    (.inl (by linarith only [F.mass D ht,h.diag a,D.small,h.pos]))
  intro i hi hi'
  exact (mem_insert.mp (h2 (mem_inter.mpr ⟨hi,hi'⟩))).resolve_right
    (fun h => W.near hb (mem_singleton.mp h ▸ hi))

lemma turn (ht : t ∈ W.freshUnion) {m p r L : ℕ}
    (hap : m+1 < p) (hpr : p ≤ r) (hr : r ≤ m+1+L) (ht' : L < r)
    (hL : 2 ≤ L) (hL' : L ≤ 5) (hp : p+L ≤ 8)
    (h1 : W.N (m+1) ⊆ {a,b}) (h2 : W.N (m+2) ∩ W.N m ⊆ {a,b})
    (hlate : ∀ i ∈ W.N r, ∃ q, r < q ∧ i ∈ W.N q)
    (hret : W.N p ⊆ W.N (p+L)) : False := by
  have h := (W.duoAt D.hz D.hy D.hy').1
  exact W.pairRotateTiny h hap hpr hr ht' hL hL' hp F.ab (F.mass D ht)
    (by linarith only [h.pos,D.small]) h1 h2 (fun i hi => ⟨hi,hlate i hi⟩) hret

lemma few (ht : t ∈ W.freshUnion) (hc : W.lateSlot c) (h1 : t ∈ W.N 1) (h3 : b ∈ W.N 3)
    (he : ∀ k, k ≤ 2 → W.N k ⊆ ({c,e,x} : Finset (Fin 6))ᶜ) : False := by
  have hn (k) (hk : k ≤ 2) : W.N k ⊆ {b,a,t} := by
    intro i hi
    have hh := mem_compl.mp (he k hk hi)
    rcases F.cover i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only
      [mem_insert,mem_singleton,not_or,or_true,true_or,not_true_eq_false]
  refine (W.inN.mp h3).not_ge ((W.fewBlockThird D.hz D.hy D.hy' F.ab.symm F.bt F.at'
    D.hs ((W.freshUnionLow ht).le.trans D.small) (fun k hk => hn k (by omega))
    ?_ h1 F.h2).2 (hn 2 le_rfl)).2
  intro i hi
  rcases F.cover i with rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hi
  · simp at hi
  · exact laterCut hc
  · simp at hi
  · exact laterCut (.inl ⟨7,by decide,F.h7⟩)
  exact laterCut (.inl ⟨6,by decide,F.h6⟩)

end NLA.Statements.MF15.Eight.Layout

namespace NLA.Statements.MF15.Eight.Layout
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x) (D : W.Tiny z y)
include F
lemma twice {j : Fin 6} (hc : c = j ∨ W.shiftDouble c) (he : e = j ∨ W.shiftDouble e)
    (hx : x = j ∨ W.shiftDouble x) :
    ∀ i ∈ ({c,e,x} : Finset (Fin 6)), i ≠ j → W.shiftDouble i := by
  intro i hi hn
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact hc.resolve_left hn
  · exact he.resolve_left hn
  exact hx.resolve_left hn

lemma otherTwo (he : W.shiftDouble e) (hx : W.shiftDouble x) :
    ∀ i ∈ ({c,e,x} : Finset (Fin 6)), i ≠ c → W.shiftDouble i :=
  F.twice (.inl rfl) (.inr he) (.inr hx)

include D

lemma extra (hc : W.lateSlot c) (ht : t ∈ W.N 4) (h0 : W.N 0 ⊆ {a,b})
    (h3 : W.N 3 ⊆ {a,b}) : False := by
  refine W.extraUnselected D.hz D.hy D.hy' D.hs F.ab F.at' F.bt ?_ h0 ht (.inl h3)
  intro i hi
  rcases F.cover i with rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hi
  · simp at hi
  · exact hc.cut
  · simp at hi
  · exact F.eCut
  exact F.xCut

lemma divide {i r : Fin 6} (hie : i ≠ e) (hix : i ≠ x) (hre : r ≠ e) (hrx : r ≠ x)
    (h4 : W.N 4 = {i}) (h5 : r ∈ W.N 5) (h3 : r ∉ W.N 3) (h68 : W.N 6 ⊆ W.N 8) :
    False := by
  have hi : i ∈ W.N 4 := by rw [h4]; simp
  have hir : i ≠ r := fun h => W.near hi (h.symm ▸ h5)
  have hij : i ≠ W.j := by
    intro hh
    exact W.hamFresh D.hz D.hy D.hy' D.hs (fun h => hir (hh.trans h.symm)) hre hrx
      (hh ▸ hie) (hh ▸ hix) F.ex F.eCut F.xCut h3 h5
  by_cases h : r = W.j
  · refine W.afterEnd D.hz D.hy D.hy' D.hs h4 (U:={r,e,x})
      (by simp [hre,hrx,F.ex]) (by simp [hir,hie,hix]) ?_ (.inl h68)
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact .inl h
    · exact F.eCut
    exact F.xCut
  by_cases hj : W.j = x
  · exact W.divideEnd D.hz D.hy D.hy' D.hs hij hie h hre (hj.symm ▸ F.ex.symm)
      F.eCut h4 h5 h3 (.inl h68)
  exact W.divideEnd D.hz D.hy D.hy' D.hs hij hix h hrx hj F.xCut h4 h5 h3 (.inl h68)
end NLA.Statements.MF15.Eight.Layout

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma labelledLift {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i)
    (hearly : ∀ k, 0 ≤ k → k ≤ 1 → W.N k ⊆ Uᶜ)
    (heq0 : ∀ i ∈ W.N 2, i ≠ y → i ∈ Uᶜ) (hn : y ∈ W.N 2)
    (hcase : (∃ q, 6 ≤ q ∧ y ∈ W.N q) ∨ (W.N 6 ⊆ W.N 8 ∧ (W.N 4 = {y} ∨ W.N 5 = {y})))
    {r u : Fin 6} (hru : r ≠ u) (h1 : W.N 1 = {r,u}) (h3 : W.N 3 = {r}) :
    y ∉ W.N 4 ∧ ∀ {e i : Fin 6}, W.N 4 = {e} → W.N 5 = {i} →
    ∀ {q : ℕ}, 4 < q → e ∈ W.N q →
    (¬W.N 4 ⊆ W.N 6) ∧ (¬W.N 5 ⊆ W.N 7) ∧ (¬W.N 6 ⊆ W.N 8) ∧
      (i ∈ W.N 8 → e ∉ W.N 7) := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have hy0 : y ∉ W.N 0 := fun hm => mem_compl.mp (hearly 0 le_rfl (by decide) hm) hy
  have hdiag (i) (hi : i ∈ U) : W.A i i ≤ 6/100*R := by
    refine le_trans ?_ (show W.s ≤ 6/100*R from hs)
    by_cases hi' : i = y
    · subst i
      exact (W.fresh_lt (m:=0) hn hy0).le
    exact (W.cutRowBound hz hx hx' hs (i:=i) (Or.inr (Or.inr (hd i hi hi')))).1.le
  have hcube1 : (W.A^3) y y ≤ R^3/8 := by
    rcases hcase with hq|⟨hret,hy4⟩
    · exact (W.cutRowBound hz hx hx' hs (i:=y) (Or.inr (Or.inl hq))).2
    exact W.branchSmall hz hx hx' hs hy4 hret
  have hcube : (∑ i ∈ U, (W.A^3) i i) ≤ R^3/4 := by
    have h2 : (∑ i ∈ U.erase y, (W.A^3) i i) ≤ ∑ _i ∈ U.erase y, R^3/16 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,q,hp,hq,hi1,hi2⟩ := hd i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
      have hh := cube_cost W.ha W.hd W.hl W.hs i W.j hp hq (W.inN.mp hi1) (W.inN.mp hi2)
        a b c d hab hac had hbc hbd hcd
      change R = _ at hR
      rw [← hR] at hh
      linarith only [hh]
    rw [sum_const,card_erase_of_mem hy,hc,nsmul_eq_mul] at h2
    norm_num at h2
    rw [← add_sum_erase U _ hy]
    change _ ≤ R^3/4
    linarith only [hcube1,h2]
  obtain ⟨h4,hu,hv,hsum⟩ := W.liftPairSum hz hx hx' hs hc hdiag hcube hearly heq0 hy hn hru h1 h3
  have hu' : u ∈ W.N 1 := by rw [h1]; simp
  refine ⟨fun hi => (W.inN.mp hi).not_ge
    (le_trans (mul_nonneg (mul_nonneg W.hs.le hr.le) (neg_pos.mpr (W.inN.mp hn)).le) h4),?_⟩
  intro e i he hi q hq hn'
  obtain ⟨-,-,h46,h57,h68⟩ := W.liftTwo h h3 he hi hq hn' h4 hv
  exact ⟨h46,h57,h68,fun hi' =>
    (W.liftThird h hs hru hu' h3 he hi hq hn' (by decide : 5 < 8) hi' h4 hu hv hsum).2⟩

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.Layout
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x) (D : W.Tiny z y)
include F
lemma apart {j : Fin 6} (hc : c ∈ W.N 2 → c = j) (he : e ∈ W.N 2 → e = j)
    (hx : x ∈ W.N 2 → x = j) :
    ∀ i ∈ W.N 2, i ≠ j → i ∈ ({c,e,x} : Finset (Fin 6))ᶜ := by
  intro i hi hn
  apply mem_compl.mpr
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl)
  · exact hn (hc hi)
  · exact hn (he hi)
  exact hn (hx hi)

include D
lemma branch (h : W.lateSlot c ∨ (W.N 4 = {c} ∧ W.N 6 ⊆ W.N 8))
    (h3 : W.N 3 = {t}) (h1 : t ∉ W.N 1)
    {i : Fin 6} (hi : i ∈ ({c,e,x} : Finset (Fin 6))) {p q : ℕ} (hp : 4 ≤ p)
    (hpq : p < q) (hip : i ∈ W.N p) (hiq : i ∈ W.N q)
    (hret : W.N 4 ⊆ W.N 6 ∨ W.N 5 ⊆ W.N 7) : False := by
  have hsmall := @Eight.cutRowBound W z y D.hz D.hy D.hy' D.hs
  have hall : ∀ j ∈ ({c,e,x} : Finset (Fin 6)),
      W.A j j < W.s ∧ (W.A^3) j j ≤ (∑ k ∈ (univ.erase z).erase y, W.l k)^3/8 := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · rcases h with h|⟨h4,h68⟩
      · exact hsmall h.cut
      exact ⟨W.freshUnionLow F.tail.low,W.branchSmall D.hz D.hy D.hy' D.hs (.inl h4) h68⟩
    · exact hsmall F.eCut
    exact hsmall F.xCut
  obtain ⟨hh,hh'⟩ := W.branchThree D.hz D.hy D.hy' D.hs F.tripleCard hall hi hp hpq hip hiq
    (by simp [F.ct.symm,F.te,F.tx]) h3 h1
  exact hret.elim hh hh'
end NLA.Statements.MF15.Eight.Layout
