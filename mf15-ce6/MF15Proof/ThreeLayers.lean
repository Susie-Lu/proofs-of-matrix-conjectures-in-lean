import MF15Proof.Retirement

/-! Identify the first three levels when a four-row suffix starts at level three. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure ThreePlace8 (W : Eight) (j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  F : W.ReturnFrame8 3 j
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  inside : W.N 3 ⊆ W.suffix 3
namespace ThreePlace8
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ThreePlace8 j z y R)
include P
lemma spectral : W.Spectral R (W.l z) := P.hR.symm ▸ (W.duoAt P.hz P.hy P.hy').1

lemma future {r : Fin 6} (hr : r ∈ W.suffix 3) :
    ∃ k, 3 < k ∧ k ≤ 8 ∧ W.v k = r := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hl,hh⟩ := mem_Icc.mp hq
  rcases hl.eq_or_lt with e|e
  · subst q
    exact ⟨j,P.F.hj,P.F.hm,P.F.he⟩
  exact ⟨q,e,hh,rfl⟩

lemma hit {r : Fin 6} (hr : r ∈ W.suffix 3) :
    ∃ k, 3 < k ∧ k ≤ 8 ∧ r ∈ W.N k := by
  obtain ⟨k,hk,hu,he⟩ := P.future hr
  exact ⟨k,hk,hu,he ▸ W.v_in k hu⟩

lemma out2 : W.v 2 ∉ W.suffix 3 := by
  intro h
  obtain ⟨k,hk,hu,hr⟩ := P.hit h
  exact P.two k (by omega) hu hr

lemma late {q : ℕ} (hq : 3 ≤ q) : W.N q ⊆ W.suffix 3 := by
  rcases hq.eq_or_lt with e|e
  · subst q; exact P.inside
  intro r hr
  by_contra hn
  have h := P.spectral
  have hl := W.afterAll h (by decide : 2 ≤ 3) (by
    intro x hx
    obtain ⟨k,hk,_,hm⟩ := P.hit (P.inside hx)
    exact ⟨k,hk,hm⟩) e hr
  linarith only [hl,(P.F.outsideMass h hn).2,h.pos]

lemma firstHit : ∃ r ∈ W.N 1, r ∈ W.suffix 3 :=
  ReturnFrame8.insideEarlier (m:=0) P.F P.hz P.hy P.hy' P.hR P.hs P.out2

lemma secondHit : ∃ r ∈ W.N 2, r ∈ W.suffix 3 := by
  by_contra! hn
  have hf : W.v 3 ∉ W.N 1 := by
    intro hr
    have hj : W.v 3 ∈ W.N j := P.F.he ▸ W.v_in j P.F.hm
    have hj' := P.F.hj
    exact (W.inN.mp hr).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 3 (by decide))
      (W.inN.mp hj) hj'.ne 1 (by decide) (by omega))
  have h := P.spectral
  refine W.immediateMaximum8 P.hz P.hy P.hy' P.hR P.hs
    (D:=max (0.89*R) (1.25*R-1.5*W.s)) (le_max_left ..) (le_max_right ..) ?_
    (fun _ hr => P.hit (P.inside hr))
  intro r hr
  have hc : (W.suffix 3)ᶜ.card = 2 := by rw [card_compl,P.F.hb]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 3)ᶜ.card) r
  have hd := ReturnFrame8.freshSuffixMass (m:=0) P.F hne (mem_compl.mp hx) (hn r hr) hf
  exact max_le (P.F.outsideMass h (hn r hr)).2 (by linarith only [hd,h.diag x,h.small])

lemma pair : ∃ k l, 4 ≤ k ∧ k < l ∧ l ≤ 8 ∧ W.v l = W.v k := by
  by_contra! hn
  have hi : Set.InjOn W.v ↑(Icc 4 8) := by
    intro a ha b hb he
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
    rcases lt_trichotomy a b with hl|hl|hl
    · exact (hn a b ha1 hl hb2 he.symm).elim
    · exact hl
    exact (hn b a hb1 hl ha2 he).elim
  have hc : W.suffix 4 ⊆ W.suffix 3 := by
    apply image_mono
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hu := card_le_card hc
  rw [P.F.hb,suffix,card_image_of_injOn hi,Nat.card_Icc] at hu
  omega
end ThreePlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ThreePlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ThreePlace8 j z y R)
include P
lemma earlyEq {i : Fin 6} {m n : ℕ} (hm : m ≤ 3) (hn : n ≤ 3) (hi : i ∈ W.suffix 3)
    (ha : i ∈ W.N m) (hb : i ∈ W.N n) : m = n := by
  obtain ⟨k,hk,_,hki⟩ := P.hit hi
  by_contra h
  exact (W.inN.mp hki).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.inN.mp ha) (W.inN.mp hb) h k (by omega) (by omega))

lemma cover {k l : ℕ} (hk : 4 ≤ k) (hkl : k < l) (hl : l ≤ 8) (he : W.v l = W.v k)
    {x : Fin 6} (hx : x ∈ W.suffix 3) :
    x=W.v k ∨ ∃ m, 1 ≤ m ∧ m ≤ 3 ∧ x ∈ W.N m := by
  obtain ⟨a,ha,ha'⟩ := P.firstHit
  obtain ⟨b,hb,hb'⟩ := P.secondHit
  have hc := W.v_in 3 (by decide)
  have hc' := P.inside hc
  have ht := W.v_in k (by omega)
  have ht' := P.late (by omega : 3 ≤ k) ht
  have ne {m : ℕ} (hm : m ≤ 3) {r : Fin 6} (hr : r ∈ W.N m) : r ≠ W.v k := by
    rintro rfl
    exact (W.inN.mp hr).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp ht)
      (W.inN.mp (show W.v k ∈ W.N l from he ▸ W.v_in l hl)) hkl.ne m (by omega) (by omega))
  have hab : a ≠ b := by
    rintro rfl
    exact (by decide : (1:ℕ) ≠ 2) (P.earlyEq (by decide) (by decide) ha' ha hb)
  have hac : a ≠ W.v 3 := by
    rintro rfl
    exact (by decide : (1:ℕ) ≠ 3) (P.earlyEq (by decide) (by decide) hc' ha hc)
  have hbc : b ≠ W.v 3 := by
    rintro rfl
    exact (by decide : (2:ℕ) ≠ 3) (P.earlyEq (by decide) (by decide) hc' hb hc)
  have hs : {a,b,W.v 3,W.v k} = W.suffix 3 := by
    refine eq_of_subset_of_card_le (insert_subset ha' (insert_subset hb'
      (insert_subset hc' (singleton_subset_iff.mpr ht')))) ?_
    rw [P.F.hb]
    simp [hab,hac,hbc,ne (by decide) ha,ne (by decide) hb,ne le_rfl hc]
  rw [← hs] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact .inr ⟨1,le_rfl,by decide,ha⟩
  · exact .inr ⟨2,by decide,by decide,hb⟩
  · exact .inr ⟨3,by decide,le_rfl,hc⟩
  exact .inl rfl

lemma lateSingle {q : ℕ} (hq : 4 ≤ q) (hu : q ≤ 8) : W.N q = {W.v q} := by
  obtain ⟨k,l,hk,hkl,hl,he⟩ := P.pair
  ext x
  rw [mem_singleton]
  refine ⟨fun hx => ?_,fun e => e.symm ▸ W.v_in q hu⟩
  have hy := P.late (by omega : 3 ≤ q) hx
  rcases P.cover hk hkl hl he hy with rfl|⟨m,_,hm,hxm⟩
  · by_cases e : q=k
    · rw [e]
    by_cases e' : q=l
    · rw [e',he]
    exact ((W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg k (by omega))
      (W.inN.mp (show W.v k ∈ W.N l from he ▸ W.v_in l hl)) hkl.ne q (by omega) (by omega))).elim
  obtain ⟨p,hp,hpu,hpe⟩ := P.future hy
  by_cases e : q=p
  · rw [e,hpe]
  exact ((W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hxm)
    (W.inN.mp (show x ∈ W.N p from hpe ▸ W.v_in p hpu)) (by omega) q (by omega) (by omega))).elim

lemma fourthPair : ∃ l, 4 < l ∧ l ≤ 8 ∧ W.v l = W.v 4 := by
  obtain ⟨k,l,hk,hkl,hl,he⟩ := P.pair
  rcases hk.eq_or_lt with e|e
  · subst k; exact ⟨l,hkl,hl,he⟩
  have hn : l ≠ k+1 := by rintro rfl; exact W.different k (by omega) he
  have hh : W.v k ∈ W.N (k+(l-k)) := by
    rw [Nat.add_sub_of_le hkl.le]
    exact he ▸ W.v_in l hl
  obtain ⟨r,hr,_,hf⟩ := W.backwardAny8 (by omega : l-k=2 ∨ l-k=3) (by omega)
    hk (by omega) (P.lateSingle hk (by omega)) hh
  rcases P.cover hk hkl hl he (P.late (by decide : 3 ≤ 4) hr) with rfl|⟨m,_,hm,hm'⟩
  · exact ((W.inN.mp hr).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg k (by omega))
      (W.inN.mp (show W.v k ∈ W.N l from he ▸ W.v_in l hl)) hkl.ne 4 (by omega) (by omega))).elim
  exact (hf m (by omega) hm').elim

lemma futureFive {x : Fin 6} (hx : x ∈ W.suffix 3) :
    ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ W.N k = {x} := by
  obtain ⟨k,hk,hu,he⟩ := P.future hx
  rcases (show 4 ≤ k from hk).eq_or_lt with e|e
  · subst k
    obtain ⟨l,hl,hl',he'⟩ := P.fourthPair
    exact ⟨l,hl,hl',by rw [P.lateSingle hl.le hl',he',he]⟩
  exact ⟨k,e,hu,by rw [P.lateSingle hk hu,he]⟩

end NLA.Statements.MF15.Eight.ThreePlace8

namespace NLA.Statements.MF15.Eight.ThreePlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ThreePlace8 j z y R)
include P
lemma earlyFour {i : Fin 6} {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (hi : i ∈ W.suffix 3)
    (ha : i ∈ W.N m) (hb : i ∈ W.N n) : m = n := by
  obtain ⟨k,hk,_,he⟩ := P.futureFive hi
  have hki : i ∈ W.N k := by simp [he]
  by_contra h
  exact (W.inN.mp hki).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.inN.mp ha) (W.inN.mp hb) h k (by omega) (by omega))

lemma layers : ∃ f : ℕ → Fin 6, (∀ m ∈ Icc 1 4, W.N m ∩ W.suffix 3 = {f m}) ∧
    (∀ x ∈ W.suffix 3, ∃ m ∈ Icc 1 4, f m = x) := by
  have ex (m : ℕ) : ∃ x : Fin 6, m ∈ Icc 1 4 → x ∈ W.N m ∧ x ∈ W.suffix 3 := by
    by_cases h : m ∈ Icc 1 4
    · have hl := mem_Icc.mp h
      obtain ⟨x,hx,hb⟩ : ∃ x ∈ W.N m, x ∈ W.suffix 3 := by
        rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl|rfl
        · exact P.firstHit
        · exact P.secondHit
        · exact ⟨_,W.v_in 3 (by decide),P.inside (W.v_in 3 (by decide))⟩
        exact ⟨_,W.v_in 4 (by decide),P.late (by decide : 3 ≤ 4) (W.v_in 4 (by decide))⟩
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose f hf using ex
  have hinj : Set.InjOn f ↑(Icc 1 4) := by
    intro m hm n hn he
    exact P.earlyFour (mem_Icc.mp hm).2 (mem_Icc.mp hn).2 (hf m hm).2 (hf m hm).1
      (he.symm ▸ (hf n hn).1)
  have he : (Icc 1 4).image f = W.suffix 3 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun m hm => (hf m hm).2) ?_
    rw [card_image_of_injOn hinj,P.F.hb,Nat.card_Icc]
  have hsur (x) (hx : x ∈ W.suffix 3) : ∃ m ∈ Icc 1 4, f m = x :=
    mem_image.mp (he.symm ▸ hx)
  refine ⟨f,?_,hsur⟩
  intro m hm
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hn,hb⟩
    obtain ⟨k,hk,rfl⟩ := hsur x hb
    rw [P.earlyFour (mem_Icc.mp hk).2 (mem_Icc.mp hm).2 hb (hf k hk).1 hn]
  rintro rfl
  exact hf m hm

lemma zeroOut {x : Fin 6} (hx : x ∈ W.N 0) : x ∉ W.suffix 3 := by
  intro hb
  obtain ⟨f,hf,hs⟩ := P.layers
  obtain ⟨m,hm,rfl⟩ := hs x hb
  have ha : f m ∈ W.N m := (mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 3 by simp [hf m hm])).1
  have he := P.earlyFour (by decide : 0 ≤ 4) (mem_Icc.mp hm).2 hb hx ha
  have := (mem_Icc.mp hm).1
  omega

lemma small : W.s < 0.52*R := by
  by_contra! hs
  obtain ⟨f,hf,_⟩ := P.layers
  have hit (m : ℕ) (hm : m ∈ Icc 1 4) : f m ∈ W.N m ∧ f m ∈ W.suffix 3 :=
    mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 3 by simp [hf m hm])
  have extra (m : ℕ) (hm : m ∈ Icc 1 4) (r : Fin 6) (hr : r ∈ W.N m) (he : r ≠ f m) :
      0.89*R ≤ W.A r r := by
    refine (P.F.outsideMass P.spectral ?_).2
    intro h
    exact he (mem_singleton.mp (hf m hm ▸ (mem_inter.mpr ⟨hr,h⟩ : r ∈ W.N m ∩ W.suffix 3)))
  have hc := hf 3 (by decide)
  have ht := hf 4 (by decide)
  rw [inter_eq_left.mpr P.inside] at hc
  rw [inter_eq_left.mpr (P.late (by decide : 3 ≤ 4))] at ht
  refine W.retireClose8 P.hz P.hy P.hy' P.hR hs (fun _ hr =>
    (P.F.outsideMass P.spectral (P.zeroOut hr)).2)
    (hit 1 (by decide)).1 (extra 1 (by decide))
    (hit 2 (by decide)).1 (extra 2 (by decide)) hc ht ?_
  intro x hx
  apply P.futureFive
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (hit 1 (by decide)).2
  · exact (hit 2 (by decide)).2
  · exact (hit 3 (by decide)).2
  exact (hit 4 (by decide)).2
end NLA.Statements.MF15.Eight.ThreePlace8

namespace NLA.Statements.MF15.Eight.ThreePlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ThreePlace8 j z y R)
include P

lemma noShift : ¬ W.ReturnShiftCase8 3 :=
  fun h => P.small.not_ge (P.F.shift P.hz P.hy P.hy' P.hR h).le

lemma other : ∃ v, v ≠ W.v 2 ∧ v ∉ W.suffix 3 ∧
    ∀ r, r ∉ W.suffix 3 → r = W.v 2 ∨ r = v := by
  have h : (W.suffix 3)ᶜ.card = 2 := by rw [card_compl,P.F.hb]; decide
  obtain ⟨v,hv,he⟩ := exists_mem_ne (by omega : 1 < (W.suffix 3)ᶜ.card) (W.v 2)
  have heq : {W.v 2,v} = (W.suffix 3)ᶜ := by
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr P.out2)
      (singleton_subset_iff.mpr hv)) ?_
    rw [h,card_pair he.symm]
  refine ⟨v,he,mem_compl.mp hv,fun r hr => ?_⟩
  have hx := mem_compl.mpr hr
  rwa [← heq,mem_insert,mem_singleton] at hx

lemma exactStart {a b : Fin 6} (h1 : W.N 1 ∩ W.suffix 3 = {a})
    (h2 : W.N 2 ∩ W.suffix 3 = {b}) :
    ∃ v, v ≠ W.v 2 ∧ v ∉ W.suffix 3 ∧ W.N 0 = {W.v 2,v} ∧
      W.N 1 = {a} ∧ W.N 2 = {W.v 2,b} := by
  obtain ⟨v,he,hv,hout⟩ := P.other
  have h2u := W.v_in 2 (by decide)
  have h0u : W.v 2 ∈ W.N 0 := by
    by_contra hn
    exact P.noShift (.inl ⟨0,_,P.out2,h2u,hn⟩)
  obtain ⟨ha,ha'⟩ := mem_inter.mp (show a ∈ W.N 1 ∩ W.suffix 3 by simp [h1])
  obtain ⟨hb,hb'⟩ := mem_inter.mp (show b ∈ W.N 2 ∩ W.suffix 3 by simp [h2])
  have h1x (x) (hx : x ∈ W.N 1) : x=v ∨ x=a := by
    by_cases hi : x ∈ W.suffix 3
    · exact .inr (mem_singleton.mp (h1 ▸ (mem_inter.mpr ⟨hx,hi⟩ : x ∈ W.N 1 ∩ W.suffix 3)))
    exact .inl ((hout _ hi).resolve_left (fun e => W.near hx (e.symm ▸ h2u)))
  have hn : ¬ W.N 0 ⊆ W.N 2 := by
    intro h
    obtain ⟨q,hq,_,heq⟩ := P.futureFive ha'
    have hq' : a ∈ W.N q := by simp [heq]
    have hprev : a ∉ W.N (q-2) := fun hm =>
      (W.inN.mp hm).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp ha)
        (W.inN.mp hq') (by omega) (q-2) (by omega) (by omega))
    apply P.noShift
    right
    by_cases hv1 : v ∈ W.N 1
    · have h0 : W.N 0 = {W.v 2} := by
        ext r
        rw [mem_singleton]
        exact ⟨fun hr => (hout _ (P.zeroOut hr)).resolve_right
          (fun e => W.near hr (e.symm ▸ hv1)),fun e => e.symm ▸ h0u⟩
      have hs : W.N 1 = {v,a} := by
        ext r
        rw [mem_insert,mem_singleton]
        exact ⟨h1x r,by rintro (rfl|rfl) <;> assumption⟩
      exact .inr ⟨_,_,_,q,h0,hs,fun e => hv (e.symm ▸ ha'),h2u,P.out2,hv,hq,hq',hprev⟩
    have hs : W.N 1 = {a} := by
      ext r
      rw [mem_singleton]
      exact ⟨fun hr => (h1x r hr).resolve_left (fun e => hv1 (e ▸ hr)),fun e => e.symm ▸ ha⟩
    exact .inl ⟨a,q,hs,h,fun _ hr => P.zeroOut hr,hq,hq',hprev⟩
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hxv := (hout x (P.zeroOut hx)).resolve_left (fun e => hx' (e.symm ▸ h2u))
  subst x
  refine ⟨v,he,hv,?_,?_,?_⟩
  · ext r
    rw [mem_insert,mem_singleton]
    exact ⟨fun hr => hout _ (P.zeroOut hr),by rintro (rfl|rfl) <;> assumption⟩
  · ext r
    rw [mem_singleton]
    exact ⟨fun hr => (h1x r hr).resolve_left (fun e => W.near hx (e ▸ hr)),fun e => e.symm ▸ ha⟩
  ext r
  rw [mem_insert,mem_singleton]
  refine ⟨fun hr => ?_,by rintro (rfl|rfl) <;> assumption⟩
  by_cases hi : r ∈ W.suffix 3
  · exact .inr (mem_singleton.mp (h2 ▸ (mem_inter.mpr ⟨hr,hi⟩ : r ∈ W.N 2 ∩ W.suffix 3)))
  exact .inl ((hout _ hi).resolve_right (fun e => hx' (e ▸ hr)))

lemma sharpMass {r : Fin 6} (hr : r ∉ W.suffix 3) :
    max (W.l y+0.64*R) (W.l y+R-1.5*W.s) ≤ W.A r r := by
  have h := P.spectral
  have he : W.l y = 1-W.l z-R := by
    linarith only [add_sum_erase univ W.l (mem_univ z), W.norm, add_sum_erase _ W.l P.hy,P.hR]
  have hf : W.v 3 ∉ W.N 1 := fun ht => absurd
    (P.earlyFour (by decide : 1 ≤ 4) (by decide : 3 ≤ 4)
      (P.inside (W.v_in 3 (by decide))) ht (W.v_in 3 (by decide))) (by decide)
  have hc : (W.suffix 3)ᶜ.card = 2 := by rw [card_compl,P.F.hb]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 3)ᶜ.card) r
  have hd := ReturnFrame8.freshSuffixMass (m:=0) P.F hne (mem_compl.mp hx) hr hf
  exact max_le (by linarith only [he,(P.F.outsideMass h hr).1])
    (by linarith only [he,hd,h.diag x])

set_option maxHeartbeats 900000 in
lemma atFive : j = 5 := by
  obtain ⟨f,hf,_⟩ := P.layers
  have ha : f 1 ∈ W.suffix 3 := (mem_inter.mp
    (show f 1 ∈ W.N 1 ∩ W.suffix 3 by simp [hf 1 (by decide)])).2
  obtain ⟨v,_,_,_,h1,_⟩ := P.exactStart (hf 1 (by decide)) (hf 2 (by decide))
  have hc := hf 3 (by decide)
  rw [inter_eq_left.mpr P.inside] at hc
  have h3 : W.N 3 = {W.v 3} := by
    have he := W.v_in 3 (by decide)
    rw [hc,mem_singleton] at he
    rw [hc,he]
  have hj : W.v 3 ∈ W.N j := P.F.he ▸ W.v_in j P.F.hm
  have hj3 := P.F.hj
  have hj8 := P.F.hm
  have hj4 : j ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hj
  by_contra hne
  obtain ⟨k,hk⟩ : ∃ k, j=6+k := ⟨j-6,by omega⟩
  rw [hk] at hj
  obtain ⟨q,hq,_,hq'⟩ := P.futureFive ha
  have hqa : f 1 ∈ W.N q := by simp [hq']
  have hprev : f 1 ∉ W.N (q-2) := fun hn => (W.inN.mp hn).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.inN.mp (show f 1 ∈ W.N 1 by simp [h1]))
      (W.inN.mp hqa) (by omega) _ (by omega) (by omega))
  have hF := W.excursion8 P.hz P.hy P.hy' P.hR (H:=W.N 0)
    (fun _ hr => (le_max_left ..).trans (P.sharpMass (P.zeroOut hr))) hq hqa hprev
  obtain ⟨a,_,_,_,_,_,_,_,_,_,hza,_,_,_,_,hy⟩ := W.backwardQuart8 P.hy P.hR
  have hs := hy.trans (P.hy' a (mem_erase.mpr ⟨hza.symm,mem_univ _⟩))
  have ht := P.small
  have hb := excursionBand8 P.spectral.pos hs P.hs ht.le hF
  let D := max (W.l y+0.64*R) (W.l y+R-1.5*W.s)
  have hd : W.s ≤ D := (by linarith only [hs,ht,P.spectral.pos] : W.s ≤ W.l y+0.64*R).trans (le_max_left ..)
  exact (W.excursionCost8 h1 h3 hd (fun _ hr => P.sharpMass (P.zeroOut hr)) hj).not_ge
    (W.excursionUpper8 P.hz P.hy P.hy' P.hR (W.v_in 3 (by decide)) (by omega) hj hb)
end NLA.Statements.MF15.Eight.ThreePlace8
