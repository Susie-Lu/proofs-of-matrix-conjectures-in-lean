import MF15Proof.LatePaths

/-! Handle a negative outside the selected suffix. -/

namespace NLA.Statements.MF15.Eight.ReturnFrame8
open Matrix Finset
variable {W : Eight} {m j : ℕ} (F : W.ReturnFrame8 (m+3) j)
include F
set_option maxHeartbeats 1200000 in
lemma extraEarlier {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) (hs : 0.06*R ≤ W.s)
    {v : Fin 6} (hv2 : v ∈ W.N (m+2)) (hv : v ∉ W.suffix (m+3)) : ∃ r ∈ W.N (m+1), r ∈ W.suffix (m+3) := by
  have hm8 := F.hj.le.trans F.hm
  by_contra! hout
  let u := W.v (m+1)
  have hu1 : u ∈ W.N (m+1) := W.v_in (m+1) (by omega)
  have huv : u ≠ v := fun e => W.near hu1 (e.symm ▸ hv2)
  have hu : u ∉ W.suffix (m+3) := hout u hu1
  have hcomp : (W.suffix (m+3))ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,F.hb,card_pair huv]; decide
  have outside (r) (hr : r ∉ W.suffix (m+3)) : r=u ∨ r=v := by
    have h' := mem_compl.mpr hr
    rwa [hcomp,mem_insert,mem_singleton] at h'
  have h1 : W.N (m+1) = {u} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (outside r (hout r hr)).resolve_right
      (fun e => W.near hr (e.symm ▸ hv2)),fun e => e.symm ▸ hu1⟩
  have hit (r) (hr : r ∈ W.suffix (m+3)) : ∃ q, m+3 < q ∧ q ≤ 8 ∧ r ∈ W.N q := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hh⟩ := mem_Icc.mp hq
    rcases hl.eq_or_lt with e|e
    · subst q
      exact ⟨j,F.hj,F.hm,F.he ▸ W.v_in j F.hm⟩
    exact ⟨q,e,hh,W.v_in q hh⟩
  have h2 (r) (hr : r ∈ W.N (m+2)) (hne : r ≠ v) : ∃ q, m+2 < q ∧ r ∈ W.N q := by
    have hm : r ∈ W.suffix (m+3) := by
      by_contra hn
      have e := (outside r hn).resolve_right hne
      exact W.near hu1 (e ▸ hr)
    obtain ⟨q,hq,_,hqr⟩ := hit r hm
    exact ⟨q,by omega,hqr⟩
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hf : W.v (m+3) ∉ W.N (m+1) := fun hm => hout _ hm
    (mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hm8⟩ : m+3 ∈ Icc (m+3) 8))
  let D := W.A u u+W.A v v-W.l z
  have hd : 0.89*R ≤ D := by
    unfold D
    linarith only [F.pairMass h huv hu hv,h.small]
  have hd' : 1.25*R-1.5*W.s ≤ D := by
    unfold D
    linarith only [F.freshSuffixMass huv hu hv hf,h.small]
  have hg := W.coupledGain h (m:=m) (v:=u) (x:=v) (D:=D) hu1
    (by simp [h1]) huv.symm (by unfold D; linarith) (by linarith only [hd,h.pos]) h2
  refine W.returnMaximum8 hz hy hy' hR hs hd hd' hm8 h1
    (by unfold D; linarith only [h.diag v]) hg ?_
  intro r hr
  apply hit
  by_contra hn
  rcases outside r hn with e|e
  · have hm : W.col8 (m+3) u < 0 := W.inN.mp (e ▸ hr)
    have he : 0 < D := by linarith only [hd,h.pos]
    have he' : 0 < -W.col8 (m+1) u := neg_pos.mpr (W.inN.mp hu1)
    exact hm.not_ge ((mul_pos he (mul_pos W.hs he')).le.trans hg)
  exact W.near hv2 (e ▸ hr)
end NLA.Statements.MF15.Eight.ReturnFrame8

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma earlyMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.89*R ≤ D) (hc : 1.25*R-1.5*W.s ≤ D)
    {u : Fin 6} (hu : W.N 3 = {u}) (hD : D ≤ W.A u u)
    (hret : ∀ r ∈ W.N 4, ∃ q, 4 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hd : 0 < D := by linarith only [hb,h.pos]
  have hs := W.hs
  let p : ℕ := 4
  have hp : 3 ≤ p := by unfold p; omega
  have hp8 : p ≤ 8 := by decide
  let g := fun x => -W.col8 p x / (W.A^(p-2)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN
  obtain ⟨q,hq,hq8,hqi⟩ := hret i hi
  have hn1 : q ≠ p+1 := by rintro rfl; exact W.near hi hqi
  let L := q-p
  have hL : 2 ≤ L := by unfold L; omega
  have hL5 : L ≤ 5 := by unfold L; omega
  let bnd := W.s*D^(L-1)
  let M := g i
  let Y := fun x => (W.A^(p-2)) x W.j
  have hY (x : Fin 6) (hx : x ∈ W.N p) : 0 < Y x := by
    obtain ⟨q,hq,hm,hx'⟩ := hret x hx
    exact (W.weightedEarly hp hq hx hx' h).1
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi)
  have eqi : W.col8 p i = - M * Y i := by
    dsimp [M,g,Y]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 p x + M*Y x := by
    by_cases hx : x ∈ W.N p
    · have hh := (div_le_iff₀ (hY x hx)).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _

  have he := W.returnOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
  have hu1 := W.orderEdge8 hu i
  have hpos : 0 < -W.col8 3 u := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have hu2 := W.growEdge (i:=i) hd.le hD (L-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hu2
  have hn : W.s*(-W.col8 3 u) ≤ W.col8 p u+M*Y u :=
    (W.budgetAfter8 u 3).trans (le_add_of_nonneg_right
      (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
  have hr := mul_le_mul hu2 hn (mul_pos hs hpos).le (powers_nn W.ha _ _ _)
  have hlow : bnd*(-W.col8 p i) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    change -W.col8 p i ≤ _ at hu1
    have hbnd : 0 ≤ bnd := mul_nonneg hs.le (pow_pos hd _).le
    have hx := mul_le_mul_of_nonneg_left hu1 hbnd
    unfold bnd at hx ⊢
    linarith only [hr,hx]
  have hh := single_le_sum (s:=univ) (f:=fun r => (W.A^L) i r*(W.col8 p r+M*Y r))
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (hnon r)) (mem_univ u)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hh
  have hsum : ∑ r, (W.A^L) i r*Y r = (W.A^(q-2)) i W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show L+(p-2)=q-2 by unfold L; omega]
  rw [W.mixSum,show p+L=q by unfold L; omega,hsum] at hh
  have hneg : W.col8 q i < 0 := W.inN.mp hqi
  have hm : M*(W.A^(q-2)) i W.j ≤ bnd*(-W.col8 p i) := by
    rw [eqi]
    exact (mul_le_mul_of_nonneg_left he hMpos.le).trans_eq (by unfold bnd L Y; ring)
  linarith only [hm,hlow,hh,hneg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix

structure ExtraPlace8 (W : Eight) (w : Fin 6) (j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  F : W.ReturnFrame8 4 j
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  hn3 : w ∈ W.N 3
  out3 : w ∉ W.suffix 4

namespace ExtraPlace8
variable {W : Eight} {w : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ExtraPlace8 w j z y R)
include P
lemma spectral : W.Spectral R (W.l z) := P.hR.symm ▸ (W.duoAt P.hz P.hy P.hy').1

lemma future {r : Fin 6} (hr : r ∈ W.suffix 4) :
    ∃ k, 4 < k ∧ k ≤ 8 ∧ r ∈ W.N k := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hl,hh⟩ := mem_Icc.mp hq
  rcases hl.eq_or_lt with e|e
  · subst q
    exact ⟨j,P.F.hj,P.F.hm,P.F.he ▸ W.v_in j P.F.hm⟩
  exact ⟨q,e,hh,W.v_in q hh⟩

lemma out2 : W.v 2 ∉ W.suffix 4 := by
  intro h
  obtain ⟨k,hk,hu,hr⟩ := P.future h
  exact P.two k (by omega) hu hr

lemma outside {r : Fin 6} (hr : r ∉ W.suffix 4) : r=W.v 2 ∨ r=w := by
  have hc : (W.suffix 4)ᶜ = {W.v 2,w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr P.out2)
      (singleton_subset_iff.mpr (mem_compl.mpr P.out3))) ?_
    rw [card_compl,P.F.hb,card_pair (fun (e : W.v 2 = w) => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hn3))]; decide
  have he := mem_compl.mpr hr
  rwa [hc,mem_insert,mem_singleton] at he

lemma within4 : W.N 4 ⊆ W.suffix 4 := by
  intro r hr
  by_contra h
  rcases P.outside h with rfl|rfl
  · exact P.two 4 (by decide) (by decide) hr
  exact W.near (P.hn3) hr

lemma late {q : ℕ} (hq : 4 ≤ q) : W.N q ⊆ W.suffix 4 := by
  rcases hq.eq_or_lt with e|e
  · subst q; exact P.within4
  intro r hr
  by_contra hn
  have h := P.spectral
  have hl := W.afterAll h (by decide : 2 ≤ 4) (by
    intro x hx
    obtain ⟨k,hk,_,hm⟩ := P.future (P.within4 hx)
    exact ⟨k,hk,hm⟩) e hr
  linarith only [hl,(P.F.outsideMass h hn).2,h.pos]

lemma firstHit : ∃ r ∈ W.N 1, r ∈ W.suffix 4 := by
  by_contra! h
  have h1 : W.N 1 = {w} := by
    apply eq_of_subset_of_card_le
    · intro r hr
      exact mem_singleton.mpr ((P.outside (h r hr)).resolve_left
        (fun e => W.near hr (e.symm ▸ W.v_in 2 (by decide))))
    rw [card_singleton]
    exact card_pos.mpr ⟨_,W.v_in _ (by decide)⟩
  have hne : W.v 2 ≠ w := (fun (e : W.v 2 = w) => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hn3))
  have hsp := P.spectral
  have h13 : w ∈ W.N 1 := by simp [h1]
  have hg := W.coupledGain hsp (m:=0) (x:=W.v 2) (D:=0.89*R) h13
    (by simp [h1]) hne (by linarith only [P.F.pairMass hsp hne P.out2 P.out3,hsp.small])
    (by linarith only [hsp.pos]) (by
      intro r hr hn
      have hb : r ∈ W.suffix 4 := by
        by_contra ho
        have he := (P.outside ho).resolve_left hn
        exact W.near hr (he.symm ▸ P.hn3)
      obtain ⟨k,hk,_,hrk⟩ := P.future hb
      exact ⟨k,by omega,hrk⟩)
  have hp : 0 < -W.col8 1 (w) := neg_pos.mpr (W.inN.mp h13)
  have hr := hsp.pos
  have hs := W.hs
  exact (W.inN.mp P.hn3).not_ge ((by positivity : 0 ≤ 0.89*R*(W.s*(-W.col8 1 (w)))).trans hg)

lemma secondHit : ∃ r ∈ W.N 2, r ∈ W.suffix 4 :=
  ReturnFrame8.extraEarlier (m:=1) P.F P.hz P.hy P.hy' P.hR P.hs P.hn3 P.out3

lemma thirdHit : ∃ r ∈ W.N 3, r ∈ W.suffix 4 := by
  by_contra! hall
  have h3 : W.N 3 = {w} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (P.outside (hall r hr)).resolve_left
      (fun e => P.two 3 (by decide) (by decide) (e ▸ hr)),fun e => e.symm ▸ P.hn3⟩
  have hne : W.v 2 ≠ w := (fun (e : W.v 2 = w) => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hn3))
  have hf : W.v 4 ∉ W.N 2 := by
    intro h
    have hj := P.F.hj
    have hn : W.v 4 ∈ W.N j := P.F.he ▸ W.v_in j P.F.hm
    exact (W.inN.mp h).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 4 (by decide))
      (W.inN.mp hn) hj.ne 2 (by decide) (by omega))
  have h := P.spectral
  have he := ReturnFrame8.freshSuffixMass (m:=1) P.F hne P.out2 P.out3 hf
  exact W.earlyMaximum8 P.hz P.hy P.hy' P.hR P.hs (P.F.outsideMass h P.out3).2
    (by linarith only [he,h.small,h.diag (W.v 2)]) h3 le_rfl
    (fun _ hr => P.future (P.within4 hr))
end ExtraPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ExtraPlace8
open Finset Matrix
variable {W : Eight} {w : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ExtraPlace8 w j z y R)
include P

lemma earlyEq {i : Fin 6} {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (hi : i ∈ W.suffix 4)
    (ha : i ∈ W.N m) (hb : i ∈ W.N n) : m = n := by
  obtain ⟨k,hk,_,hki⟩ := P.future hi
  by_contra h
  exact (W.inN.mp hki).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.inN.mp ha) (W.inN.mp hb) h k (by omega) (by omega))

lemma layers : ∃ f : ℕ → Fin 6, (∀ m ∈ Icc 1 4, W.N m ∩ W.suffix 4 = {f m}) ∧
    (∀ x ∈ W.suffix 4, ∃ m ∈ Icc 1 4, f m = x) := by
  have ex (m : ℕ) : ∃ x : Fin 6, m ∈ Icc 1 4 → x ∈ W.N m ∧ x ∈ W.suffix 4 := by
    by_cases h : m ∈ Icc 1 4
    · have hl := mem_Icc.mp h
      obtain ⟨x,hx,hb⟩ : ∃ x ∈ W.N m, x ∈ W.suffix 4 := by
        rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl|rfl
        · exact P.firstHit
        · exact P.secondHit
        · exact P.thirdHit
        exact ⟨_,W.v_in 4 (by decide),P.within4 (W.v_in 4 (by decide))⟩
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose f hf using ex
  have hinj : Set.InjOn f ↑(Icc 1 4) := by
    intro m hm n hn he
    exact P.earlyEq (mem_Icc.mp hm).2 (mem_Icc.mp hn).2 (hf m hm).2 (hf m hm).1
      (he.symm ▸ (hf n hn).1)
  have he : (Icc 1 4).image f = W.suffix 4 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun m hm => (hf m hm).2) ?_
    rw [card_image_of_injOn hinj,P.F.hb,Nat.card_Icc]
  have hsur (x) (hx : x ∈ W.suffix 4) : ∃ m ∈ Icc 1 4, f m = x :=
    mem_image.mp (he.symm ▸ hx)
  refine ⟨f,?_,hsur⟩
  intro m hm
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hn,hb⟩
    obtain ⟨k,hk,rfl⟩ := hsur x hb
    rw [P.earlyEq (mem_Icc.mp hk).2 (mem_Icc.mp hm).2 hb (hf k hk).1 hn]
  rintro rfl
  exact hf m hm

lemma zeroOut {x : Fin 6} (hx : x ∈ W.N 0) : x ∉ W.suffix 4 := by
  intro hb
  obtain ⟨f,hf,hs⟩ := P.layers
  obtain ⟨m,hm,rfl⟩ := hs x hb
  have ha : f m ∈ W.N m := (mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 4 by simp [hf m hm])).1
  have he := P.earlyEq (by decide : 0 ≤ 4) (mem_Icc.mp hm).2 hb hx ha
  have := (mem_Icc.mp hm).1
  omega

lemma zeroRet (x) (hx : x ∈ W.N 0) : x ∉ W.suffix 4 ∧ (x ∈ W.N 2 ∨ x ∈ W.N 3) := by
  have hb := P.zeroOut hx
  exact ⟨hb,(P.outside hb).imp (fun (e : x=W.v 2) => e.symm ▸ W.v_in 2 (by decide))
    (fun (e : x=w) => e.symm ▸ P.hn3)⟩

lemma lateSingle {k : ℕ} (hk : 4 < k) (hu : k ≤ 8) {x : Fin 6} (hx : x ∈ W.N k) :
    W.N k = {x} := by
  have hor (r) (hr : r ∈ W.N k) : r = W.v k := by
    have hb := P.late hk.le hr
    obtain ⟨f,hf,hs⟩ := P.layers
    obtain ⟨m,hm,he⟩ := hs r hb
    have ha : r ∈ W.N m :=
      (mem_inter.mp (show r ∈ W.N m ∩ W.suffix 4 by simp [hf m hm,he])).1
    have hm' := (mem_Icc.mp hm).2
    obtain ⟨q,hq,eq⟩ := mem_image.mp hb
    have hq' := mem_Icc.mp hq
    obtain ⟨l,hl,h8,he'⟩ : ∃ l, 4 < l ∧ l ≤ 8 ∧ W.v l = r := by
      rcases hq'.1.eq_or_lt with e|e
      · subst q; exact ⟨j,P.F.hj,P.F.hm,P.F.he.trans eq⟩
      exact ⟨q,e,hq'.2,eq⟩
    have hrl : r ∈ W.N l := he' ▸ W.v_in l h8
    by_cases h : k=l
    · rw [h,he']
    exact False.elim ((W.inN.mp hrl).not_ge (no_third W.ha W.hd W.hl W.hs
      (W.inN.mp ha) (W.inN.mp hr) (by omega) l (by omega) h))
  ext r
  rw [mem_singleton]
  exact ⟨fun hr => (hor r hr).trans (hor x hx).symm,fun e => e.symm ▸ hx⟩

lemma firstOut (r : Fin 6) (hr : r ∈ W.N 1) (hb : r ∉ W.suffix 4) : r = w :=
  (P.outside hb).resolve_left (fun e => W.near hr (e.symm ▸ W.v_in 2 (by decide)))

lemma shiftCase : W.ReturnShiftCase8 4 := by
  by_cases h2 : W.v 2 ∈ W.N 0
  · by_cases h3 : w ∈ W.N 1
    · have h0 : W.N 0 = {W.v 2} := by
        ext r
        rw [mem_singleton]
        exact ⟨fun hr => (P.outside (P.zeroOut hr)).resolve_right
          (fun e => W.near hr (e.symm ▸ h3)),fun e => e.symm ▸ h2⟩
      obtain ⟨f,hf,_⟩ := P.layers
      have he := hf 1 (by decide)
      obtain ⟨hn,hb⟩ := mem_inter.mp (show f 1 ∈ W.N 1 ∩ W.suffix 4 by simp [he])
      have h1 : W.N 1 = {w,f 1} := by
        ext r
        rw [mem_insert,mem_singleton]
        constructor
        · intro hr
          by_cases ho : r ∈ W.suffix 4
          · exact .inr (mem_singleton.mp (he ▸ (mem_inter.mpr ⟨hr,ho⟩ : r ∈ W.N 1 ∩ W.suffix 4)))
          exact .inl (P.firstOut r hr ho)
        rintro (rfl|rfl) <;> assumption
      obtain ⟨q,hq,_,hqi⟩ := P.future hb
      refine .inr (.inr ⟨_,_,_,q,h0,h1,fun e => P.out3 (e.symm ▸ hb),
        W.v_in 2 (by decide),P.out2,P.out3,hq,hqi,?_⟩)
      exact fun hm => (W.inN.mp hm).not_ge (no_third W.ha W.hd W.hl W.hs
        (W.inN.mp hn) (W.inN.mp hqi) (by omega) (q-2) (by omega) (by omega))
    exact .inl ⟨1,_,P.out3,P.hn3,h3⟩
  exact .inl ⟨0,_,P.out2,W.v_in 2 (by decide),h2⟩

lemma recur {m : ℕ} (hm : m ≤ 4) (r : Fin 6) (_ : r ∈ W.N m) (hb : r ∈ W.suffix 4) :
    ∃ a, m < a ∧ r ∈ W.N a := by
  obtain ⟨a,ha,_,he⟩ := P.future hb
  exact ⟨a,by omega,he⟩

lemma firstHigh (r) (hr : r ∈ W.N 1) (ho : r ∉ W.suffix 4) : r ∈ W.N 3 := by
  rw [P.firstOut r hr ho]
  exact P.hn3

lemma avoid {t : Fin 6} (ht : W.N 4 = {t}) {L : ℕ} (hl : L=2 ∨ L=3)
    (ht' : t ∈ W.N (4+L)) {q k : ℕ} {r : Fin 6}
    (hq : 1 ≤ q) (hu : q ≤ 3) (hh : 4 ≤ q+L)
    (hr : W.N q ∩ W.suffix 4 = {r}) (hk : r ∈ W.N k) : k ≠ q+4 ∧ k ≠ q+5 := by
  have h (i : ℕ) (hi : i=4 ∨ i=5) (he : k=q+i) : False := by
    refine P.F.budgetFrame8 P.shiftCase ht ht' hl hi hq hu hh P.zeroRet
      (P.recur (by decide)) (P.recur (by decide)) ?_
    intro x hx
    by_cases hb : x ∈ W.suffix 4
    · have e : x=r := mem_singleton.mp (hr ▸ (mem_inter.mpr ⟨hx,hb⟩ : x ∈ W.N q ∩ W.suffix 4))
      rw [e,← he]
      exact .inl hk
    exact .inr ⟨hb,fun e => P.firstHigh x (e ▸ hx) hb⟩
  exact ⟨h 4 (.inl rfl),h 5 (.inr rfl)⟩

lemma diffTime {x y : Fin 6} {m n p q : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (hne : m ≠ n)
    (hx : W.N m ∩ W.suffix 4 = {x}) (hy : W.N n ∩ W.suffix 4 = {y})
    (hp : W.N p = {x}) (hq : W.N q = {y}) : p ≠ q := by
  rintro rfl
  have e : x=y := singleton_inj.mp (hp.symm.trans hq)
  subst y
  obtain ⟨ha,hb⟩ := mem_inter.mp (show x ∈ W.N m ∩ W.suffix 4 by simp [hx])
  obtain ⟨hc,_⟩ := mem_inter.mp (show x ∈ W.N n ∩ W.suffix 4 by simp [hy])
  exact hne (P.earlyEq hm hn hb ha hc)

set_option maxHeartbeats 1200000 in
lemma close : False := by
  obtain ⟨f,hf,_⟩ := P.layers
  have ha := hf 1 (by decide)
  have hb := hf 2 (by decide)
  have hc := hf 3 (by decide)
  have ht := hf 4 (by decide)
  have h4 : W.N 4 = {f 4} := by rwa [inter_eq_left.mpr P.within4] at ht
  have late (m : ℕ) (hm : m ∈ Icc 1 4) : ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ W.N k = {f m} := by
    obtain ⟨_,h⟩ := mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 4 by simp [hf m hm])
    obtain ⟨k,hk,hu,hx⟩ := P.future h
    exact ⟨k,hk,hu,P.lateSingle hk hu hx⟩
  obtain ⟨a,ha1,ha2,ha3⟩ := late 1 (by decide)
  obtain ⟨b,hb1,hb2,hb3⟩ := late 2 (by decide)
  obtain ⟨c,hc1,hc2,hc3⟩ := late 3 (by decide)
  obtain ⟨d,hd1,hd2,hd3⟩ := late 4 (by decide)
  have hab := P.diffTime (by decide) (by decide) (by decide) ha hb ha3 hb3
  have hac := P.diffTime (by decide) (by decide) (by decide) ha hc ha3 hc3
  have had := P.diffTime (by decide) (by decide) (by decide) ha ht ha3 hd3
  have hbc := P.diffTime (by decide) (by decide) (by decide) hb hc hb3 hc3
  have hbd := P.diffTime (by decide) (by decide) (by decide) hb ht hb3 hd3
  have hcd := P.diffTime (by decide) (by decide) (by decide) hc ht hc3 hd3
  have h4d : f 4 ∈ W.N d := by simp [hd3]
  have hd5 : d ≠ 5 := by
    rintro rfl
    exact W.near (m:=4) (i:=f 4) (by simp [h4]) h4d
  have hd8 : d ≠ 8 := by
    rintro rfl
    refine P.F.cut P.shiftCase (fun r hr => (P.zeroRet r hr).symm) h4 h4d (by decide)
      (by decide) (le_refl 4) ?_
    rw [h4]
    exact singleton_subset_iff.mpr h4d
  have hor := P.F.orderFrame8 P.shiftCase P.zeroRet (P.recur (by decide))
    (P.recur (by decide)) h4 (P.within4 (by simp [h4])) hb hc
  rcases (show d=6 ∨ d=7 by omega) with rfl|rfl
  · have hbx := P.avoid h4 (.inl rfl) h4d (by decide) (by decide) (by decide) hb
      (show f 2 ∈ W.N b by simp [hb3])
    have hcx := P.avoid h4 (.inl rfl) h4d (by decide) (by decide) (by decide) hc
      (show f 3 ∈ W.N c by simp [hc3])
    have ec : c=5 := by omega
    have eb : b=8 := by omega
    subst c; subst b
    exact hor (.inl ⟨hc3,hd3,by simp [hb3]⟩)
  have hax := P.avoid h4 (.inr rfl) h4d (by decide) (by decide) (by decide) ha
    (show f 1 ∈ W.N a by simp [ha3])
  have hbx := P.avoid h4 (.inr rfl) h4d (by decide) (by decide) (by decide) hb
    (show f 2 ∈ W.N b by simp [hb3])
  have ea : a=8 := by omega
  have eb : b=5 := by omega
  have ec : c=6 := by omega
  subst a; subst b; subst c
  exact hor (.inr ⟨hb3,hc3,hd3,_,ha,by simp [ha3],P.firstHigh⟩)

end NLA.Statements.MF15.Eight.ExtraPlace8

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure WingPlace8 (W : Eight) (w a : Fin 6) (j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  F : W.ReturnFrame8 3 j
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  hw : w ∈ W.N 3
  hw' : w ∉ W.suffix 3
  ha : a ∈ W.N 1
  ha' : a ∈ W.suffix 3

def TwiceFrom8 (W : Eight) (r : Fin 6) : Prop :=
  ∃ k l, 3 ≤ k ∧ k < l ∧ l ≤ 8 ∧ r ∈ W.N k ∧ r ∈ W.N l

lemma wingExists8 {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ}
    (F : W.ReturnFrame8 3 j)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) (hs : 0.06*R ≤ W.s)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k) :
    ∃ w a, W.WingPlace8 w a j z y R := by
  have hn : ¬ W.N 3 ⊆ W.suffix 3 :=
    fun h => ThreePlace8.close (W:=W) (j:=j) (z:=z) (y:=y) (R:=R) ⟨F,hz,hy,hy',hR,hs,two,h⟩
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hn
  have ho : W.v 2 ∉ W.suffix 3 := by
    intro h
    obtain ⟨k,hk,he⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact two k (by omega) hu (he ▸ W.v_in k hu)
  obtain ⟨a,ha,ha'⟩ := ReturnFrame8.insideEarlier (m:=0) F hz hy hy' hR hs ho
  exact ⟨w,a,F,hz,hy,hy',hR,hs,two,hw,hw',ha,ha'⟩

namespace WingPlace8
variable {W : Eight} {w a : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.WingPlace8 w a j z y R)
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

lemma outside {r : Fin 6} (hr : r ∉ W.suffix 3) : r=W.v 2 ∨ r=w := by
  have he : W.v 2 ≠ w := fun e => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hw)
  have hc : (W.suffix 3)ᶜ = {W.v 2,w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr P.out2)
      (singleton_subset_iff.mpr (mem_compl.mpr P.hw'))) ?_
    rw [card_compl,P.F.hb,card_pair he]; decide
  have hm := mem_compl.mpr hr
  rwa [hc,mem_insert,mem_singleton] at hm

lemma late {k : ℕ} (hk : 3 < k) (hu : k ≤ 8) : W.N k ⊆ W.suffix 3 := by
  intro r hr
  by_contra hn
  rcases P.outside hn with rfl|rfl
  · exact P.two k (by omega) hu hr
  obtain ⟨b,c,d,e,hbc,hbd,hbe,hcd,hce,hde,he⟩ := P.spectral.quart
  have hl := (chargedCube W.ha W.hd W.hl W.hs r W.j le_rfl hk (W.inN.mp P.hw)
    (W.inN.mp hr) b c d e hbc hbd hbe hcd hce hde).2
  linarith only [hl,(P.F.outsideMass P.spectral hn).2,he,P.spectral.pos]

lemma noFour {k : ℕ} (hk : 4 < k) (hu : k ≤ 8) : W.v k ≠ W.v 4 := by
  intro e
  have he : W.suffix 4 = W.suffix 3 := by
    ext i
    constructor
    · intro hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      obtain ⟨hl,hh⟩ := mem_Icc.mp hq
      exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hh⟩)
    intro hi
    obtain ⟨q,hq,hh,he⟩ := P.future hi
    exact mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq,hh⟩,he⟩
  exact ExtraPlace8.close (W:=W) (w:=w) (j:=k) (z:=z) (y:=y) (R:=R)
    ⟨⟨by decide,hk,hu,e,by rw [he,P.F.hb]⟩,P.hz,P.hy,P.hy',P.hR,P.hs,P.two,P.hw,by rw [he]; exact P.hw'⟩

lemma double : ∃ k L, 5 ≤ k ∧ k+L ≤ 8 ∧ (L=2 ∨ L=3) ∧ W.v (k+L) = W.v k := by
  obtain ⟨k,l,hk,hkl,hl,he⟩ := P.pair
  have h4 : k ≠ 4 := by rintro rfl; exact P.noFour hkl hl he
  have hn : l ≠ k+1 := by rintro rfl; exact W.different k (by omega) he
  exact ⟨k,l-k,by omega,by omega,by omega,by rwa [Nat.add_sub_of_le hkl.le]⟩
end WingPlace8
end NLA.Statements.MF15.Eight
