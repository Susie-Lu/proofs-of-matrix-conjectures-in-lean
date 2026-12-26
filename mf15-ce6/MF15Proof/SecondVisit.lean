import MF15Proof.ThinTriple

/-! Bound the cost of an unselected recurrence and identify saturated suffixes. -/

namespace NLA.Statements.MF15
open Finset Matrix
theorem looseLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    6*f p ≤ R*((1+R/(16*s))*f (p-1)) := by
  exact (correctedDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd).1

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma looseLight {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hpq : p < q) {i : Fin 6} (hi : i ∈ W.N p) (hj : i ∈ W.N q) :
    6 * W.A i i < R := by
  have hn := W.inN.mp hi
  have hn' := W.inN.mp hj
  let f := fun n => lev W.S W.l W.s n i W.j
  let y := fun n => (W.A^n) i W.j
  have hf : 0 ≤ f (p-1) := by
    rw [show p-1=p-2+1 by omega]
    exact no_third W.ha W.hd W.hl W.hs hn hn' hpq.ne _ (by omega) (by omega)
  have pair (k : ℕ) : f (k+1)+W.s*f k = y k := lev_pair W.hd W.hs _ _ _
  have ha : y p < W.s*f p := by linarith only [pair p,show f (p+1) < 0 from hn]
  have ht : 0 < f p := pos_of_mul_pos_right ((powers_nn W.ha p i W.j).trans_lt ha) W.hs.le
  have hr := h.pos
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hx := looseLocal W.ha W.hd W.hl W.hs _ _ hp hpq hn hn' a b c d
    hab hac had hbc hbd hcd
  rw [← hR] at hx
  change 6*f p ≤ R*((1+R/(16*W.s))*f (p-1)) at hx
  have hy : W.A i i * y (p-1) ≤ y p := by
    have hh := single_le_sum (s:=univ) (f:=fun r => W.A i r*(W.A^(p-1)) r W.j)
      (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
    rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    exact hh
  have he := pair (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at he

  have hs := W.hs
  have hpos : 0 < y (p-1) := by linarith only [he,ht,mul_nonneg hs.le hf]
  apply lt_of_mul_lt_mul_right _ hpos.le
  rcases le_total (f p) (R/16*f (p-1)) with hh|hh
  · linarith only [hy,ha,mul_le_mul_of_nonneg_left hh hs.le,
      congrArg (fun z => R*z) he,mul_pos hr ht,mul_nonneg (mul_pos hr hs).le hf]
  have hu := mul_le_mul_of_nonneg_left hx hs.le
  rw [show W.s*(R*((1+R/(16*W.s))*f (p-1))) = R*(W.s+R/16)*f (p-1) by field_simp] at hu
  linarith only [hy,ha,hu,mul_le_mul_of_nonneg_left hh hr.le,congrArg (fun z => R*z) he]

lemma looseThin {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hp8 : p ≤ 8) (hq : p < q) (hj : W.v p ∈ W.N q) :
    futureD W.A W.v p 8 < 36/100*R ∧ (W.suffix p).card ≤ 4 := by
  have ht := future_nn W.ha W.v p 8
  have hh := future_sq W.A W.v p 8
  have hd := W.heavy p (by omega) hp8
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have he := small_loss W.ha W.hd W.hl W.hs _ _ hp hq (W.neg p hp8) (W.inN.mp hj)
    a b c d hab hac had hbc hbd hcd
  rw [← hR] at he
  have hr := h.pos
  have hsmall : futureD W.A W.v p 8 < 36/100*R := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hn 2
    have hz : R^2 ≤ 8*((futureD W.A W.v p 8)^2+futureH W.A W.v p 8) := by
      linarith only [hsq,sq_nonneg R,hh]
    unfold HeavyDip at hd
    linarith only [hd,he,mul_nonneg ht (powers_nn W.ha p (W.v p) W.j),
      mul_le_mul_of_nonneg_right hz (powers_nn W.ha (p-1) (W.v p) W.j)]
  refine ⟨hsmall,?_⟩
  have hlight := W.looseLight h hp hq (W.v_in p hp8) hj
  have hsum := W.suffix_cost p
  rw [← Ioc_insert_left hp8,sum_insert (by simp)] at hsum
  change _ ≤ W.A (W.v p) (W.v p)+futureD W.A W.v p 8 at hsum
  by_contra! hn
  have hc : (W.suffix p)ᶜ.card ≤ 1 := by rw [card_compl]; simp; omega
  have hu : ∑ i ∈ (W.suffix p)ᶜ, W.A i i ≤ ρ := by
    refine le_trans (sum_le_sum (g := fun _ => ρ) (fun i _ => h.diag i)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by linarith only [h.rho]) (by exact_mod_cast hc)
  linarith only [hsmall,hlight,hsum,hu,h.small,hr,sum_add_sum_compl (W.suffix p)
    (fun i => W.A i i),W.tr]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset

end NLA.Statements.MF15
namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight) {R ρ : ℝ}

end NLA.Statements.MF15.Eight
namespace NLA.Statements.MF15.Eight
open Finset Matrix

lemma subsetVisitMass (W : Eight) (p : ℕ) (U : Finset (Fin 6)) (hU : U ⊆ W.suffix p) :
    2*(∑ x ∈ U, W.A x x) ≤
      (∑ m ∈ Icc p 8, W.D m) +
        ∑ x ∈ U.filter (fun x => ((Icc p 8).filter (fun m => W.v m = x)).card = 1), W.A x x := by
  classical
  let I := Icc p 8
  let B := W.suffix p
  let count := fun x => (I.filter (fun m => W.v m = x)).card
  have hmaps (m : ℕ) (hm : m ∈ I) : W.v m ∈ B := mem_image_of_mem W.v hm
  have hfib : (∑ m ∈ I, W.D m) = ∑ x ∈ B, (count x : ℝ)*W.A x x := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun x _ => ?_
    change (∑ m ∈ I.filter (fun m => W.v m = x), W.D m) = _
    calc
      _ = ∑ _m ∈ I.filter (fun m => W.v m=x), W.A x x :=
        sum_congr rfl (fun m hm => by unfold D; rw [(mem_filter.mp hm).2])
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hm (x : Fin 6) (hx : x ∈ U) : 1 ≤ count x := by
    obtain ⟨m,hm,he⟩ := mem_image.mp (hU hx)
    exact card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,he⟩⟩
  have hterm (x : Fin 6) (hx : x ∈ U) :
      2*W.A x x ≤ (count x : ℝ)*W.A x x + if count x = 1 then W.A x x else 0 := by
    by_cases he : count x = 1
    · simp [he,two_mul]
    simp only [ite_eq_right he,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2≤count x by have := hm x hx; omega)) (W.ha x x)
  have hsum := sum_le_sum hterm
  rw [← mul_sum,sum_add_distrib,← sum_filter] at hsum
  refine hsum.trans (add_le_add ?_ (le_refl _))
  change _ ≤ ∑ m ∈ I, W.D m
  rw [hfib]
  exact sum_le_sum_of_subset_of_nonneg hU (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (W.ha x x))

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

namespace Eight

end Eight
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
def SatPlace8 (W : Eight) (p : ℕ) : Prop := 2*(W.suffix p).card = 9-p
namespace SatPlace8
variable {W : Eight} {p : ℕ} (P : W.SatPlace8 p)
include P

lemma count {i : Fin 6} (hi : i ∈ W.suffix p) :
    ((Icc p 8).filter fun m => W.v m=i).card = 2 := by
  have hu (x) (_ : x ∈ W.suffix p) : ((Icc p 8).filter fun m => W.v m=x).card ≤ 2 := by
    refine le_trans (card_le_card (filter_subset_filter _ ?_)) (W.counts x)
    intro k hk
    exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
  by_contra h
  have hh := card_eq_sum_card_fiberwise (s:=Icc p 8) (f:=W.v) (t:=W.suffix p)
    (fun m hm => mem_image_of_mem W.v hm)
  have hlt := sum_lt_sum hu ⟨i,hi,lt_of_le_of_ne (hu i hi) h⟩
  rw [← hh,Nat.card_Icc,sum_const,smul_eq_mul,mul_comm] at hlt
  exact hlt.not_ge (le_of_eq P)

lemma pair {i : Fin 6} (hi : i ∈ W.suffix p) :
    ∃ k l, p ≤ k ∧ k < l ∧ l ≤ 8 ∧ W.v k=i ∧ W.v l=i := by
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp (P.count hi)
  have hk := mem_filter.mp (show k ∈ (Icc p 8).filter (fun m => W.v m=i) by rw [he]; simp)
  have hl := mem_filter.mp (show l ∈ (Icc p 8).filter (fun m => W.v m=i) by rw [he]; simp)
  obtain ⟨hka,hkb⟩ := mem_Icc.mp hk.1
  obtain ⟨hla,hlb⟩ := mem_Icc.mp hl.1
  rcases hkl.lt_or_gt with h|h
  · exact ⟨k,l,hka,h,hlb,hk.2,hl.2⟩
  exact ⟨l,k,hla,h,hkb,hl.2,hk.2⟩

lemma marked {m : ℕ} {i : Fin 6} (hi : i ∈ W.suffix p) (hm : i ∈ W.N m) :
    p ≤ m ∧ m ≤ 8 ∧ W.v m=i := by
  obtain ⟨k,l,hk,hkl,hl,he,hf⟩ := P.pair hi
  rcases twiceOnly8 hkl (show i ∈ W.N k from he ▸ W.v_in k (by omega))
      (hf ▸ W.v_in l hl) hm with rfl|rfl
  · exact ⟨hk,by omega,he⟩
  exact ⟨by omega,hl,hf⟩

lemma early {m : ℕ} (hm : m < p) : W.N m ⊆ (W.suffix p)ᶜ :=
  fun _ hn => mem_compl.mpr fun hi => hm.not_ge (P.marked hi hn).1

lemma later {m : ℕ} (h : p ≤ m) (hl : m ≤ p+1) (hu : m ≤ 8) :
    ∃ k, m < k ∧ k ≤ 8 ∧ W.v k = W.v m := by
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := P.pair (mem_image_of_mem W.v (mem_Icc.mpr ⟨h,hu⟩))
  refine ⟨b,?_,hb,eb⟩
  by_contra! hb'
  have ha' : a=p := by omega
  have he : b=a+1 := by omega
  exact W.different a (by omega) (he ▸ eb.trans ea.symm)

lemma cost :
    2*∑ i ∈ W.suffix p, W.A i i ≤ ∑ k ∈ Icc p 8, W.D k := by
  have hh := W.subsetVisitMass p (W.suffix p) (Subset.refl _)
  have hn : (W.suffix p).filter (fun x => ((Icc p 8).filter (fun m => W.v m = x)).card = 1) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hx,he⟩
    rw [P.count hx] at he
    contradiction
  rwa [hn,sum_empty,add_zero] at hh
end SatPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset
variable (W : Eight)

def freshLevel8 (k : ℕ) : Prop := ∃ r ∈ W.N k, ∀ m < k, r ∉ W.N m

lemma freshDirect8 {p k : ℕ} (hp : 3 ≤ p) (hk : k ≤ p) (hk' : p ≤ k+2)
    {i : Fin 6} (hi : W.N p = {i}) (ht : i ∈ W.N (p+2)) : W.freshLevel8 k := by
  obtain ⟨r,hr,_,hf⟩ := W.backwardAny8 (L:=2) (.inl rfl) hp hk hk' hi ht
  exact ⟨r,hr,hf⟩

lemma freshTwice8 {p q k : ℕ} (hq : 3 ≤ q) (hqp : q ≤ p) (hpq : p ≤ q+2)
    (hkq : k ≤ q) (hqk : q ≤ k+2) {i j : Fin 6}
    (hi : W.N p = {i}) (hit : i ∈ W.N (p+2)) (hj : W.N q = {j}) : W.freshLevel8 k := by
  obtain ⟨r,hr,_,hf⟩ := W.backwardTwice8 hq hqp hpq hkq hqk hi hit hj
  exact ⟨r,hr,hf⟩

lemma freshCount8 {B : Finset (Fin 6)} {p : ℕ} (hb : ∀ k < p, W.N k ⊆ B)
    (hf : ∀ k < p, 2 ≤ k → W.freshLevel8 k) : p ≤ B.card := by
  have h (k : ℕ) (hk : k ∈ range p) : ∃ r ∈ W.N k, ∀ m < k, r ∉ W.N m := by
    have hkp := mem_range.mp hk
    rcases (show k=0 ∨ k=1 ∨ 2 ≤ k by omega) with rfl|rfl|hh
    · exact ⟨_,W.v_in 0 (by decide),by intro m hm; omega⟩
    · refine ⟨_,W.v_in 1 (by decide),fun m hm hn => ?_⟩
      rw [show m=0 by omega] at hn
      exact W.near hn (W.v_in 1 (by decide))
    exact hf k hkp hh
  choose! f h1 h2 using h
  have hi : Set.InjOn f ↑(range p) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with hl|hl|hl
    · exact (h2 b hb a hl (he ▸ h1 a ha)).elim
    · exact hl
    exact (h2 a ha b hl (he.symm ▸ h1 b hb)).elim
  have hh : (range p).image f ⊆ B := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact hb k (mem_range.mp hk) (h1 k hk)
  have hm := card_le_card hh
  rwa [card_image_of_injOn hi,card_range] at hm

lemma shortFresh8 (P : W.SatPlace8 5) (h2 : W.freshLevel8 2)
    (h3 : W.freshLevel8 3) (h4 : W.freshLevel8 4) : False := by
  have hc := W.freshCount8 (B:=(W.suffix 5)ᶜ) (p:=5) (fun _ hk => P.early hk)
    (fun k hk hl => by interval_cases k <;> assumption)
  rw [card_compl,Fintype.card_fin] at hc
  unfold SatPlace8 at P
  omega

lemma deepUnique8 {z y : Fin 6} {R : ℝ}
    (D : W.WideFrame8 (W.suffix 5) z y R)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k)
    (three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k)
    {p j : ℕ} (P : W.FirstPair8 p j) (hp : p=4 ∨ p=5) :
    False := by
  let B := W.suffix 5
  let U := W.N 3 ∩ B
  have hb : W.v 3 ∉ B := by
    intro h
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    exact three l (by omega) h2 (e ▸ W.v_in l h2)
  have ht : ¬ U.card ≤ 1 := by
    intro h
    refine D.close hb h (two 4 (by decide) (by decide)) ?_
    intro r hr
    obtain ⟨l,hl,e⟩ := mem_image.mp (mem_inter.mp hr).2
    obtain ⟨hl,hu⟩ := mem_Icc.mp hl
    exact ⟨l,hl,hu,e ▸ W.v_in l hu⟩
  have hB : B.card=3 := D.card
  have hne (x) (hx : x ∈ B) (hn : x ∉ W.N 3) (r) (hr : r ∈ B) (hrx : r ≠ x) :
      r ∈ W.N 3 := by
    by_contra h
    have hu : insert r (insert x U) ⊆ B := insert_subset hr
      (insert_subset hx inter_subset_right)
    have hc := card_le_card hu
    rw [card_insert_of_notMem (by simp [hrx,U,h]),card_insert_of_notMem (by simp [U,hn]),hB] at hc
    omega
  obtain ⟨h1,h2,hout⟩ := D.start hb
  have h4 : W.v 4 ∉ B := by
    intro h4
    have hn : W.v 4 ∉ W.N 3 := fun hh => W.near hh (W.v_in 4 (by decide))
    have hi : Set.InjOn W.v ↑(Icc 5 8) := by
      intro k hk l hl e
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
      have hi : W.v k ∈ B := mem_image_of_mem W.v hk
      have hi' : W.v k ∈ W.N l := e.symm ▸ W.v_in l hl2
      by_cases he : W.v k = W.v 4
      · have hh := twiceOnly8 (by omega : 4 < k) (he.symm ▸ W.v_in 4 (by decide) :
          W.v k ∈ W.N 4) (W.v_in k hk2) hi'
        omega
      have hh := twiceOnly8 (by omega : 3 < k) (hne _ h4 hn _ hi he) (W.v_in k hk2) hi'
      omega
    unfold B suffix at hB
    rw [card_image_of_injOn hi,Nat.card_Icc] at hB
    omega
  have hp' : p=5 := by
    rcases hp with rfl|rfl
    · exact (h4 (mem_image.mpr ⟨j,mem_Icc.mpr ⟨P.lt,P.hi⟩,P.eq⟩)).elim
    rfl
  subst p
  have hj := P.lt
  have hj' := P.hi
  have h5 := W.v_in 5 (by decide)
  have ht5 : W.v 5 ∈ W.N j := P.eq ▸ W.v_in j hj'
  have hn : W.v 5 ∉ W.N 3 := by
    intro hh
    have := twiceOnly8 hj h5 ht5 hh
    omega
  have hv : W.v 5 ∈ B := mem_image_of_mem W.v (by decide : 5 ∈ Icc 5 8)
  have h1' : W.v 4 = W.v 1 := by
    have hh := mem_compl.mpr h4
    unfold B at hh
    rw [hout,mem_insert,mem_insert,mem_singleton] at hh
    exact hh.resolve_right (fun h => h.elim (fun e => two 4 (by decide) (by decide)
      (e ▸ W.v_in 4 (by decide))) (W.different 3 (by decide)))
  have he : W.N 5 = {W.v 5} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ h5⟩
    by_contra h
    have hr' : r ∈ B := by
      by_contra hh
      have ht := mem_compl.mpr hh
      unfold B at ht
      rw [hout,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact W.near (W.v_in 4 (by decide)) (h1'.symm ▸ hr)
      · exact two 5 (by decide) (by decide) hr
      exact three 5 (by decide) (by decide) hr
    have h3 := hne _ hv hn _ hr' h
    obtain ⟨l,hl,e⟩ := mem_image.mp hr'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hl
    have hh := twiceOnly8 (by decide : 3 < 5) h3 hr (e ▸ W.v_in l hu : r ∈ W.N l)
    exact h (e.symm.trans (congrArg W.v (by omega)))
  have h6 : j ≠ 6 := by rintro rfl; exact W.near h5 ht5
  obtain ⟨r,hr,_,hf⟩ := W.backwardAny8 (L:=j-5) (by omega) (by omega)
    (by decide : 4 ≤ 5) (by omega) he (by rwa [Nat.add_sub_of_le hj.le])
  have ho : r ∉ B := by
    intro hh
    have hr5 : r ≠ W.v 5 := fun e => W.near hr (e.symm ▸ h5)
    exact W.near (hne _ hv hn _ hh hr5) hr
  have hh := mem_compl.mpr ho
  unfold B at hh
  rw [hout,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · exact hf 1 (by decide) (W.v_in 1 (by decide))
  · exact hf 2 (by decide) (W.v_in 2 (by decide))
  exact hf 3 (by decide) (W.v_in 3 (by decide))

lemma thinSuffix8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k)
    (three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k)
    {p j : ℕ} (P : W.FirstPair8 p j) (hp : p=4 ∨ p=5)
    (hb : (W.suffix 5).card=3) :
    ∃ t ∈ W.suffix 5, ¬ W.TwiceFrom8 t ∧ t ∉ W.N 3 ∧ t ∉ W.N 4 ∧
      ∀ k ∈ Icc 5 8, ∀ l ∈ Icc 5 8, W.v k=t → W.v l=t → k=l := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  obtain ⟨t,ht,hn⟩ : ∃ t ∈ W.suffix 5, ¬ W.TwiceFrom8 t := by
    by_contra! hf
    exact W.deepUnique8 (z:=z) (y:=y) (R:=R)
      ⟨hb,(W.wideMass8 P hp hb h).le,hf,hz,hy,hy',hR⟩ two three P hp
  obtain ⟨k,hk,he⟩ := mem_image.mp ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hi : t ∈ W.N k := he ▸ W.v_in k hu
  refine ⟨t,ht,hn,fun hx => hn ⟨3,k,by decide,by omega,hu,hx,hi⟩,
    fun hx => hn ⟨4,k,by decide,hl,hu,hx,hi⟩,?_⟩
  intro r hr l hll e e'
  obtain ⟨h1,h2⟩ := mem_Icc.mp hr
  obtain ⟨h3,h4⟩ := mem_Icc.mp hll
  have hr' : t ∈ W.N r := e ▸ W.v_in r h2
  have hl' : t ∈ W.N l := e' ▸ W.v_in l h4
  rcases lt_trichotomy r l with h|h|h
  · exact (hn ⟨r,l,by omega,h,h4,hr',hl'⟩).elim
  · exact h
  exact (hn ⟨l,r,by omega,h,h2,hl',hr'⟩).elim
end NLA.Statements.MF15.Eight
