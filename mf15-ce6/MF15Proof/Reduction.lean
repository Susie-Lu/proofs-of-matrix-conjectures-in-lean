import MF15Proof.SmallShift

/-! Exclude every later dip of the second selected row and reduce the theorem to the remaining shifts.
Close the four-row geometry beginning at level three. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix

set_option maxHeartbeats 1800000 in
theorem noLooseTwo (W : Eight) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) : W.v 2 ∉ W.N q := by
  classical
  intro hj
  obtain ⟨R,ρ,h,hc,hsq,_,hw⟩ := W.shiftWitness
  have hret (k : ℕ) (hk : 2 < k) (hm : k ≤ 8) := W.noReturnTwo hk hm
  let i := W.v 2
  let B := W.suffix 2
  let C := B.erase i
  let T := futureD W.A W.v 2 8
  let H := futureH W.A W.v 2 8
  have hi : i ∈ B := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)

  have hfresh : i ∉ W.N 0 := fun hn => (W.inN.mp hn).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.neg 2 (by decide)) (W.inN.mp hj) hq.ne 0 (by decide) (by omega))
  have hd : 6*W.A i i < R := W.looseLight h le_rfl hq (W.v_in 2 (by decide)) hj
  obtain ⟨hTlt,hcard⟩ := W.looseThin h le_rfl (by decide) hq hj
  change T < 36/100*R at hTlt
  have hTsum : T = ∑ k ∈ Icc 3 8, W.D k := by
    unfold T futureD D
    congr 1
  have hsum (B' : Finset (Fin 6)) : ∑ x ∈ B', W.A x x + ∑ x ∈ B'ᶜ, W.A x x = 1 := by
    rw [sum_add_sum_compl B',W.tr]
  obtain ⟨hfour,w,hw1,hw2⟩ := W.twoShape hcard
  have hi1 : W.hits i = 1 := by
    unfold hits
    have hh : (Icc 2 8).filter (fun m => W.v m=i) = {2} := by
      ext m
      simp only [mem_filter,mem_Icc,mem_singleton]
      constructor
      · rintro ⟨⟨hm1,hm2⟩,he⟩
        by_contra hn
        exact hret m (by omega) hm2 he
      · rintro rfl
        exact ⟨by decide,rfl⟩
    rw [hh,card_singleton]
  have hwi : w=i := by
    by_contra hn
    have hh := hw2 i (mem_erase.mpr ⟨Ne.symm hn,hi⟩)
    omega
  have hmaps (k : ℕ) (hk : k ∈ Icc 3 8) : W.v k ∈ C := by
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact mem_erase.mpr ⟨hret k (by omega) hk2, mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hk2⟩)⟩
  have hcount (x : Fin 6) (hx : x ∈ C) : ((Icc 3 8).filter (fun k => W.v k = x)).card = 2 := by
    have hxi : x≠i := (mem_erase.mp hx).1
    have hh : (Icc 3 8).filter (fun k => W.v k = x) = (Icc 2 8).filter (fun k => W.v k = x) := by
      ext k
      simp only [mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨hk1,hk2⟩,he⟩
        exact ⟨⟨by omega,hk2⟩,he⟩
      · rintro ⟨⟨hk1,hk2⟩,he⟩
        have hn : k≠2 := by rintro rfl; exact hxi he.symm
        exact ⟨⟨by omega,hk2⟩,he⟩
    rw [hh]
    have hle : W.hits x ≤ 2 := by
      refine (card_le_card (filter_subset_filter _ ?_)).trans (W.counts x)
      intro k hk
      exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
    have hgt := hw2 x (hwi.symm ▸ hx)
    change W.hits x = 2
    omega
  have hpair (x : Fin 6) (hx : x ∈ C) :
      ∃ p q, 3 ≤ p ∧ p < q ∧ q ≤ 8 ∧ x ∈ W.N p ∧ x ∈ W.N q := by
    obtain ⟨p,q,hp,hq,hne⟩ := one_lt_card_iff.mp
      (show 1 < ((Icc 3 8).filter (fun k => W.v k=x)).card by rw [hcount x hx]; decide)
    obtain ⟨hp,hpe⟩ := mem_filter.mp hp
    obtain ⟨hq,hqe⟩ := mem_filter.mp hq
    obtain ⟨hp1,hp2⟩ := mem_Icc.mp hp
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨p,q,hp1,h,hq2,hpe ▸ W.v_in p hp2,hqe ▸ W.v_in q hq2⟩
    exact ⟨q,p,hq1,h,hp2,hqe ▸ W.v_in q hq2,hpe ▸ W.v_in p hp2⟩
  have hmass : ∑ x ∈ B, W.A x x ≤ 36/100*R := by
    have ht' : T = ∑ x ∈ C, (2:ℝ)*W.A x x := by
      rw [hTsum, ← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun x hx => ?_
      rw [show ∑ k ∈ (Icc 3 8).filter (fun k => W.v k=x), W.D k =
        ∑ _k ∈ (Icc 3 8).filter (fun k => W.v k=x), W.A x x from
        sum_congr rfl (fun k hk => by unfold D; rw [(mem_filter.mp hk).2])]
      rw [sum_const,hcount x hx]
      norm_num [nsmul_eq_mul]
    rw [← add_sum_erase _ _ hi]
    rw [← mul_sum] at ht'
    linarith only [ht',hTlt,hd,h.pos]
  have hnoEarly (x : Fin 6) (hx : x ∈ C) {m : ℕ} (hm : m < 3) : x ∉ W.N m := by
    obtain ⟨p,q,hp,hpq,hq,h1,h2⟩ := hpair x hx
    exact fun h0 => (W.inN.mp h0).not_ge (no_third W.ha W.hd W.hl W.hs
      (W.inN.mp h1) (W.inN.mp h2) hpq.ne m (by omega) (by omega))
  have hzero (x : Fin 6) (hx : x ∈ W.N 0) : x ∉ B := by
    intro hxb
    by_cases hxi : x=i
    · exact hfresh (show i ∈ W.N 0 from hxi ▸ hx)
    exact hnoEarly x (mem_erase.mpr ⟨hxi,hxb⟩) (by decide) hx
  have hone (x : Fin 6) (hx : x ∈ W.N 1) : x ∉ B := by
    intro hxb
    by_cases hxi : x=i
    · exact W.near (show i ∈ W.N 1 from hxi ▸ hx) (W.v_in 2 (by decide))
    exact hnoEarly x (mem_erase.mpr ⟨hxi,hxb⟩) (by decide) hx
  have hne : W.v 0 ≠ W.v 1 := (W.different 0 (by decide)).symm
  have hout : Bᶜ = {W.v 0,W.v 1} := by
    symm
    have hh0 : W.v 0 ∈ Bᶜ := mem_compl.mpr (hzero _ (W.v_in 0 (by decide)))
    have hh1 : W.v 1 ∈ Bᶜ := mem_compl.mpr (hone _ (W.v_in 1 (by decide)))
    refine eq_of_subset_of_card_le (insert_subset hh0 (singleton_subset_iff.mpr hh1)) ?_
    rw [card_compl,hfour,card_pair hne]
    decide
  have h02 (x : Fin 6) (hx : x ∈ W.N 0) : x=W.v 0 := by
    have ho := mem_compl.mpr (hzero x hx)
    rw [hout,mem_insert,mem_singleton] at ho
    rcases ho with h|h
    · exact h
    exact (W.near (h ▸ hx) (W.v_in 1 (by decide))).elim
  have h12 (x : Fin 6) (hx : x ∈ W.N 1) : x=W.v 1 := by
    have ho := mem_compl.mpr (hone x hx)
    rw [hout,mem_insert,mem_singleton] at ho
    rcases ho with h|h
    · exact (W.near (W.v_in 0 (by decide)) (h ▸ hx)).elim
    exact h
  have hN0 : (W.N 0).card ≤ 1 := card_le_one.mpr fun x hx y hy => (h02 x hx).trans (h02 y hy).symm
  have hN1 : (W.N 1).card ≤ 1 := card_le_one.mpr fun x hx y hy => (h12 x hx).trans (h12 y hy).symm
  have hD : 1-36/100*R ≤ W.D 0+W.D 1 := by
    have hh := hsum B
    rw [hout,sum_pair hne] at hh
    unfold D
    linarith only [hh,hmass]

  have hN2 : (W.N 2).card ≤ 1 := by
    have uniq (x : Fin 6) (hx : x ∈ W.N 2) : x = i := by
      by_contra he
      by_cases hxb : x ∈ B
      · exact hnoEarly x (mem_erase.mpr ⟨he,hxb⟩) (by decide) hx
      have hh := mem_compl.mpr hxb
      rw [hout,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact (W.wideGain h hsq hD hN0 hN1).1 hx
      exact W.near (W.v_in 1 (by decide)) hx
    exact card_le_one.mpr fun x hx y hy => (uniq x hx).trans (uniq y hy).symm
  have hs : W.s < 4/5*R := by
    by_contra! hs
    obtain ⟨x,hx,hdx⟩ := W.lowPredecessor h hw hs le_rfl hq hm (W.v_in 2 (by decide)) hj hN2
    rw [h12 x hx] at hdx
    change W.A (W.v 0) (W.v 0)+W.A (W.v 1) (W.v 1) ≥ _ at hD
    linarith only [hD,hdx,h.diag (W.v 0),h.small]
  have hN3 (x : Fin 6) (hx : x ∈ W.N 3) : x = W.v 3 := by
    by_cases hxb : x ∈ B
    · have hxi : x≠i := fun hx' => W.near (W.v_in 2 (by decide)) (show i ∈ W.N 3 from hx' ▸ hx)
      have hxc := mem_erase.mpr ⟨hxi,hxb⟩
      obtain ⟨p,q,hp,hq,hne⟩ := one_lt_card_iff.mp
        (show 1 < ((Icc 3 8).filter (fun k => W.v k=x)).card by rw [hcount x hxc]; decide)
      obtain ⟨hp,hpe⟩ := mem_filter.mp hp
      obtain ⟨hq,hqe⟩ := mem_filter.mp hq
      by_contra hn
      have hpn : x ∈ W.N p := hpe ▸ W.v_in p (mem_Icc.mp hp).2
      have hqn : x ∈ W.N q := hqe ▸ W.v_in q (mem_Icc.mp hq).2
      exact (W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs
        (W.inN.mp hpn) (W.inN.mp hqn) hne 3
        (fun e => hn (e ▸ hpe.symm)) (fun e => hn (e ▸ hqe.symm)))
    have hh := mem_compl.mpr hxb
    rw [hout,mem_insert,mem_singleton] at hh
    have hlarge : W.s ≤ W.A x x := by
      rcases hh with rfl|rfl
      · change W.s ≤ W.D 0
        linarith only [hs,hD,h.small,show W.D 1≤ρ from h.diag _,h.pos]
      change W.s ≤ W.D 1
      linarith only [hs,hD,h.small,show W.D 0≤ρ from h.diag _,h.pos]
    have hx1 : x∈W.N 1 := Classical.byContradiction fun hh => (W.fresh_lt (m:=1) hx hh).not_ge hlarge
    exact False.elim ((W.wideGain h hsq hD hN0 hN1).2.1 (h12 x hx1 ▸ hx))
  have hcard3 : (W.N 3).card ≤ 1 := card_le_one.mpr fun x hx y hy => (hN3 x hx).trans (hN3 y hy).symm
  have h3C := hmaps 3 (by decide)
  obtain ⟨p,q,hp,hpq,hq,h1,h2⟩ := hpair (W.v 3) h3C
  exact (W.wideThird h hsq hc hD hN0 hN1 (lt_of_le_of_lt hp hpq) hq h2).not_ge hcard3

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset

theorem level_eight_if {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}
    (hclose : Eight → False)
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ k, 0 < l k) (s : ℝ) (hs : 0 < s) (i j : Fin 6) : 0 ≤ lev S l s (8+1) i j := by
  let T := ∑ k, l k
  have hn : 0 ≤ T := sum_nonneg fun k _ => hd.2.1 k
  rcases hn.eq_or_lt with h|h
  · have hz (k) : l k = 0 := le_antisymm
      ((single_le_sum (f := l) (fun k _ => hd.2.1 k) (mem_univ k)).trans h.ge) (hd.2.1 k)
    rw [lev,spec_apply]
    simp [hz]
  let c := T⁻¹
  have hc : 0 < c := inv_pos.mpr h
  have hnorm : ∑ k, c*l k = 1 := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ h.ne'
  have hd' : IsNonnegDiagonalization (c • A) S (fun k => c*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => c * l k) = c • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (c • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hpos : 0 ≤ lev S (fun k => c*l k) (c*s) (8+1) i j := by
    by_contra! hn0
    obtain ⟨W,_⟩ := make_eight hn' hd' (fun i => mul_pos hc (hl i)) (mul_pos hc hs) hnorm hn0
    exact hclose W
  have heq : lev S (fun k => c*l k) (c*s) (8+1) i j = c^8 * lev S l s (8+1) i j := by
    rw [lev,lev,spec_apply,spec_apply,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add,mul_pow,pow_succ c, mul_assoc (c^8), mul_div_assoc (c^8), mul_div_mul_left _ _ hc.ne']
    ring
  rw [heq] at hpos
  exact nonneg_of_mul_nonneg_right hpos (pow_pos hc _)

theorem eight_if (hclose : Eight → False) : CE6UpperFrom 8000 := by
  unfold CE6UpperFrom
  norm_num
  refine ⟨by norm_num, ?_⟩
  intro A hA t ht S l hd i j
  apply shift_limit hd.2.1 t (by linarith) i j
  intro e he
  let B := A + e • (1 : Matrix (Fin 6) (Fin 6) ℝ)
  have hb : ∀ i j, 0 ≤ B i j := by
    intro i j
    simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simpa using (by first | exact add_nonneg (hA.1 i j) he.le | exact hA.1 i j)
  have hd' := shifted_diag hd he
  exact power_tail hb hd' 8 (level_eight_if hclose hb hd' (fun k => add_pos_of_nonneg_of_pos (hd.2.1 k) he))
    t (by norm_num; linarith) i j

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset

theorem eight_from_remaining
    (hclose : ∀ (W : Eight) (z y : Fin 6),
      (∀ i, W.l i ≤ W.l z) →
      (y ∈ univ.erase z) →
      (∀ i ∈ univ.erase z, W.l i ≤ W.l y) →
      6/100*(∑ i ∈ (univ.erase z).erase y,W.l i) < W.s →
      (∀ q, 2 < q → q ≤ 8 → W.v 2 ∉ W.N q) → False) :
    CE6UpperFrom 8000 := by
  apply eight_if
  intro W
  obtain ⟨z,hz0,hz⟩ := exists_max_image univ W.l univ_nonempty
  have hn : (univ.erase z : Finset (Fin 6)).Nonempty := card_pos.mp (by simp)
  obtain ⟨y,hy,hym⟩ := exists_max_image (univ.erase z) W.l hn
  have hzm (i) := hz i (mem_univ i)
  exact hclose W z y hzm hy hym (W.aboveTiny hzm hy hym)
    (fun q hq1 hq2 => W.noLooseTwo hq1 hq2)

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma blockDet8 {w u a z y : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (he : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hm : 1-0.36*R ≤ W.A w w+W.A u u)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.TwiceFrom8 i) :
    0 < W.blockE8 w u a ∧ 0 < W.detOut w u a ∧ W.detOut w u a ≤ W.A w w*W.blockE8 w u a := by
  let Q : Finset _ := {w,u,a}
  let T := W.A w w+W.A u u+W.A a a
  have h : W.Spectral R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').1
  have hl : W.SquareLow R := he.symm ▸ (W.duoAt hz hy hy').2.2.2.1
  have hb : Qᶜ.card = 3 := by rw [card_compl,Fintype.card_fin]; simp [Q,hwu,hwa,hua]
  obtain ⟨h2,h3⟩ := W.blockCharges8 hb h hl hc
  rw [compl_compl] at h2 h3
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm,add_sum_erase _ W.l hy]
  have hw : W.l y+0.64*R ≤ W.A w w := by linarith only [hn,hm,h.diag u]
  have hr := hw.trans (h.diag w)
  have hx : R/4 ≤ W.l y := by linarith only [hn,h.small]
  have ht : 1-0.36*R ≤ T := by unfold T; linarith only [hm,W.ha a a]
  have ht' : 0 ≤ T := by unfold T; exact add_nonneg (add_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  obtain ⟨hu,hS,hE,hF⟩ := W.blockData8 hwu hwa hua
  have hp := W.wingSpectralDet8 hy (hz y) hy' he.symm hr hx h.pos
    (show 1-36/100*R ≤ T by linarith only [ht])
  have hlower : 0 < W.detOut w u a := by
    change 6*W.detOut w u a = T^3-3*T*inside9 W.A Q+2*W.triSum Q Q Q at hF
    change inside9 W.A Q ≤ _ at hS
    linarith only [hp,h3,hF,mul_le_mul_of_nonneg_left hS ht']
  have hupp := W.blockSpectralUpper8 hy hz he.symm hr hx h.pos ht hu h2 (W.cutCube Q)
  have hm' : W.detOut w u a ≤ (W.l y+0.64*R)*W.blockE8 w u a := by
    unfold T Q at hupp
    linarith only [hupp,hF,congrArg (fun r : ℝ => (W.l y+0.64*R)*r) hE]
  have hE' : 0 < W.blockE8 w u a := pos_of_mul_pos_right (hlower.trans_le hm')
    (add_nonneg (W.hl _).le (mul_nonneg (by norm_num) h.pos.le))
  exact ⟨hE',hlower,hm'.trans (mul_le_mul_of_nonneg_right hw hE'.le)⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.WingPlace8
open Finset Matrix
variable {W : Eight} {w a : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ}
  (P : W.WingPlace8 w a j z y R)
include P
lemma early {m : ℕ} (hm : m ≤ 2) {r : Fin 6} (hr : r ∈ W.N m)
    (hb : r ∈ W.suffix 3) : r=a ∧ m=1 := by
  have he : r=a := by
    by_contra h
    by_cases ho : W.TwiceFrom8 r
    · obtain ⟨p,q,hp,hq,_,h1,h2⟩ := ho
      have := twiceOnly8 hq h1 h2 hr
      omega
    exact (P.alone hb h ho).2 m (by omega) hr
  subst r
  obtain ⟨k,hk,_,hk'⟩ := P.hit hb
  have := twiceOnly8 (by omega : 1 < k) P.ha hk' hr
  exact ⟨rfl,by omega⟩

lemma support {m : ℕ} (hm : m ≤ 2) : W.N m ⊆ {W.v 2,w,a} := by
  intro r hr
  rw [mem_insert,mem_insert,mem_singleton]
  by_cases hb : r ∈ W.suffix 3
  · exact .inr (.inr (P.early hm hr hb).1)
  exact (P.outside hb).imp_right Or.inl

lemma second : W.N 2 = {W.v 2} := by
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 2 (by decide)⟩
  have hb : r ∉ W.suffix 3 := fun h => absurd (P.early le_rfl hr h).2 (by decide)
  exact (P.outside hb).resolve_right (fun e => W.near hr (e.symm ▸ P.hw))

lemma gain :
    let u := W.v 2
    let D := W.A w w+W.A u u-W.l z
    0.89*R ≤ D ∧ 1.25*R-1.5*W.s ≤ D ∧ D ≤ W.A u u ∧
      D*(W.s*(-W.col8 2 u)) ≤ W.col8 4 u := by
  intro u D
  have h := P.spectral
  have hu : u ∈ W.N 2 := W.v_in 2 (by decide)
  have he : w ≠ u := fun e => W.near hu (e ▸ P.hw)
  have hl : 0.89*R ≤ D := by
    unfold D u
    linarith only [P.F.pairMass h he P.hw' P.out2,h.small]
  have hf : W.v 3 ∉ W.N 1 := by
    intro hn
    have ht := twiceOnly8 P.F.hj (W.v_in 3 (by decide))
      (show W.v 3 ∈ W.N j from P.F.he ▸ W.v_in j P.F.hm) hn
    have := P.F.hj
    omega
  have hx : 1.25*R-1.5*W.s ≤ D := by
    unfold D u
    linarith only [ReturnFrame8.freshSuffixMass (m:=0) P.F he P.hw' P.out2 hf,h.small]
  refine ⟨hl,hx,by unfold D; linarith only [h.diag w],?_⟩
  refine W.coupledGain h (m:=1) (v:=u) (x:=w) hu (by rw [P.second,card_singleton])
    he (by unfold D; linarith) (by linarith only [hl,h.pos]) ?_
  intro r hr hn
  have hb : r ∈ W.suffix 3 := by
    by_contra ho
    have e := (P.outside ho).resolve_right hn
    exact W.near hu (by change W.v 2 ∈ W.N 3; rwa [← e])
  obtain ⟨k,hk,_,ht⟩ := P.hit hb
  exact ⟨k,hk,ht⟩
end NLA.Statements.MF15.Eight.WingPlace8

namespace NLA.Statements.MF15.Eight
open Finset Matrix
lemma wingCost8 {R s D : ℝ} (hr : 0 < R) (hs : 0.06*R ≤ s)
    (h1 : 0.89*R ≤ D) (h2 : 1.25*R-1.5*s ≤ D) :
    R^3/16+s*(R^2/12) ≤ s*D^2 := by
  have hp : 0 < s := by linarith
  rcases le_total s (0.1*R) with h|h
  · have hd : 1.1*R ≤ D := by linarith only [h,h2]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hp.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hp.le,
    mul_le_mul_of_nonneg_right h (sq_nonneg R),pow_pos hr 3]

namespace WingPlace8
variable {W : Eight} {w a : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ}
  (P : W.WingPlace8 w a j z y R)
include P

lemma noAlone {x : Fin 6} (h4 : W.N 4 = {x}) {L : ℕ} (hl : L=2 ∨ L=3)
    {γ : ℝ} (hb : W.col8 (4+L) x < γ*(-W.col8 4 x))
    (hm : (W.A^L) x x + γ ≤ W.s*(W.A w w+W.A (W.v 2) (W.v 2)-W.l z)^(L-1)) : False := by
  let u := W.v 2
  let D := W.A w w+W.A u u-W.l z
  have hu := P.out2
  have h4x : x ∈ W.N 4 := by simp [h4]
  have he : u ≠ x := by rintro rfl; exact P.two 4 (by decide) (by decide) h4x
  obtain ⟨hd,_,huu,hg⟩ := P.gain
  have hp : 0 < D := by unfold D u; linarith only [hd,P.spectral.pos]
  have hs := W.hs
  have hx : 0 < -W.col8 4 x := neg_pos.mpr (W.inN.mp h4x)
  have h0 : 0 < -W.col8 2 u := neg_pos.mpr (W.inN.mp (W.v_in 2 (by decide)))
  have hpad : (W.A^2) x u * D^(L-2) ≤ (W.A^L) x u := by
    simpa only [Nat.add_sub_of_le (show 2 ≤ L by omega)] using
      W.returnPad8 (t:=x) hp.le huu (L-2)
  have hmul := mul_le_mul hpad hg (mul_pos hp (mul_pos hs h0)).le (powers_nn W.ha _ _ _)
  have hh := W.excursionKeep8 h4 (H:={u}) (by simp [he.symm]) L x
  rw [sum_singleton] at hh
  have hx' : -W.col8 4 x ≤ (W.A^2) x u*(-W.col8 2 u) := W.freshOne (k:=2) P.second x
  change (W.A^L) x x + γ ≤ W.s*D^(L-1) at hm
  have hcost := (mul_le_mul_of_nonneg_right hm hx.le).trans
    (mul_le_mul_of_nonneg_left hx' (by positivity))
  change (W.A^2) x u * D^(L-2) * (D*(W.s*(-W.col8 2 u))) ≤ (W.A^L) x u * W.col8 4 u at hmul
  rw [show L-1=L-2+1 by omega,pow_succ] at hcost
  linarith only [hmul,hh,hcost,hb]

lemma twice {x : Fin 6} (hx : x ∈ W.suffix 3) (hxa : x ≠ a) : W.TwiceFrom8 x := by
  by_contra ho
  have h4 := (P.alone hx hxa ho).1
  obtain ⟨k,L,hk,hu,hl,he⟩ := P.double
  have ht : W.v k ∈ W.N (k+L) := he ▸ W.v_in (k+L) hu
  have hsingle := P.single hx hxa ho (by omega : 4 ≤ k) (by omega)
  obtain ⟨hd,hd',_,_⟩ := P.gain
  have hs := W.hs
  have hr := P.spectral.pos
  rcases hl with rfl|rfl
  · obtain ⟨hc,r,hr',_,hb,hw⟩ := W.backwardReturn8 P.hz P.hy P.hR (by omega : 3 ≤ k)
      (by omega : k-4 ≤ 2) (Nat.add_sub_of_le (by omega : 4 ≤ k)) hsingle ht
    rw [h4,mem_singleton] at hr'
    subst r
    refine P.noAlone h4 (.inl rfl) hb ?_
    rw [show 2-1=1 by decide,pow_one]
    linarith only [hc,(hw.2 (by decide)).1,mul_le_mul_of_nonneg_left hd hs.le,mul_pos hs hr]
  obtain ⟨r,hr',hb,hw⟩ := W.wingPredecessor8 P.hz P.hy P.hR (by omega : 4 ≤ k)
    (by decide : 3 ≤ 4) (by omega : k-4 ≤ 3) (Nat.add_sub_of_le (by omega : 4 ≤ k)) hsingle ht
  rw [h4,mem_singleton] at hr'
  subst r
  refine P.noAlone h4 (.inr rfl) hb ?_
  have hc := (W.mixLoop P.spectral (m:=k-3) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 3 ≤ k)]; exact W.v_in k (by omega))
    (by omega : k-3+3 < k+3) ht).2
  rw [show (3:ℕ)-1=2 by decide]
  linarith only [hc,hw,wingCost8 hr P.hs hd hd']
end WingPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
lemma blockClose8 {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ}
    (F : W.ReturnFrame8 3 j)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) (hs : 0.06*R ≤ W.s)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k) : False := by
  obtain ⟨w,a,P⟩ := wingExists8 F hz hy hy' hR hs two
  have hwu : w ≠ W.v 2 := fun e => W.near (W.v_in 2 (by decide)) (e ▸ P.hw)
  have hwa : w ≠ a := fun e => P.hw' (e.symm ▸ P.ha')
  have hua : W.v 2 ≠ a := fun e => P.out2 (e.symm ▸ P.ha')
  have hc : ∀ i ∈ ({w,W.v 2,a} : Finset (Fin 6))ᶜ, W.TwiceFrom8 i := by
    intro i hi
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi
    refine P.twice ?_ hi.2.2
    exact Classical.byContradiction fun h => (P.outside h).elim hi.2.1 hi.1
  obtain ⟨he,hf,hb⟩ := W.blockDet8 hwu hwa hua hz hy hy' hR
    (F.pairMass P.spectral hwu P.hw' P.out2) hc
  apply W.blockSign8 hwu hwa hua he.le hf hb _ P.hw
  intro m hm
  rw [insert_comm]
  exact P.support hm
end NLA.Statements.MF15.Eight
