import MF15Proof.LongReturns

/-! A fresh dip controls both endpoints and the future diagonal cost.
Exclude repeated visits using predecessor diagonals. -/

namespace NLA.Statements.MF15
open Finset Matrix

variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

/-- A dip with no dip two levels back forces both endpoint diagonals below the shift. -/
theorem fresh_endpoints (ha : ∀ i j, 0 ≤ A i j)
    (hd : IsNonnegDiagonalization A S l) (hs : 0 < s) {i j : Fin 6} {m : ℕ}
    (h : lev S l s (m+2+1) i j < 0) (hprev : 0 ≤ lev S l s (m+1) i j) :
    A i i < s ∧ A j j < s := by
  have hb := lev_pair hd hs (m+1) i j
  have hc := lev_pair hd hs (m+2) i j
  have hf : 0 < lev S l s (m+2) i j :=
    pos_of_mul_pos_right (by linarith only [hc,h,powers_nn ha (m+2) i j] :
      0 < s * lev S l s (m+2) i j) hs.le
  have hleft : A i i*(A^(m+1)) i j ≤ (A^(m+2)) i j := by
    rw [pow_succ' A (m+1),Matrix.mul_apply]
    exact single_le_sum (f := fun k => A i k*(A^(m+1)) k j)
      (fun k _ => mul_nonneg (ha i k) (powers_nn ha (m+1) k j)) (mem_univ i)
  have hright : (A^(m+1)) i j*A j j ≤ (A^(m+2)) i j := by
    rw [pow_succ A (m+1),Matrix.mul_apply]
    exact single_le_sum (f := fun k => (A^(m+1)) i k*A k j)
      (fun k _ => mul_nonneg (powers_nn ha (m+1) i k) (ha k j)) (mem_univ j)
  constructor
  · apply lt_of_mul_lt_mul_right _ hf.le
    linarith only [hleft,hc,h,congrArg (fun x => A i i*x) hb,
      mul_nonneg (ha i i) (mul_nonneg hs.le hprev)]
  · apply lt_of_mul_lt_mul_right _ hf.le
    linarith only [hright,hc,h,congrArg (fun x => A j j*x) hb,
      mul_nonneg (ha j j) (mul_nonneg hs.le hprev)]

theorem heavy_fresh (ha : ∀ i j, 0 ≤ A i j)
    (hd : IsNonnegDiagonalization A S l) (hs : 0 < s) {i j : Fin 6} {m : ℕ}
    {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (h : HeavyDip A S l s j (m+2) T H i) (hprev : 0 ≤ lev S l s (m+1) i j) :
    T^2 + H + 2*T*A i i < 2*s^2 := by
  have hn := h.neg ha hs hT hH
  have hb := lev_pair hd hs (m+1) i j
  have hc := lev_pair hd hs (m+2) i j
  have hf : 0 < lev S l s (m+2) i j :=
    pos_of_mul_pos_right (by linarith only [hc,hn,powers_nn ha (m+2) i j] :
      0 < s * lev S l s (m+2) i j) hs.le
  have hy : lev S l s (m+2) i j ≤ (A^(m+1)) i j :=
    by linarith only [hb,mul_nonneg hs.le hprev]
  have hleft : A i i*(A^(m+1)) i j ≤ (A^(m+2)) i j := by
    rw [pow_succ' A (m+1),Matrix.mul_apply]
    exact single_le_sum (f := fun k => A i k*(A^(m+1)) k j)
      (fun k _ => mul_nonneg (ha i k) (powers_nn ha (m+1) k j)) (mem_univ i)
  unfold HeavyDip at h
  rw [show m+2-1=m+1 by omega] at h
  apply lt_of_mul_lt_mul_right _ ((le_of_lt hf).trans hy)
  linarith only [h,mul_le_mul_of_nonneg_left hleft (show 0 ≤ 2*T by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*s^2 by positivity),
    congrArg (fun x => 2*s*x) hc,
    powers_nn ha (m+2) i j,
    mul_nonneg (show 0 ≤ 2*s by positivity) (powers_nn ha (m+2) i j)]

theorem heavy_fresh_return (ha : ∀ i j, 0 ≤ A i j)
    (hd : IsNonnegDiagonalization A S l) (hs : 0 < s) {i j : Fin 6} {m : ℕ}
    {T H : ℝ} (hT : 0 ≤ T) (hH : (A i i)^2 ≤ H)
    (h : HeavyDip A S l s j (m+2) T H i) (hprev : 0 ≤ lev S l s (m+1) i j) :
    (T+A i i)^2 < 2*s^2 := by
  have hh := heavy_fresh ha hd hs hT ((sq_nonneg _).trans hH) h hprev
  nlinarith only [hh,hH]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 1500000 in
theorem freshTwoForcesReturn (W : Eight) {R ρ : ℝ}
    (h : W.Spectral R ρ) (hsq : W.SquareBound R ρ) (hc : W.AllCost R)
    (hs : W.s ≤ R/5) (hfresh : W.v 2 ∉ W.N 0) :
    ∃ q, 2 < q ∧ q ≤ 8 ∧ W.v q = W.v 2 := by
  classical
  by_contra! hret
  let i := W.v 2
  let B := W.suffix 2
  let C := B.erase i
  let T := futureD W.A W.v 2 8
  let H := futureH W.A W.v 2 8
  have hi : i ∈ B := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hbase : 0 ≤ lev W.S W.l W.s (0+1) i W.j :=
    le_of_not_gt fun hlt => hfresh (W.inN.mpr hlt)
  have hneg : lev W.S W.l W.s (0+2+1) i W.j < 0 := W.neg 2 (by decide)
  have hd := (fresh_endpoints W.ha W.hd W.hs hneg hbase).1
  have hT := future_nn W.ha W.v 2 8
  have hH := future_sq W.A W.v 2 8
  have hheavy := heavy_fresh W.ha W.hd W.hs hT hH
    (W.heavy 2 (by decide) (by decide)) hbase
  have hTlt : T < 3/2*W.s := by
    change T^2 + H + 2*T*W.A i i < 2*W.s^2 at hheavy
    by_contra! hb
    have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) W.hs.le) hb 2
    linarith only [hp,hheavy,hH,mul_nonneg
      (show 0 ≤ 2*T by exact mul_nonneg (by norm_num) hT) (W.ha i i),sq_nonneg W.s]
  have hTsum : T = ∑ k ∈ Icc 3 8, W.D k := by
    unfold T futureD D
    congr 1
  have hsum (B' : Finset (Fin 6)) : ∑ x ∈ B', W.A x x + ∑ x ∈ B'ᶜ, W.A x x = 1 := by
    rw [sum_add_sum_compl B',W.tr]
  have hcard : B.card ≤ 4 := by
    have hraw : ∑ x ∈ B, W.A x x ≤ W.A i i+T := by
      have hh := W.suffix_cost 2
      rw [← Ioc_insert_left (by decide : 2 ≤ 8), sum_insert (by simp), ← show
        futureD W.A W.v 2 8 = ∑ k ∈ Ioc 2 8, W.D k from rfl] at hh
      exact hh
    by_contra! hbig
    have hcb : Bᶜ.card ≤ 1 := by rw [card_compl]; simp; omega
    have hnρ : 0 ≤ ρ := by linarith only [h.rho]
    have hout : ∑ x ∈ Bᶜ, W.A x x ≤ ρ := by
      refine (sum_le_sum (g := fun _ => ρ) (fun x _ => h.diag x)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left hnρ (by exact_mod_cast hcb)
    linarith only [hsum B,hraw,hd,hTlt,hout,h.small,h.pos,hs]
  obtain ⟨hfour,w,hw,hw2⟩ := W.twoShape hcard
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
    linarith only [ht',hTlt,hd,hs,h.pos]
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
open Finset Matrix

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix

variable (W : Eight)

lemma weightedEarly {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    {i : Fin 6} (hi : i ∈ W.N p) (hj : i ∈ W.N q) {R ρ : ℝ} (h : W.Spectral R ρ) :
    let _f := fun k => lev W.S W.l W.s k i W.j
    0 < (W.A^(p-2)) i W.j ∧
    (q=p+2 → (W.A^(q-2)) i W.j ≤ W.s*R/6*(W.A^(p-2)) i W.j) ∧
    (q=p+3 → (W.A^(q-2)) i W.j ≤ R^3/16*(W.A^(p-2)) i W.j) := by
  intro f
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hneg := W.inN.mp hi
  have hneg' := W.inN.mp hj
  have ht := tight_local W.ha W.hd W.hl W.hs i W.j hp hpq hneg hneg' a b c d hab hac had hbc hbd hcd
  change 6*f p ≤ (W.l a+W.l b+W.l c+W.l d)*f (p-1) ∧
    16*(-f (p+1)) ≤ (W.l a+W.l b+W.l c+W.l d)^2*f (p-1) ∧
    16*f (p+2) ≤ (W.l a+W.l b+W.l c+W.l d)^3*f (p-1) ∧ _ at ht
  rw [← hR] at ht
  have hpair (k : ℕ) : f (k+1)+W.s*f k = (W.A^k) i W.j := lev_pair W.hd W.hs k i W.j
  have hpn : f (p+1) < 0 := hneg
  have hf : 0 < f p := pos_of_mul_pos_right
    (by linarith only [hpair p,powers_nn W.ha p i W.j,hpn] : 0 < W.s*f p) W.hs.le
  have hzero := no_third W.ha W.hd W.hl W.hs hneg hneg' hpq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hzero
  change 0 ≤ f (p-2) at hzero
  have hb := hpair (p-2)
  rw [show p-2+1=p-1 by omega] at hb
  have hpush : f (p-1) ≤ (W.A^(p-2)) i W.j := by
    linarith only [hb,mul_nonneg W.hs.le hzero]
  have hpos : 0 < f (p-1) := pos_of_mul_pos_right
    ((by positivity : 0 < 6*f p).trans_le ht.1) h.pos.le
  refine ⟨hpos.trans_le hpush,?_,?_⟩
  · intro e
    rw [e,show p+2-2=p by omega]
    linarith only [hpair p,hpn,mul_le_mul_of_nonneg_left ht.1 W.hs.le,
      mul_le_mul_of_nonneg_left hpush (show 0 ≤ W.s*R by positivity [W.hs.le,h.pos.le])]
  · intro e
    rw [e,show p+3-2=p+1 by omega]
    linarith only [hpair (p+1),mul_neg_of_pos_of_neg W.hs hpn,ht.2.2.1,
      mul_le_mul_of_nonneg_left hpush (pow_nonneg h.pos.le 3)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma shortEntry {R ρ : ℝ} (h : W.Spectral R ρ)
    {p L : ℕ} (hL : 2 ≤ L) (hlp : L < p)
    {i : Fin 6} (hi : i ∈ W.N p) (hj : i ∈ W.N (p+L)) :
    0 < (W.A^(p-L)) i W.j ∧
    (W.A^p) i W.j ≤ W.s*(R*(R/2)^(L-2)/6)*(W.A^(p-L)) i W.j := by
  let f := fun n => lev W.S W.l W.s n i W.j
  let y := fun n => (W.A^n) i W.j
  have hn := W.inN.mp hi
  have hn' := W.inN.mp hj
  have hpq : p < p+L := by omega
  have hf (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ p) : 0 ≤ f k := by
    rw [← Nat.sub_add_cancel hk]
    exact no_third W.ha W.hd W.hl W.hs hn hn' hpq.ne _ (by omega) (by omega)
  have pair (k : ℕ) : f (k+1)+W.s*f k = y k := lev_pair W.hd W.hs _ _ _
  have ha : y p < W.s*f p := by linarith only [pair p,show f (p+1) < 0 from hn]
  have ht : 0 < f p := pos_of_mul_pos_right ((powers_nn W.ha p i W.j).trans_lt ha) W.hs.le
  have hr := h.pos
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hx := (tight_local W.ha W.hd W.hl W.hs _ _ (by omega : 3 ≤ p) hpq hn hn' a b c d
    hab hac had hbc hbd hcd).1
  rw [← hR] at hx
  change 6*f p ≤ R*f (p-1) at hx
  obtain ⟨u,v,hne,hu⟩ := h.duo
  have step (k : ℕ) (hk : 2 ≤ k) (hk' : k < p) : 2*f (k+1) ≤ R*f k := by
    have hb : f (k+1) ≤ (W.l u+W.l v)*f k := pre_ratio W.ha W.hd W.hl W.hs
      (by omega : 3 ≤ p) hpq hn hn' u v hne hk hk'
    linarith only [hb,mul_le_mul_of_nonneg_right hu (hf k (by omega) hk'.le)]
  let n := p-L
  have hn : 1 ≤ n := by unfold n; omega
  have en : L+n = p := by unfold n; omega

  have hb (k : ℕ) (hk : n+1+k ≤ p) :
      f (n+1+k) ≤ (R/2)^k * f (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      have hh := step (n+1+k) (by omega) (by omega)
      exact (show f (n+1+k+1) ≤ R/2*f (n+1+k) by
        linarith only [hh]).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have hu' := hb (L-2) (by omega)
  rw [show n+1+(L-2)=p-1 by omega] at hu'
  have hk : f (n+1) ≤ y n := by
    linarith only [pair n,mul_nonneg W.hs.le (hf n hn (by omega))]
  have hh : f p ≤ (R*(R/2)^(L-2)/6)*y n := by
    linarith only [hx, mul_le_mul_of_nonneg_left
      (hu'.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hr.le]
  exact ⟨pos_of_mul_pos_right (ht.trans_le hh) (by positivity),
    le_trans ha.le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh W.hs.le)⟩

lemma shortCommon {R ρ d : ℝ} (h : W.Spectral R ρ)
    {p L : ℕ} (hL : 2 ≤ L) (hlp : L < p) (hm : p+L ≤ 8)
    (hd : 0 ≤ d) (hd' : R*(R/2)^(L-2)/6 ≤ d^(L-1))
    (hout : ∀ x ∈ W.N (p-1), d ≤ W.A x x)
    (hret : W.N p ⊆ W.N (p+L)) : False := by
  let bnd := W.s*d^(L-1)
  let g := fun x => -W.col8 p x / (W.A^(p-L)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN

  let M := g i
  let Y := fun x => (W.A^(p-L)) x W.j
  have hY (x : Fin 6) (hx : x ∈ W.N p) : 0 < Y x :=
    (W.shortEntry h hL hlp hx (hret hx)).1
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

  have hentry : (W.A^p) i W.j ≤ bnd * Y i :=
    (W.shortEntry h hL hlp hi (hret hi)).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' W.hs.le) (hY i hi).le)
  have hqi := hret hi
  have hLpos : 1 ≤ L := by omega
  have hbnd : 0 ≤ bnd := by
    unfold bnd
    exact mul_nonneg W.hs.le (pow_nonneg (by positivity) _)
  have hjump (x : Fin 6) {k : ℕ} (hx : x ∈ W.N (p-1)) :
      W.A i x*d^k ≤ (W.A^(k+1)) i x := by
    have he : d ≤ W.A x x := hout x hx
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ d,← mul_assoc,pow_succ W.A (k+1),Matrix.mul_apply]
      exact (mul_le_mul ih he (by positivity) (powers_nn W.ha _ _ _)).trans
        (single_le_sum (f:=fun r => (W.A^(k+1)) i r*W.A r x)
          (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
  have term (x : Fin 6) :
      -bnd*(W.A i x*W.col8 (p-1) x) ≤ (W.A^L) i x*(W.col8 p x+M*Y x) := by
    rcases le_or_gt 0 (W.col8 (p-1) x) with hprev|hprev
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbnd)
        (mul_nonneg (W.ha i x) hprev)).trans (mul_nonneg (powers_nn W.ha _ _ _) (hnon x))
    have hjump' := hjump (k:=L-1) x (W.inN.mpr hprev)
    have hp' := lev_pair W.hd W.hs p x W.j
    have hgap : W.s*(-W.col8 (p-1) x) ≤ W.col8 p x+M*Y x := by
      have hp1 : W.col8 p x+W.s*W.col8 (p-1) x = (W.A^p) x W.j := by
        simpa only [col8,Nat.sub_add_cancel (by omega : 1 ≤ p)] using hp'
      linarith only [hp1,powers_nn W.ha p x W.j,mul_nonneg hMpos.le (powers_nn W.ha (p-L) x W.j)]
    rw [Nat.sub_add_cancel hLpos] at hjump'
    refine (le_of_eq ?_).trans (mul_le_mul hjump' hgap (mul_nonneg W.hs.le (neg_nonneg.mpr hprev.le))
      (powers_nn W.ha _ _ _))
    unfold bnd
    ring
  have hall := sum_le_sum (s:=univ) (fun x _ => term x)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hall
  have hprev : (W.A * lev W.S W.l W.s (p-1+1)) i W.j = W.col8 p i := by
    rw [← lev_next W.hd]
    simp [col8,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hcur : (W.A^L * lev W.S W.l W.s (p+1)) i W.j = W.col8 (p+L) i := by
    rw [← W.lev_long,show p+1+L=p+L+1 by omega]
    rfl
  change -bnd*(W.A * lev W.S W.l W.s (p-1+1)) i W.j ≤
    (W.A^L * lev W.S W.l W.s (p+1)) i W.j+M*(W.A^L * W.A^(p-L)) i W.j at hall
  rw [hprev,hcur,← pow_add,show L+(p-L)=p by omega,eqi] at hall
  have hle : M*(W.A^(p)) i W.j ≤ -bnd*(-M*Y i) :=
    (mul_le_mul_of_nonneg_left hentry hMpos.le).trans_eq (by ring)
  have hneg : W.col8 (p+L) i < 0 := W.inN.mp hqi
  linarith only [hall,hle,hneg]

lemma highBackLoss {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    {r : Fin 6} (hr : r ∈ W.N (m+2)) (h0 : r ∉ W.N m)
    (hs : W.s ≤ b ∨ (R/4 ≤ b ∧ ∃ q, m+2 < q ∧ r ∈ W.N q)) :
    0 ≤ W.col8 (m+2) r + b*(W.A^(m+1)) r W.j := by
  have hy := powers_nn W.ha (m+1) r W.j
  rcases hs with hs | ⟨hb',q,hq,hq'⟩
  · have hp : 0 ≤ W.col8 m r := le_of_not_gt fun hn => h0 (W.inN.mpr hn)
    unfold col8 at hp ⊢
    linarith only [lev_pair W.hd W.hs (m+2) r W.j,powers_nn W.ha (m+2) r W.j,
      congrArg (fun a => W.s*a) (lev_pair W.hd W.hs (m+1) r W.j),
      mul_nonneg (sq_nonneg W.s) hp,mul_le_mul_of_nonneg_right hs hy]
  rcases le_total W.s b with hs|hs
  · have hp : 0 ≤ W.col8 m r := le_of_not_gt fun hn => h0 (W.inN.mpr hn)
    unfold col8 at hp ⊢
    linarith only [lev_pair W.hd W.hs (m+2) r W.j,powers_nn W.ha (m+2) r W.j,
      congrArg (fun a => W.s*a) (lev_pair W.hd W.hs (m+1) r W.j),
      mul_nonneg (sq_nonneg W.s) hp,mul_le_mul_of_nonneg_right hs hy]
  obtain ⟨a,c,d,e,hac,had,hae,hcd,hce,hde,hR⟩ := h.quart
  have hh := small_loss W.ha W.hd W.hl W.hs r W.j (by omega : 2 ≤ m+2) hq
    (W.inN.mp hr) (W.inN.mp hq') a c d e hac had hae hcd hce hde
  rw [← hR,show m+2-1=m+1 by omega] at hh
  have hk : R^2 ≤ 16*W.s*b := by
    have hr := h.pos
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ R/4) hb' 2,
      mul_le_mul_of_nonneg_right hs hb]
  apply le_of_mul_le_mul_left _ W.hs
  unfold col8
  linarith only [hh,mul_le_mul_of_nonneg_right hk hy]

lemma highBack {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ} {v x : Fin 6}
    (hv : v ∈ W.N (m+1)) (h1 : (W.N (m+1)).card ≤ 1)
    (hx : x ≠ v) (hd : ρ ≤ W.A x x+W.A v v)
    (h0 : ∀ r ∈ W.N (m+2), r ∈ W.N m → r = x)
    (hs : W.s ≤ W.A v v ∨
      (R/4 ≤ W.A v v ∧ ∀ r ∈ W.N (m+2), r ≠ x → ∃ q, m+2 < q ∧ r ∈ W.N q)) :
    0 ≤ W.col8 (m+3) v := by
  let a := W.A x x
  let b := W.A v v
  let V := -W.col8 (m+1) v
  have hp : 0 < V := neg_pos.mpr (W.inN.mp hv)
  have ha : 0 ≤ a := W.ha _ _
  have hb : 0 ≤ b := W.ha _ _
  have hsp := W.hs
  have hc : W.A v x*W.A x v ≤ a*b := by
    unfold a b
    linarith only [W.two_sum h hx,mul_nonneg (by linarith only [h.rho] : 0 ≤ ρ) (sub_nonneg.mpr hd)]
  have hlow : a*W.col8 (m+1) x-W.A x v*V ≤ W.col8 (m+2) x := by
    rw [sub_eq_add_neg,← mul_neg,show -V = W.col8 (m+1) v from neg_neg _]
    exact W.only_lower hv h1 hx
  have hpair (r) : W.col8 (m+2) r + W.s*W.col8 (m+1) r = (W.A^(m+2)) r W.j :=
    lev_pair W.hd W.hs (m+2) r W.j
  have hl : -(b*W.s*V) ≤ W.A v x*W.col8 (m+2) x := by
    have hz : -(W.s*W.A x v*V) ≤ (a+W.s)*W.col8 (m+2) x := by
      linarith only [mul_le_mul_of_nonneg_left hlow hsp.le,
        congrArg (fun z => a*z) (hpair x),mul_nonneg ha (powers_nn W.ha (m+2) x W.j)]
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hsp)
    linarith only [mul_le_mul_of_nonneg_left hz (W.ha v x),
      mul_le_mul_of_nonneg_right hc (mul_pos hsp hp).le,mul_nonneg (mul_nonneg hb (sq_nonneg W.s)) hp.le]
  let F := fun r => W.A v r*(W.col8 (m+2) r+b*(W.A^(m+1)) r W.j)
  have hsum : F v+F x ≤ ∑ r, F r := by
    refine pair_lower F v x hx.symm fun r _ hr => mul_nonneg (W.ha _ _) ?_
    by_cases hn : r ∈ W.N (m+2)
    · have hr0 : r ∉ W.N m := fun hh => hr (h0 _ hn hh)
      exact W.highBackLoss h hb hn hr0 (hs.imp_right fun e => ⟨e.1,e.2 r hn hr⟩)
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
  linarith only [hsum,hl,congrArg (fun z => b*z) he',
    mul_nonneg (sq_nonneg b) (powers_nn W.ha (m+1) v W.j),
    mul_nonneg (W.ha v x) (mul_nonneg hb (powers_nn W.ha (m+1) x W.j))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

noncomputable def freshUnion : Finset (Fin 6) :=
  insert W.j ((range 7).biUnion fun m => W.N (m+2) \ W.N m)

lemma freshUnionLow {x : Fin 6} (hx : x ∈ W.freshUnion) : W.A x x < W.s := by
  have both {i : Fin 6} {m : ℕ} (hi : i ∈ W.N (m+2)) (h0 : i ∉ W.N m) :
      W.A i i < W.s ∧ W.A W.j W.j < W.s :=
    fresh_endpoints W.ha W.hd W.hs (W.inN.mp hi)
      (le_of_not_gt fun hn => h0 (W.inN.mpr hn))
  rcases mem_insert.mp hx with rfl|hx
  · have h4 := W.v_in 4 (by decide)
    by_cases h2 : W.v 4 ∈ W.N 2
    · exact (both (m:=0) h2 (fun h0 =>
        (W.inN.mp h0).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp h2)
          (W.inN.mp h4) (by decide) 0 (by decide) (by decide)))).2
    exact (both (m:=2) h4 h2).2
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hx
  exact (both (mem_sdiff.mp hm).1 (mem_sdiff.mp hm).2).1

lemma freshUnionBound {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.s ≤ R/5) :
    W.freshUnion.card ≤ 4 ∧ (W.freshUnion.card = 4 →
      ρ+9/20*R ≤ ∑ x ∈ W.freshUnionᶜ, W.A x x ∧
      ∀ x ∉ W.freshUnion, 9/20*R ≤ W.A x x) := by
  have ht := sum_add_sum_compl W.freshUnion (fun x => W.A x x)
  rw [W.tr] at ht
  have hu := sum_le_sum (s:=W.freshUnion) (g:=fun _ => R/5)
    (fun x hx => (W.freshUnionLow hx).le.trans hs)
  rw [sum_const,nsmul_eq_mul] at hu
  constructor
  · by_contra! hbig
    have hcb : W.freshUnionᶜ.card ≤ 1 := by rw [card_compl]; simp; omega
    have hout := sum_le_sum (s:=W.freshUnionᶜ) (fun x _ => h.diag x)
    rw [sum_const,nsmul_eq_mul] at hout
    have h6 : W.freshUnion.card ≤ 6 := by simpa using card_le_univ W.freshUnion
    linarith only [ht,hu,hout,h.small,h.pos,
      mul_le_mul_of_nonneg_right (show (W.freshUnion.card:ℝ) ≤ 6 by exact_mod_cast h6) h.pos.le,
      mul_le_mul_of_nonneg_right (show (W.freshUnionᶜ.card:ℝ) ≤ 1 by exact_mod_cast hcb)
        (by linarith only [h.rho] : 0 ≤ ρ)]
  intro h4
  rw [h4] at hu
  norm_num at hu
  have hh : ρ+9/20*R ≤ ∑ x ∈ W.freshUnionᶜ, W.A x x := by linarith only [hu,h.small,ht]
  refine ⟨hh,fun x hx => ?_⟩
  have hy := mem_compl.mpr hx
  rw [← add_sum_erase _ _ hy] at hh
  have hout := sum_le_sum (s:=W.freshUnionᶜ.erase x) (fun y _ => h.diag y)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hy,card_compl,h4] at hout
  norm_num at hout
  linarith only [hout,hh]

end NLA.Statements.MF15.Eight
