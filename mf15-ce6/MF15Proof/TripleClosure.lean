import MF15Proof.TerminalCharge

/-! Finish the saturated triple and exclude all later dips at the third selected row.
Exclude a saturated pair in the last four places. -/

namespace NLA.Statements.MF15.Eight.TrioFrame8
open Finset Matrix
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D

lemma last (h8 : W.v 8 = W.v 4) : W.v 6 = W.v 3 := by
  by_contra h
  have h4 {k : ℕ} (hk : 4 < k) (hu : k < 8) : W.v k ≠ W.v 4 := by
    intro e
    have ht := twiceOnly8 (by decide : 4 < 8) (W.v_in 4 (by decide))
      (show W.v 4 ∈ W.N 8 from h8 ▸ W.v_in 8 (by decide)) (e ▸ W.v_in k hu.le)
    omega
  have h64 := h4 (by decide : 4 < 6) (by decide)
  have he : W.suffix 3 = {W.v 6,W.v 4,W.v 3} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ (by decide : 6 ∈ Icc 3 8))
      (insert_subset (mem_image_of_mem _ (by decide : 4 ∈ Icc 3 8))
        (singleton_subset_iff.mpr (mem_image_of_mem _ (by decide : 3 ∈ Icc 3 8))))) ?_
    rw [D.P.card]
    simp [h,h64,W.different 3 (by decide)]
  have hm (k) (hk : 4 < k) (hu : k < 8) (hn : W.v k ≠ W.v 6) : W.v k = W.v 3 := by
    have hh : W.v k ∈ W.suffix 3 := mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hu.le⟩)
    rw [he,mem_insert,mem_insert,mem_singleton] at hh
    exact (hh.resolve_left hn).resolve_left (h4 hk hu)
  have h5 := hm 5 (by decide) (by decide) (W.different 5 (by decide)).symm
  have h7 := hm 7 (by decide) (by decide) (W.different 6 (by decide))
  have hn := twiceOnly8 (by decide : 3 < 5) (W.v_in 3 (by decide))
    (show W.v 3 ∈ W.N 5 from h5 ▸ W.v_in 5 (by decide))
    (show W.v 3 ∈ W.N 7 from h7 ▸ W.v_in 7 (by decide))
  omega

lemma data :
    ∃ u v, u ≠ v ∧ u ≠ W.v 2 ∧ v ≠ W.v 2 ∧
      (∀ i ∉ ({u,v,W.v 2} : Finset (Fin 6)), i=W.j ∨ i ∈ W.N 8 ∨
        ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q) ∧
      (∀ k, k ≤ 1 → W.N (0+k) ⊆ ({u,v,W.v 2} : Finset (Fin 6))) := by
  have ht : W.v 2 ∉ W.suffix 3 := mem_compl.mp (D.P.early (by decide : 2 < 3) (W.v_in 2 (by decide)))
  have hu : W.v 1 ∉ W.suffix 3 := mem_compl.mp (D.P.early (by decide : 1 < 3) (W.v_in 1 (by decide)))
  have hut : W.v 1 ≠ W.v 2 := (W.different 1 (by decide)).symm
  obtain ⟨v,huv,htv,hq⟩ := D.complete hut hu ht
  rw [show ({W.v 2,v} : Finset _) = {v,W.v 2} by ext i; simp [or_comm]] at hq
  refine ⟨W.v 1,v,huv,hut,htv.symm,?_,fun k hk => D.support hq _ (by omega)⟩
  intro i hi
  rw [← hq,notMem_compl] at hi
  obtain ⟨p,q,hp,hpq,_,hn,hm⟩ := D.P.twice hi
  exact .inr (.inr ⟨p,q,hp,hpq,hn,hm⟩)

lemma inside (h4 : W.N 4 = {W.v 4}) (h3 : W.N 3 ⊆ W.suffix 3) : False := by
  obtain ⟨u,v,huv,hut,hvt,hd,he⟩ := D.data
  obtain ⟨k,hk,hu,ek⟩ := D.P.later (m:=4) (by decide) le_rfl (by decide)
  have h3' (i) (hi : i ∈ W.N 3) : ∃ q, 3 < q ∧ i ∈ W.N q := by
    obtain ⟨q,hq,_,hh⟩ := D.later hi (h3 hi)
    exact ⟨q,hq,hh⟩
  have ht : W.N 4 ⊆ W.N k := by rw [h4,singleton_subset_iff]; exact ek ▸ W.v_in k hu
  have h4' (i) (hi : i ∈ W.N 4) : ∃ q, 4 < q ∧ i ∈ W.N q := ⟨k,hk,ht hi⟩
  have hn : k ≠ 5 := by rintro rfl; exact W.different 4 (by decide) ek
  rcases (show k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl
  · exact W.chargedEndAny huv hut hvt hd he D.second (J:=2) (.inr ⟨rfl,h3'⟩) (by decide) ht
  · exact W.chargedThreeEnd huv hut hvt hd he D.second (J:=2) (.inr rfl) h3' h4' (by decide) ht
  refine W.chargedThreeEnd huv hut hvt hd he D.second (J:=1) (.inl rfl) h3' h4' (by decide) ?_
  intro i hi
  exact ((D.last ek).trans (D.P.marked (h3 hi) hi).2.2) ▸ W.v_in 6 (by decide)

lemma reverse (hd : W.A (W.v 2) (W.v 2) ≤ 0.3*R) :
    (0.17*R^2+0.94*R*W.s)*(-W.col8 2 (W.v 2)) ≤ W.col8 4 (W.v 2) := by
  obtain ⟨u,v,huv,hut,hvt,hdup,he⟩ := D.data
  have h := W.chargedBlockAny D.hz D.hy D.hy' huv hut hvt
    (by rw [← D.hR]; linarith only [hd]) hdup he
  have hi := h.reverseFourth D.second
  rw [← D.hR] at hi
  linarith only [hi]

lemma recovery (hd : R/4 ≤ W.A (W.v 2) (W.v 2)) :
    W.A (W.v 2) (W.v 2)*(W.s*(-W.col8 2 (W.v 2))) ≤ W.col8 4 (W.v 2) := by
  let t := W.v 2
  let d := W.A t t
  have hb : 0 ≤ d := W.ha _ _
  have hc : 0 < D.c := by linarith only [D.light.1,D.spec.pos]
  have hs := W.hs
  have ht : t ∈ W.N 2 := W.v_in 2 (by decide)
  have hout : t ∉ W.suffix 3 := mem_compl.mp (D.P.early (by decide : 2 < 3) ht)
  have hnn (i) : 0 ≤ W.col8 3 i+d*(W.A^2) i W.j := by
    by_cases hn : i ∈ W.N 3
    · by_cases hi : i ∈ W.suffix 3
      · obtain ⟨q,hq,_,hq'⟩ := D.later hn hi
        exact W.highBackLoss D.spec (m:=1) hb hn (fun h => D.noOne h hn) (.inr ⟨hd,q,hq,hq'⟩)
      have he : i ≠ t := fun e => W.near ht (e ▸ hn)
      have hp : D.γ ≤ W.A i i+d := D.pair he hi hout
      have hh : W.s*D.c/(W.s+D.c) ≤ D.c := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [sq_nonneg D.c]
      have hm : W.s*D.c/(W.s+D.c)-W.A i i ≤ d := by
        unfold γ at hp
        linarith only [hh,hp,W.hl y]
      linarith only [(D.outside hn hi).2,mul_le_mul_of_nonneg_right hm (powers_nn W.ha 2 i W.j)]
    exact add_nonneg (le_of_not_gt fun h => hn (W.inN.mpr h)) (mul_nonneg hb (powers_nn W.ha _ _ _))
  let F := fun i => W.A t i*(W.col8 3 i+d*(W.A^2) i W.j)
  have hsum : F t ≤ ∑ i, F i :=
    single_le_sum (f:=F) (fun i _ => mul_nonneg (W.ha _ _) (hnn i)) (mem_univ t)
  have he : ∑ i, F i = W.col8 4 t+d*(W.A^3) t W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A t _) d,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  have hp : W.col8 3 t+W.s*W.col8 2 t = (W.A^3) t W.j := lev_pair W.hd W.hs 3 t W.j
  change d*(W.s*(-W.col8 2 t)) ≤ W.col8 4 t
  change d*(W.col8 3 t+d*(W.A^2) t W.j) ≤ _ at hsum
  linarith only [hsum,congrArg (fun x => d*x) hp,mul_nonneg (sq_nonneg d) (powers_nn W.ha 2 t W.j)]

lemma short (h4 : W.N 4 = {W.v 4}) (hd : R/4 ≤ W.A (W.v 2) (W.v 2))
    (h7 : W.v 4 ∈ W.N 7) : False := by
  let t := W.v 2
  let i := W.v 4
  let d := W.A t t
  have ht := W.v_in 2 (by decide)
  have hi := W.v_in 4 (by decide)
  have hr := D.spec.pos
  have hs := W.hs
  have he := (W.mixLoop D.spec (by decide : 1 ≤ 1) hi (by decide : 1+3 < 7) h7).2
  rcases le_total (0.3*R) d with h|h
  · refine W.returnWidthEnd8 (L:=3) (by decide) D.second h4 h7
      (show 0 < d by linarith only [hr,h]) le_rfl (D.recovery hd) ?_
    change (W.A^3) i i ≤ W.s*d^2
    change (W.A^3) i i ≤ _ at he
    linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hs.le,
      mul_pos hs (pow_pos hr 2)]
  have hg : (0.17*R^2+0.94*R*W.s)*(-W.col8 2 t) ≤ W.col8 4 t := D.reverse h
  have hx : 0 < -W.col8 2 t := neg_pos.mpr (W.inN.mp ht)
  have ht4 : 0 < W.col8 4 t := lt_of_lt_of_le (by positivity) hg
  have hn : W.col8 4 i < 0 := W.inN.mp hi
  have hne : t ≠ i := fun e => hn.not_ge (e ▸ ht4.le)
  have hk := W.freshKeep (k:=3) h4 h7 hne
  have hw := W.returnPad8 (t:=i) (show 0 ≤ R/4 by positivity) hd 1
  rw [pow_one] at hw
  have hh := mul_le_mul hw hg (by positivity) (powers_nn W.ha _ _ _)
  have hu := W.freshOne (k:=2) D.second i
  have hp := mul_le_mul_of_nonneg_right he (neg_nonneg.mpr hn.le)
  have hy : W.s*(R^2/12) ≤ R/4*(0.17*R^2+0.94*R*W.s) := by
    linarith only [mul_pos hs (pow_pos hr 2),pow_pos hr 3]
  have hm := (mul_le_mul_of_nonneg_left hu (show 0 ≤ W.s*(R^2/12) by positivity)).trans
    (mul_le_mul_of_nonneg_right hy (mul_nonneg (powers_nn W.ha _ _ _) hx.le))
  unfold t i at *
  norm_num only at hh hk hu hm
  linarith only [hh,hk,hp,hm]

lemma close (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k) : False := by
  have h4 := D.fourth two
  obtain ⟨hd,hL⟩ := D.diagonal (D.inside h4)
  have hr := D.spec.pos
  have hs := W.hs
  have hp : 0 < W.A (W.v 2) (W.v 2) := by linarith only [hr,hd]
  obtain ⟨k,hk,hu,ek⟩ := D.P.later (m:=4) (by decide) le_rfl (by decide)
  have hn : k ≠ 5 := by rintro rfl; exact W.different 4 (by decide) ek
  have ht : W.v 4 ∈ W.N k := ek ▸ W.v_in k hu
  have hi := W.v_in 4 (by decide)
  rcases (show k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl
  · refine W.returnWidthEnd8 (L:=2) le_rfl D.second h4 ht hp le_rfl (D.recovery hd) ?_
    have he := (W.mixLoop D.spec (by decide : 1 ≤ 1) hi (by decide : 1+3 < 6) ht).1
    rw [show 2-1=1 by decide,pow_one]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [hd,hr]) hs.le)
  · exact D.short h4 hd ht
  refine W.returnWidthEnd8 (L:=4) (by decide) D.second h4 ht hp le_rfl (D.recovery hd) ?_
  have he := (W.returnLoop8 D.hz D.hy D.hy' D.hR (n:=1) le_rfl hi (by decide : 1+5 ≤ 8)
    (by decide) ht).1
  refine le_trans ?_ hL
  apply le_of_mul_le_mul_left _ (show 0 < R+2*W.s by positivity)
  linarith only [he,mul_pos hs (pow_pos hr 4)]
end NLA.Statements.MF15.Eight.TrioFrame8

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma unchosenMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.82*R ≤ D) (hc : 1.25*R-1.75*W.s ≤ D)
    {m : ℕ} (hm8 : m+3 ≤ 8) {u : Fin 6} (hu : W.N (m+1) = {u}) (hD : D ≤ W.A u u)
    (hg : D*(W.s*(-W.col8 (m+1) u)) ≤ W.col8 (m+3) u)
    (hret : ∀ r ∈ W.N (m+3), ∃ q, m+3 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hd : 0 < D := by linarith only [hb,h.pos]
  have hs := W.hs
  let p : ℕ := m+3
  have hp : 3 ≤ p := by unfold p; omega
  have hp8 : p ≤ 8 := hm8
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

  have he := W.trioOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
  have hu1 := W.freshOne (k:=2) hu i
  have hpos : 0 < -W.col8 (m+1) u := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have hu2 := W.returnPad8 (t:=i) hd.le hD (L-2)
  rw [Nat.add_sub_of_le hL] at hu2
  have hn : D*(W.s*(-W.col8 (m+1) u)) ≤ W.col8 p u+M*Y u :=
    hg.trans (le_add_of_nonneg_right (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
  have hr := mul_le_mul hu2 hn (mul_pos hd (mul_pos hs hpos)).le (powers_nn W.ha _ _ _)
  have hlow : bnd*(-W.col8 p i) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    change -W.col8 p i ≤ _ at hu1
    have hbnd : 0 ≤ bnd := mul_nonneg hs.le (pow_pos hd _).le
    have hx := mul_le_mul_of_nonneg_left hu1 hbnd
    unfold bnd at hx ⊢
    rw [show D^(L-1) = D^(L-2)*D by rw [← pow_succ,show L-2+1=L-1 by omega]] at hx ⊢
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
open Matrix Finset
variable (W : Eight)
lemma unchosenBlock8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.06*R ≤ W.s)
    {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hu : u ∈ W.N 2)
    (hm : 1-0.36*R ≤ W.A w w+W.A u u)
    (hf : 1-1.75*W.s ≤ W.A w w+W.A u u)
    (ha : ∃ k, 3 < k ∧ k ≤ 8 ∧ a ∈ W.N k)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.TwiceFrom8 i) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hsub (m : ℕ) (hm : m ≤ 2) : W.N m ⊆ {w,u,a} := by
    intro i hi
    by_contra hh
    obtain ⟨k,l,hk,hkl,_,hn,ht⟩ := hc i (mem_compl.mpr hh)
    have := twiceOnly8 hkl hn ht hi
    omega
  obtain ⟨he,hd,hh⟩ := W.blockDet8 hwu hwa hua hz hy hy' hR hm hc
  have hw := W.blockSign8 hwu hwa hua he.le hd hh hsub
  have hret (i) (hi : i ∈ W.N 3) : ∃ k, 3 < k ∧ k ≤ 8 ∧ i ∈ W.N k := by
    by_cases hx : i ∈ ({w,u,a} : Finset _)
    · rw [mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact (hw hi).elim
      · exact (W.near hu hi).elim
      exact ha
    obtain ⟨k,l,hk,hkl,hl,_,ht⟩ := hc i (mem_compl.mpr hx)
    exact ⟨l,by omega,hl,ht⟩
  let D := W.A w w+W.A u u-W.l z
  have hl : 0.82*R ≤ D := by unfold D;linarith only [hm,h.small,h.pos]
  have hl' : 1.25*R-1.75*W.s ≤ D := by unfold D;linarith only [hf,h.small]
  have hp : 0 < D := by linarith only [hl,h.pos]
  by_cases hx : a ∈ W.N 2
  · have h1 : W.N 1 = {w} := by
      have hi (r) (hr : r ∈ W.N 1) : r=w := by
        have ht := hsub 1 (by decide) hr
        rw [mem_insert,mem_insert,mem_singleton] at ht
        rcases ht with e|e|e
        · exact e
        · exact (W.near hr (e.symm ▸ hu)).elim
        exact (W.near hr (e.symm ▸ hx)).elim
      ext r
      rw [mem_singleton]
      have hv := W.v_in 1 (by decide)
      exact ⟨hi r,fun e => (e.trans (hi _ hv).symm).symm ▸ hv⟩
    have hw1 : w ∈ W.N 1 := by simp [h1]
    have hg := W.coupledGain h (m:=0) (v:=w) (x:=u) hw1 (by simp [h1]) hwu.symm
      (D:=D) (by unfold D;linarith) (by linarith only [hl,h.pos]) (by
        intro i hi hn
        have ht := hsub 2 le_rfl hi
        rw [mem_insert,mem_insert,mem_singleton] at ht
        rcases ht with e|e|e
        · exact (W.near hw1 (e ▸ hi)).elim
        · exact (hn e).elim
        obtain ⟨k,hk,_,ht⟩ := ha
        exact ⟨k,by omega,e.symm ▸ ht⟩)
    exact W.unchosenMaximum8 hz hy hy' hR hs hl hl' (m:=0) (by decide) h1
      (by unfold D;linarith only [h.diag u]) hg hret
  refine W.trioMaximum8 hz hy hy' hR hs hl hl' ?_ hret
  intro i hi
  have ht := hsub 2 le_rfl hi
  rw [mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · unfold D;linarith only [h.diag u]
  · unfold D;linarith only [h.diag w]
  exact (hx hi).elim
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma oneVisit8 {p : ℕ} (hp : 3 ≤ p) (hc : 2*(W.suffix p).card = 9-p+1) :
    ∃ a ∈ W.suffix p,
      ((Icc p 8).filter (fun k => W.v k = a)).card=1 ∧
      (∀ i ∈ W.suffix p, i ≠ a → W.TwiceFrom8 i) ∧
      2*(∑ i ∈ W.suffix p,W.A i i) ≤ (∑ k ∈ Icc p 8,W.D k)+W.A a a := by
  let B := W.suffix p
  let f := fun i => ((Icc p 8).filter (fun k => W.v k = i)).card
  have cap (x) (hx : x ∈ B) : 1 ≤ f x ∧ f x ≤ 2 := by
    constructor
    · obtain ⟨k,hk,he⟩ := mem_image.mp hx
      exact card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,he⟩⟩
    refine le_trans (card_le_card (filter_subset_filter _ ?_)) (W.counts x)
    intro k hk
    exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
  have ht : ∑ i ∈ B, (f i+if f i=1 then 1 else 0) = ∑ _ ∈ B, 2 := by
    refine sum_congr rfl fun i hi => ?_
    have := cap i hi
    split <;> omega
  have he : (∑ i ∈ B, f i)=9-p := by
    have hh := card_eq_sum_card_fiberwise (s:=Icc p 8) (f:=W.v) (t:=B)
      (fun m hm => mem_image_of_mem W.v hm)
    rw [Nat.card_Icc] at hh
    exact hh.symm
  rw [sum_add_distrib,he,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at ht
  change 2*B.card = 9-p+1 at hc
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (B.filter fun i => f i=1).card=1 by omega)
  obtain ⟨ha1,ha2⟩ := mem_filter.mp (show a ∈ B.filter (fun i => f i=1) by rw [ha];simp)
  refine ⟨a,ha1,ha2,?_,?_⟩
  · intro i hi hn
    have hh : f i ≠ 1 := fun e => hn (mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hi,e⟩))
    obtain ⟨k,l,hkl,hf⟩ := card_eq_two.mp (show f i=2 by have := cap i hi;omega)
    have hk := mem_filter.mp (show k ∈ (Icc p 8).filter (fun m => W.v m=i) by rw [hf]; simp)
    have hl := mem_filter.mp (show l ∈ (Icc p 8).filter (fun m => W.v m=i) by rw [hf]; simp)
    obtain ⟨hka,hkb⟩ := mem_Icc.mp hk.1
    obtain ⟨hla,hlb⟩ := mem_Icc.mp hl.1
    have hki : i ∈ W.N k := hk.2 ▸ W.v_in k hkb
    have hli : i ∈ W.N l := hl.2 ▸ W.v_in l hlb
    rcases hkl.lt_or_gt with h|h
    · exact ⟨k,l,by omega,h,hlb,hki,hli⟩
    exact ⟨l,k,by omega,h,hkb,hli,hki⟩
  have h := W.subsetVisitMass p (W.suffix p) (Subset.refl _)
  unfold B f at ha
  rwa [ha,sum_singleton] at h

lemma unchosenMass8 {q : ℕ} (hq : 3 < q) (hn : W.v 3 ∈ W.N q) {R ρ : ℝ}
    (h : W.Spectral R ρ) (hc : (W.suffix 4).card=3) :
    W.D 3+(∑ i ∈ W.suffix 4,W.A i i) ≤ 0.36*R ∧
    W.D 3+(∑ i ∈ W.suffix 4,W.A i i) ≤ 1.75*W.s := by
  obtain ⟨hl,hs,hb,_⟩ := W.unchosen8 le_rfl (by decide) hq hn h
  let B := W.suffix 4
  let M := ∑ i ∈ B,W.A i i
  let T := futureD W.A W.v 3 8
  let H := futureH W.A W.v 3 8
  have ht : T = ∑ i ∈ Icc 4 8,W.D i := by unfold T futureD D;congr 1
  have hm : M ≤ T := ht.symm ▸ W.suffix_cost 4
  refine ⟨?_,(add_le_add_right hm _).trans hs⟩
  obtain ⟨a,ha,_,_,hv⟩ := W.oneVisit8 (by decide : 3 ≤ 4) (by rw [hc])
  have hsq : W.A a a^2 ≤ H := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact single_le_sum (f:=fun j => W.A (W.v j) (W.v j)^2)
      (fun i _ => sq_nonneg _) (mem_Ioc.mpr (mem_Icc.mp hk))
  have hr := h.pos
  by_contra! hn'
  change 0.36*R < W.D 3+M at hn'
  rw [← ht] at hv
  change 2*M ≤ _ at hv
  have h1 : 0.2*R ≤ M := by linarith only [hn',hb]
  have h2 : 2*M^2 ≤ T^2+H := by
    linarith only [pow_le_pow_left₀ (by linarith only [h1,hr] : 0 ≤ 2*M) hv 2,
      sq_nonneg (T-W.A a a),hsq]
  change T^2+H+2*W.D 3*T < R^2/8 at hl
  linarith only [h2,hl,mul_le_mul_of_nonneg_left hm (W.d_nn 3),
    mul_le_mul h1 hn'.le (by positivity) (by linarith only [hr,h1] : 0 ≤ M),sq_nonneg R]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma unchosenThird8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.06*R ≤ W.s)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k)
    {q : ℕ} (hq : 3 < q) (h8 : q ≤ 8) : W.v 3 ∉ W.N q := by
  intro hn
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hcard : (W.suffix 3).card=4 := by
    have h1 := (W.unchosen8 (by decide) (by decide) hq hn h).2.2.2
    have hh := card_eq_sum_card_fiberwise (s:=Icc 3 8) (f:=W.v) (t:=W.suffix 3)
      (fun m hm => mem_image_of_mem W.v hm)
    have hu (i) (_ : i ∈ W.suffix 3) : ((Icc 3 8).filter (fun m => W.v m = i)).card ≤ 2 := by
      refine le_trans (card_le_card (filter_subset_filter _ ?_)) (W.counts i)
      intro k hk
      exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
    have hm := sum_le_sum hu
    rw [← hh,Nat.card_Icc,sum_const,smul_eq_mul] at hm
    by_contra he
    exact TrioFrame8.close (W:=W) (z:=z) (y:=y) (R:=R)
      ⟨by unfold SatPlace8;omega,hz,hy,hy',hR,hs⟩ two
  have hb : W.v 3 ∉ W.suffix 4 := by
    intro hx
    obtain ⟨k,hk,he⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact blockClose8 (W:=W) (j:=k) ⟨by decide,hl,hu,he,hcard⟩ hz hy hy' hR hs two
  have hh : W.suffix 3 = insert (W.v 3) (W.suffix 4) := by
    unfold suffix
    rw [← Ioc_insert_left (by decide : 3 ≤ 8),image_insert]
    rfl
  have h4 : (W.suffix 4).card=3 := by rw [hh,card_insert_of_notMem hb] at hcard;omega
  obtain ⟨a,ha,_,hd,_⟩ := W.oneVisit8 (by decide : 3 ≤ 4) (by rw [h4])
  have hu : W.v 2 ∉ W.suffix 3 := by
    intro hx
    obtain ⟨k,hk,he⟩ := mem_image.mp hx
    obtain ⟨hl,ht⟩ := mem_Icc.mp hk
    exact two k hl ht (he ▸ W.v_in k ht)
  have hc : (W.suffix 3)ᶜ.card = 2 := by rw [card_compl,hcard];decide
  obtain ⟨w,hw,hwu⟩ := exists_mem_ne (by omega : 1 < (W.suffix 3)ᶜ.card) (W.v 2)
  have hw' := mem_compl.mp hw
  have he : (W.suffix 3)ᶜ = {w,W.v 2} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr (mem_compl.mpr hu))) ?_
    rw [card_pair hwu,hc]
  have ht := sum_add_sum_compl (W.suffix 3) (fun i => W.A i i)
  rw [W.tr,he,sum_pair hwu,hh,sum_insert hb] at ht
  obtain ⟨hm,hf⟩ := W.unchosenMass8 hq hn h h4
  unfold D at hm hf
  have ha' : a ∈ W.suffix 3 := by rw [hh]; exact mem_insert_of_mem ha
  refine W.unchosenBlock8 hz hy hy' hR hs hwu (fun e => hw' (e.symm ▸ ha'))
    (fun e => hu (e.symm ▸ ha')) (W.v_in 2 (by decide)) (by linarith only [ht,hm])
    (by linarith only [ht,hf]) ?_ ?_
  · obtain ⟨k,hk,e⟩ := mem_image.mp ha
    exact ⟨k,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,e ▸ W.v_in k (mem_Icc.mp hk).2⟩
  intro i hi
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi
  have hh' : i ∈ W.suffix 3 := by
    by_contra hx
    have hy' := mem_compl.mpr hx
    rw [he,mem_insert,mem_singleton] at hy'
    exact hy'.elim hi.1 hi.2.1
  rw [hh,mem_insert] at hh'
  rcases hh' with rfl|hx
  · exact ⟨3,q,le_rfl,hq,h8,W.v_in 3 (by decide),hn⟩
  exact hd _ hx hi.2.2
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset

structure ShortPlace8 (W : Eight) : Prop where
  P : W.SatPlace8 5
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k

namespace ShortPlace8
variable {W : Eight} (D : W.ShortPlace8)
include D
lemma card : (W.suffix 5).card=2 := by have h := D.P; unfold SatPlace8 at h;omega
lemma outside {k : ℕ} {r : Fin 6} (hr : r ∈ W.N k) (hn : r ≠ W.v k) :
    r ∉ W.suffix 5 := fun hi => hn (D.P.marked hi hr).2.2.symm
lemma returns : W.v 5 ∈ W.N 7 ∧ W.v 6 ∈ W.N 8 := by
  have hc : W.suffix 5 = {W.v 6,W.v 5} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ (by decide : 6 ∈ Icc 5 8))
      (singleton_subset_iff.mpr (mem_image_of_mem _ (by decide : 5 ∈ Icc 5 8)))) ?_
    rw [card_pair (W.different 5 (by decide)),D.card]
  have h7 : W.v 7 = W.v 5 := by
    have h7 : W.v 7 ∈ W.suffix 5 := mem_image_of_mem _ (by decide : 7 ∈ Icc 5 8)
    rw [hc,mem_insert,mem_singleton] at h7
    exact h7.resolve_left (W.different 6 (by decide))
  have h8 : W.v 8 = W.v 6 := by
    have h8 : W.v 8 ∈ W.suffix 5 := mem_image_of_mem _ (by decide : 8 ∈ Icc 5 8)
    rw [hc,mem_insert,mem_singleton] at h8
    exact h8.resolve_right (fun e => W.different 7 (by decide) (e.trans h7.symm))
  exact ⟨h7 ▸ W.v_in 7 (by decide),h8 ▸ W.v_in 8 (by decide)⟩

lemma cover {c e : Fin 6} (hc : c ∈ W.N 4) (hce : c ≠ e)
    (he : e ∉ W.suffix 5) (he2 : e ≠ W.v 2) (he3 : e ≠ W.v 3)
    {r : Fin 6} (hr : r ∉ W.suffix 5) (hr2 : r ≠ W.v 2) (hr3 : r ≠ W.v 3) :
    r=c ∨ r=e := by
  have hc2 : c ≠ W.v 2 := fun h => D.two 4 (by decide) (by decide) (h ▸ hc)
  have hc3 : c ≠ W.v 3 := fun h => D.three 4 (by decide) (by decide) (h ▸ hc)
  have h : (W.suffix 5)ᶜ = {e,c,W.v 3,W.v 2} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr he)
      (insert_subset (D.P.early (by decide : 4 < 5) hc)
        (insert_subset (D.P.early (by decide : 3 < 5) (W.v_in _ (by decide)))
          (singleton_subset_iff.mpr (D.P.early (by decide : 2 < 5) (W.v_in _ (by decide))))))) ?_
    rw [card_compl,D.card]
    simp [hce.symm,he3,he2,hc3,hc2,W.different 2 (by decide)]
  have hh := mem_compl.mpr hr
  simpa [h,hr2,hr3,or_comm] using hh
end ShortPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ShortPlace8
open Finset
variable {W : Eight} (D : W.ShortPlace8)
include D

lemma five : W.N 5 ≠ {W.v 5} := by
  intro h5
  have hit := D.returns.1
  have h34 : W.N 3 = {W.v 3} ∨ W.N 4 = {W.v 4} := by
    by_cases h : W.N 4 ⊆ {W.v 4}
    · exact .inr (Subset.antisymm h (singleton_subset_iff.mpr (W.v_in 4 (by decide))))
    obtain ⟨e,he,hn⟩ := not_subset.mp h
    rw [mem_singleton] at hn
    left
    ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun h => h.symm ▸ W.v_in 3 (by decide)⟩
    by_contra hne
    have hh := D.cover (W.v_in 4 (by decide)) (Ne.symm hn)
      (mem_compl.mp (D.P.early (by decide : 4 < 5) he))
      (fun h => D.two 4 (by decide) (by decide) (h ▸ he))
      (fun h => D.three 4 (by decide) (by decide) (h ▸ he))
      (mem_compl.mp (D.P.early (by decide : 3 < 5) hr))
      (fun h => D.two 3 (by decide) (by decide) (h ▸ hr)) hne
    rcases hh with h|h
    · exact W.near (h ▸ hr) (W.v_in 4 (by decide))
    exact W.near (h ▸ hr) he
  refine W.shortFresh8 D.P ?_ (W.freshDirect8 (by decide) (by decide) (by decide) h5 hit)
    (W.freshDirect8 (by decide) (by decide) (by decide) h5 hit)
  rcases h34 with h|h <;>
    exact W.freshTwice8 (by decide) (by decide) (by decide) (by decide) (by decide) h5 hit h

lemma close : False := by
  have hn : ¬ W.N 5 ⊆ {W.v 5} := fun h => D.five
    (Subset.antisymm h (singleton_subset_iff.mpr (W.v_in 5 (by decide))))
  obtain ⟨e,he,hne⟩ := not_subset.mp hn
  rw [mem_singleton] at hne
  have hc := W.v_in 4 (by decide)
  have hce : W.v 4 ≠ e := fun h => W.near (h ▸ hc) he
  have h (r) := D.cover (r:=r) hc hce (D.outside he hne)
    (fun h => D.two 5 (by decide) (by decide) (h ▸ he))
    (fun h => D.three 5 (by decide) (by decide) (h ▸ he))
  have h4 : W.N 4 = {W.v 4} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ hc⟩
    exact (h r (mem_compl.mp (D.P.early (by decide : 4 < 5) hr))
      (fun e => D.two 4 (by decide) (by decide) (e ▸ hr))
      (fun e => D.three 4 (by decide) (by decide) (e ▸ hr))).resolve_right
      (fun e => W.near (e ▸ hr) he)
  by_cases h6 : W.v 4 ∈ W.N 6
  · exact W.shortFresh8 D.P
      (W.freshDirect8 (by decide) (by decide) (by decide) h4 h6)
      (W.freshDirect8 (by decide) (by decide) (by decide) h4 h6)
      (W.freshDirect8 (by decide) (by decide) (by decide) h4 h6)
  have hi : W.N 6 = {W.v 6} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 6 (by decide)⟩
    by_contra he'
    rcases h r (D.outside hr he') (fun e => D.two 6 (by decide) (by decide) (e ▸ hr))
      (fun e => D.three 6 (by decide) (by decide) (e ▸ hr)) with e|e
    · exact h6 (e ▸ hr)
    exact W.near he (e ▸ hr)
  have ht := D.returns.2
  exact W.shortFresh8 D.P
    (W.freshTwice8 (by decide) (by decide) (by decide) (by decide) (by decide) hi ht h4)
    (W.freshTwice8 (by decide) (by decide) (by decide) (by decide) (by decide) hi ht h4)
    (W.freshDirect8 (by decide) (by decide) (by decide) hi ht)
end NLA.Statements.MF15.Eight.ShortPlace8
