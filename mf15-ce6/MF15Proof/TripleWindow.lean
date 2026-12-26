import MF15Proof.SaturatedTriple

/-! Compare a four-step return with the preceding gain. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
lemma trioWindow8 {R s D : ℝ} (hr : 0 < R) (hs : 0 < s)
    (ha : 0.06*R ≤ s) (hb : 0.82*R ≤ D) (hc : 1.25*R-1.75*s ≤ D) :
    R^3/16 ≤ s*D^2 ∧ 0.08*(R+s)*R^3 ≤ s*D^3 ∧ 0.08*(R+s)*R^4 ≤ s*D^4 := by
  rcases le_total s (0.073*R) with h|h
  · apply returnBand8 hr hs ha (show 1.12225*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.111*R) with i|i
  · apply returnBand8 hr hs h (show 1.05575*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.173*R) with j|j
  · apply returnBand8 hr hs i (show 0.94725*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.223*R) with k|k
  · apply returnBand8 hr hs j (show 0.85975*R ≤ D by linarith) <;> norm_num
  apply returnBand8 hr hs k hb <;> norm_num

variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma trioOrdinary8 {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase u,W.l i)
    {p q : ℕ} {i : Fin 6} (hp : 3 ≤ p) (hq : p < q) (hm : q ≤ 8)
    (hi : i ∈ W.N p) (hj : i ∈ W.N q)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.82*R ≤ D) (hc' : 1.25*R-1.75*W.s ≤ D) :
    (W.A^(q-2)) i W.j ≤ W.s*D^(q-p-1)*(W.A^(p-2)) i W.j := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hu hu').1
  have hr := h.pos
  have hsp := W.hs
  have hne : q ≠ p+1 := by rintro rfl; exact W.near hi hj
  obtain ⟨hy,h2,h3⟩ := W.weightedEarly hp hq hi hj h
  obtain ⟨ha2,ha3,ha4⟩ := trioWindow8 hr hsp ha hb hc'
  by_cases he : q=p+2
  · rw [show q-p-1=1 by omega,pow_one]
    exact (h2 he).trans (mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hb hsp.le,mul_pos hr hsp]) hy.le)
  by_cases hf : q=p+3
  · rw [show q-p-1=2 by omega]
    exact (h3 hf).trans (mul_le_mul_of_nonneg_right ha2 hy.le)
  let T := (univ.erase z).erase u
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hu,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hw := uniformEntry W.ha W.hd W.hl W.hs i W.j hp hq (by omega) (W.inN.mp hi) (W.inN.mp hj)
    a b c d z hab hac had hbc hbd hcd (hn a (by rw [ht]; simp)) (hn b (by rw [ht]; simp))
    (hn c (by rw [ht]; simp)) (hn d (by rw [ht]; simp)) hz
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    rw [hR,show (univ.erase z).erase u=T from rfl,ht]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  dsimp only at hw
  rw [← heq] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ hy.le)
  rcases (show q-p-1=3 ∨ q-p-1=4 by omega) with e|e
  · rw [e]; linarith only [ha3]
  · rw [e]; linarith only [ha4]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma trioMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.82*R ≤ D) (hc : 1.25*R-1.75*W.s ≤ D)
    (hD : ∀ r ∈ W.N 2, D ≤ W.A r r)
    (hret : ∀ r ∈ W.N 3, ∃ q, 3 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hd : 0 < D := by linarith only [hb,h.pos]
  have hs := W.hs
  let p : ℕ := 3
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

  have he := W.trioOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
  have hbnd : 0 ≤ bnd := mul_nonneg hs.le (pow_pos hd _).le
  have lower (u : Fin 6) (_ : u ∈ univ) :
      bnd*(-(W.A i u*W.col8 2 u)) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    by_cases hu : u ∈ W.N 2
    · have hpos : 0 < -W.col8 2 u := neg_pos.mpr (W.inN.mp hu)
      have hu2 := W.growEdge (i:=i) hd.le (hD u hu) (L-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hu2
      have hn : W.s*(-W.col8 2 u) ≤ W.col8 p u+M*Y u :=
        (W.budgetAfter8 u 2).trans (le_add_of_nonneg_right
          (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
      have hr := mul_le_mul hu2 hn (mul_pos hs hpos).le (powers_nn W.ha _ _ _)
      unfold bnd
      linarith only [hr]
    have hnn : 0 ≤ W.col8 2 u := le_of_not_gt fun ht => hu (W.inN.mpr ht)
    exact (mul_nonpos_of_nonneg_of_nonpos hbnd (neg_nonpos.mpr
      (mul_nonneg (W.ha _ _) hnn))).trans (mul_nonneg (powers_nn W.ha _ _ _) (hnon u))
  have hh := sum_le_sum lower
  have hmix := W.mixSum 2 1 i
  rw [pow_one] at hmix
  rw [← mul_sum,sum_neg_distrib,hmix] at hh
  change bnd*(-W.col8 p i) ≤ _ at hh
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hh
  have hsum : ∑ r, (W.A^L) i r*Y r = (W.A^(q-2)) i W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show L+(p-2)=q-2 by unfold L; omega]
  rw [W.mixSum,show p+L=q by unfold L; omega,hsum] at hh
  have hneg : W.col8 q i < 0 := W.inN.mp hqi
  have hm : M*(W.A^(q-2)) i W.j ≤ bnd*(-W.col8 p i) := by
    rw [eqi]
    exact (mul_le_mul_of_nonneg_left he hMpos.le).trans_eq (by unfold bnd L Y; ring)
  linarith only [hm,hh,hneg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.TrioFrame8
open Finset Matrix
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D

lemma fourth (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k) : W.N 4 = {W.v 4} := by
  ext w
  rw [mem_singleton]
  refine ⟨fun hw => ?_,fun e => e.symm ▸ W.v_in 4 (by decide)⟩
  by_cases hh : w ∈ W.suffix 3
  · exact (D.P.marked hh hw).2.2.symm
  exfalso
  have hu := W.v_in 2 (by decide)
  have hwu : w ≠ W.v 2 := fun e => two 4 (by decide) (by decide) (e ▸ hw)
  have hnu : W.v 2 ∉ W.suffix 3 := mem_compl.mp (D.P.early (by decide : 2 < 3) hu)
  have hd := W.fresh_lt (m:=2) hw (by rw [D.second,mem_singleton]; exact hwu)
  by_cases h3 : W.N 3 ⊆ W.suffix 3
  · have hret (i) (hi : i ∈ W.N 3) := D.later hi (h3 hi)
    have hl := W.afterAll D.spec (by decide : 2 ≤ 3)
      (fun i hi => by obtain ⟨q,hq,_,hh⟩ := hret i hi; exact ⟨q,hq,hh⟩) (by decide : 3 < 4) hw
    have hpair := D.pair hwu hh hnu
    refine W.trioMaximum8 D.hz D.hy D.hy' D.hR (D:=W.A (W.v 2) (W.v 2)) D.hs
      (by linarith only [hpair,D.large.1,hl]) (by linarith only [hpair,D.large.2,hd]) ?_ hret
    intro r hr
    rw [D.second,mem_singleton] at hr
    subst r
    exact le_rfl
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h3
  have hwa : w ≠ a := fun e => W.near ha (e ▸ hw)
  have hua : W.v 2 ≠ a := fun e => W.near hu (e.symm ▸ ha)
  have hq := D.P.triple hwu hwa hua hh hnu ha'
  have h1 : W.N 1 = {w} := by
    have hsub (i) (hi : i ∈ W.N 1) : i=w := by
      have ht := D.support hq 1 (by decide) hi
      rw [mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with e|e|e
      · exact e
      · exact (W.near hi (e.symm ▸ hu)).elim
      exact (D.noOne hi (e.symm ▸ ha)).elim
    ext i
    rw [mem_singleton]
    have hv := W.v_in 1 (by decide)
    exact ⟨hsub i,fun e => (e.trans (hsub _ hv).symm).symm ▸ hv⟩
  exact (W.inN.mp hw).not_ge (D.keep hwu hwa hua hq h1 hd.le)
end NLA.Statements.MF15.Eight.TrioFrame8

namespace NLA.Statements.MF15.Eight
lemma trioBand8 {R s d : ℝ} (hr : 0 < R) (hs : 0.06*R ≤ s) (h : 1.25*R-1.75*s ≤ d)
    (hh : 0.25*R+0.82^2*R^2/(0.82*R+s) ≤ d) : R^4/12 ≤ s*d^3 := by
  have hp : 0 < s := by linarith only [hr,hs]
  have hd (a b : ℝ) (ha : a*R ≤ s) (hb : b*R ≤ d) (hb' : 0 ≤ b) (hab : 1 ≤ 12*a*b^3) :
      R^4/12 ≤ s*d^3 := by
    linarith only [mul_le_mul_of_nonneg_right hab (pow_nonneg hr.le 4),
      mul_le_mul_of_nonneg_right ha (pow_nonneg (mul_nonneg hb' hr.le) 3),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hb' hr.le) hb 3) hp.le]
  have hD (a b : ℝ) (ha : s ≤ a*R) (hb : 0 ≤ b-0.25)
      (hk : (b-0.25)*(0.82+a) ≤ 0.82^2) : b*R ≤ d := by
    refine le_trans ?_ hh
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg R),
      mul_le_mul_of_nonneg_left ha (mul_nonneg hb hr.le)]
  rcases le_total s (0.07*R) with a|a
  · exact hd _ 1.12 hs (by linarith only [h,a,hr]) (by norm_num) (by norm_num)
  rcases le_total s (0.1*R) with b|b
  · exact hd _ 1.075 a (by linarith only [h,b]) (by norm_num) (by norm_num)
  rcases le_total s (0.17*R) with c|c
  · exact hd _ 0.95 b (by linarith only [h,c,hr]) (by norm_num) (by norm_num)
  rcases le_total s (0.4*R) with d'|d'
  · exact hd _ 0.8 c (hD _ _ d' (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  rcases le_total s (1*R) with e|e
  · exact hd _ 0.61 d' (hD _ _ e (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  rcases le_total s (2.5*R) with f|f
  · exact hd _ 0.45 e (hD _ _ f (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  rcases le_total s (6*R) with g|g
  · exact hd _ 0.34 f (hD _ _ g (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  exact hd _ 0.25 g ((le_add_of_nonneg_right (by positivity)).trans hh) (by norm_num) (by norm_num)

namespace TrioFrame8
open Finset Matrix
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D
lemma diagonal (h3 : ¬W.N 3 ⊆ W.suffix 3) :
    let d := W.A (W.v 2) (W.v 2)
    R/4 ≤ d ∧ R^4/12 ≤ W.s*d^3 := by
  intro d
  obtain ⟨w,hw,hb⟩ := not_subset.mp h3
  have he : w ≠ W.v 2 := fun e => W.near (W.v_in 2 (by decide)) (e ▸ hw)
  have hp : D.γ ≤ W.A w w+d := D.pair he hb
    (mem_compl.mp (D.P.early (by decide : 2 < 3) (W.v_in 2 (by decide))))
  have hs := W.hs
  have hr := D.spec.pos
  have hc := D.light.1
  have hc' : 0 < D.c := by linarith only [hc,hr]
  have hw' := (D.outside hw hb).1
  have hu : W.s*D.c/(W.s+D.c) ≤ W.s := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg W.s]
  have hg : 0.25*R+0.82^2*R^2/(0.82*R+W.s) ≤ d := by
    have hL : 0.82^2*R^2/(0.82*R+W.s) ≤ D.c^2/(W.s+D.c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) hs.le,
        mul_le_mul_of_nonneg_right hc (show 0 ≤ 0.82*R*D.c by positivity)]
    have heq : W.s*D.c/(W.s+D.c)+D.c^2/(W.s+D.c) = D.c := by
      rw [← add_div,div_eq_iff (by positivity)]
      ring
    unfold γ at hp
    linarith only [hL,hp,hw',D.secondRoot,heq]
  exact ⟨by linarith only [hg,show 0 ≤ 0.82^2*R^2/(0.82*R+W.s) by positivity],
    trioBand8 hr D.hs (by linarith only [hp,D.large.2,hw',hu]) hg⟩
end TrioFrame8
end NLA.Statements.MF15.Eight
