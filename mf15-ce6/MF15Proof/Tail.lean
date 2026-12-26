import MF15Proof.TripleClosure

/-! Exclude a first return at six by comparing the last three layers.
Control later dips of the fourth selected row in a four-row suffix. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma tailSquare8 {R ρ S : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    (hm : 1-0.56*R ≤ S) : (W.A^2).trace + R^2/2 ≤ S^2 := by
  have hr : 0 ≤ ρ-R/4 := by linarith only [h.rho,h.small]
  have hx : 0 ≤ 1-ρ-R-R/4 := by linarith only [h.small]
  have ht : 0 ≤ 1-0.56*R := by linarith only [h.small,h.rho]
  unfold SquareBound at hs
  linarith only [pow_le_pow_left₀ ht hm 2,hs,mul_nonneg hr hx,mul_nonneg hr h.pos.le,
    mul_nonneg hx h.pos.le,sq_nonneg R]

lemma tailGain8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : 1-0.56*R ≤ W.A a a+W.A b b+W.A c c) (hc : W.A c c ≤ W.s)
    (ha : W.N 2 = {a}) (hb : W.N 3 = {b}) :
    R^2/4*(-W.col8 3 b) ≤ W.col8 5 b := by
  have hsq := W.tailSquare8 h hs hm
  let B := ({a,c,b} : Finset (Fin 6))ᶜ
  have hB : 0 ≤ ∑ i ∈ B, W.A i i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := W.chargedSquare a c b hac hab hbc.symm
  have he : (W.A^2) b b = W.A b a*W.A a b+(W.A b c*W.A c b+W.A b b*W.A b b)+
      ∑ i ∈ B, W.A b i*W.A i b := by
    rw [sq, Matrix.mul_apply,← sum_add_sum_compl ({a,c,b} : Finset _),
      sum_insert (by simp [hac,hab]),sum_pair hbc.symm]
  have hl : R^2/4 ≤ W.s*(W.A a a+W.A b b)+W.A b b*(W.A a a+W.A b b)-(W.A^2) b b := by
    unfold B at hB he
    dsimp only at ht
    linarith only [hsq,ht,hB,he,mul_nonneg (W.ha a c) (W.ha c a),
      mul_le_mul_of_nonneg_right hc (add_nonneg (W.ha a a) (W.ha b b))]
  have hpos : 0 < -W.col8 3 b := neg_pos.mpr (W.inN.mp (by simp [hb]))
  have hg := W.skipStart8 ha hb
  change _ + _ ≤ W.col8 5 b at hg
  linarith only [hg,mul_le_mul_of_nonneg_right hl hpos.le]

lemma tailCost8 {R s t : ℝ} (hR : 0 < R) (ht : 6*t < s*R) (hh : 16*s*t ≤ R^3) :
    t ≤ R^2/8 := by
  rcases le_total s (0.75*R) with h|h
  · linarith only [ht,mul_le_mul_of_nonneg_right h hR.le]
  by_contra! he
  linarith only [hh,mul_le_mul h he.le (by positivity) (by linarith : 0 ≤ s),
    pow_pos hR 3]

lemma tailPay8 {R : ℝ} {b d : Fin 6} (hne : b ≠ d)
    (hb : W.N 3 = {b}) (hd : W.N 5 = {d})
    (hg : R^2/4*(-W.col8 3 b) ≤ W.col8 5 b)
    (ht : (W.A^2) d d ≤ R^2/8) :
    R^2/8*(-W.col8 5 d) ≤ W.col8 7 d := by
  have hu := W.freshOne (k:=2) hb d
  have hn : 0 < -W.col8 5 d := neg_pos.mpr (W.inN.mp (by simp [hd]))
  have hh := pair_lower (fun r => (W.A^2) d r*W.col8 5 r) d b hne.symm (by
    intro r hr _
    refine mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => hr ?_)
    have h' := W.inN.mpr h
    rwa [hd,mem_singleton] at h')
  rw [W.mixSum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu (show 0 ≤ R^2/4 by positivity),
    mul_le_mul_of_nonneg_left hg (powers_nn W.ha 2 d b),mul_le_mul_of_nonneg_right ht hn.le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset

structure TailSix8 (W : Eight) (j : ℕ) : Prop where
  P : W.FirstPair8 6 j
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k
  four : ∀ k, 4 < k → k ≤ 8 → W.v 4 ∉ W.N k

namespace TailSix8
variable {W : Eight} {j : ℕ} (D : W.TailSix8 j)
include D

lemma endEq : W.v 8 = W.v 6 := by
  have hj := D.P.lt
  have hu := D.P.hi
  have he := D.P.eq
  rcases (show j=7 ∨ j=8 by omega) with rfl|rfl
  · exact (W.different 6 (by decide) he).elim
  exact he

lemma last : W.v 6 ∈ W.N 8 := D.endEq ▸ W.v_in 8 (by decide)

lemma ne {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) (hu : l ≤ 7) : W.v k ≠ W.v l := by
  by_cases h : k < 6
  · exact (D.P.earlier k hk h l hl (by omega)).symm
  rw [show k=6 by omega,show l=7 by omega]
  exact (W.different 6 (by decide)).symm

lemma full : ({W.v 2,W.v 3,W.v 4,W.v 5,W.v 6,W.v 7} : Finset _) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [D.ne (by decide : 2 ≤ 2) (by decide : 2 < 3) (by decide),
    D.ne (by decide : 2 ≤ 2) (by decide : 2 < 4) (by decide),
    D.ne (by decide : 2 ≤ 2) (by decide : 2 < 5) (by decide),
    D.ne (by decide : 2 ≤ 2) (by decide : 2 < 6) (by decide),
    D.ne (by decide : 2 ≤ 2) (by decide : 2 < 7) (by decide),
    D.ne (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide),
    D.ne (by decide : 2 ≤ 3) (by decide : 3 < 5) (by decide),
    D.ne (by decide : 2 ≤ 3) (by decide : 3 < 6) (by decide),
    D.ne (by decide : 2 ≤ 3) (by decide : 3 < 7) (by decide),
    D.ne (by decide : 2 ≤ 4) (by decide : 4 < 5) (by decide),
    D.ne (by decide : 2 ≤ 4) (by decide : 4 < 6) (by decide),
    D.ne (by decide : 2 ≤ 4) (by decide : 4 < 7) (by decide),
    D.ne (by decide : 2 ≤ 5) (by decide : 5 < 6) (by decide),
    D.ne (by decide : 2 ≤ 5) (by decide : 5 < 7) (by decide),
    D.ne (by decide : 2 ≤ 6) (by decide : 6 < 7) (by decide)]

lemma cover (r : Fin 6) :
    r=W.v 2 ∨ r=W.v 3 ∨ r=W.v 4 ∨ r=W.v 5 ∨ r=W.v 6 ∨ r=W.v 7 := by
  have h := mem_univ r
  rw [← D.full] at h
  simpa only [mem_insert,mem_singleton] using h

lemma six : W.N 6 = {W.v 6} := by
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 6 (by decide)⟩
  rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (D.two 6 (by decide) (by decide) hr).elim
  · exact (D.three 6 (by decide) (by decide) hr).elim
  · exact (D.four 6 (by decide) (by decide) hr).elim
  · exact (W.near (W.v_in 5 (by decide)) hr).elim
  · rfl
  exact (W.near hr (W.v_in 7 (by decide))).elim

lemma noSix {k : ℕ} (hk : k < 6) : W.v 6 ∉ W.N k := by
  intro h
  have := twiceOnly8 (by decide : 6 < 8) (W.v_in 6 (by decide)) D.last h
  omega

lemma double : W.v 7 ∈ W.N 4 := by
  by_contra h
  have h4 : W.N 4 = {W.v 4} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 4 (by decide)⟩
    rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (D.two 4 (by decide) (by decide) hr).elim
    · exact (D.three 4 (by decide) (by decide) hr).elim
    · rfl
    · exact (W.near hr (W.v_in 5 (by decide))).elim
    · exact (D.noSix (by decide) hr).elim
    exact (h hr).elim
  have hh : 6 ≤ (univ.erase (W.v 6)).card := by
    apply W.freshCount8
    · intro k hk r hr
      exact mem_erase.mpr ⟨fun e => D.noSix hk (e ▸ hr),mem_univ _⟩
    intro k hk hl
    by_cases hh : k ≤ 4
    · exact W.freshTwice8 (by decide) (by decide) (by decide) hh (by omega) D.six D.last h4
    exact W.freshDirect8 (by decide) (by omega) (by omega) D.six D.last
  simp at hh
end TailSix8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.TailSix8
open Finset
variable {W : Eight} {j : ℕ} (D : W.TailSix8 j)
include D

lemma five : W.N 5 = {W.v 5} := by
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 5 (by decide)⟩
  rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (D.two 5 (by decide) (by decide) hr).elim
  · exact (D.three 5 (by decide) (by decide) hr).elim
  · exact (D.four 5 (by decide) (by decide) hr).elim
  · rfl
  · exact (D.noSix (by decide) hr).elim
  exact (W.near D.double hr).elim

lemma noFive {k : ℕ} (hk : k < 5) : W.v 5 ∉ W.N k := by
  obtain ⟨r,hr,hfresh⟩ := W.freshDirect8 (by decide) (by decide : 5 ≤ 6) (by decide) D.six D.last
  rw [D.five,mem_singleton] at hr
  exact hr ▸ hfresh k hk

lemma noSeven {k : ℕ} (hk : k < 4) : W.v 7 ∉ W.N k := by
  intro h
  have := twiceOnly8 (by decide : 4 < 7) D.double (W.v_in 7 (by decide)) h
  omega

lemma third : W.N 3 = {W.v 3} := by
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in 3 (by decide)⟩
  rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (D.two 3 (by decide) (by decide) hr).elim
  · rfl
  · exact (W.near hr (W.v_in 4 (by decide))).elim
  · exact (D.noFive (by decide) hr).elim
  · exact (D.noSix (by decide) hr).elim
  exact (D.noSeven (by decide) hr).elim

lemma early {k : ℕ} (hk : k < 3) {r : Fin 6} (hr : r ∈ W.N k) :
    r = W.v 2 ∨ r = W.v 4 := by
  obtain ⟨u,hu,hf⟩ := W.freshTwice8 (by decide) (by decide) (by decide) (by decide : 3 ≤ 5)
    (by decide) D.six D.last D.five
  rw [D.third,mem_singleton] at hu
  subst u
  rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact (hf k hk hr).elim
  · exact .inr rfl
  · exact (D.noFive (by omega) hr).elim
  · exact (D.noSix (by omega) hr).elim
  exact (D.noSeven (by omega) hr).elim

lemma second : W.N 2 = {W.v 2} := by
  have h := W.v_in 1 (by decide)
  have he := (D.early (by decide) h).resolve_left
    (fun e => W.near h (e.symm ▸ W.v_in 2 (by decide)))
  ext r
  rw [mem_singleton]
  exact ⟨fun hr => (D.early (by decide) hr).resolve_right
    (fun e => W.near h ((e.trans he.symm) ▸ hr)),fun e => e.symm ▸ W.v_in 2 (by decide)⟩

end NLA.Statements.MF15.Eight.TailSix8

namespace NLA.Statements.MF15.Eight.TailSix8
open Matrix Finset
variable {W : Eight} {j : ℕ} (D : W.TailSix8 j)
include D

lemma mass {R ρ : ℝ} (h : W.Spectral R ρ) (hd : W.D 5 ≤ 0.16*R) :
    1-0.56*R ≤ W.D 2+W.D 3+W.D 4 := by
  have ht : (∑ m ∈ Icc 6 8, W.D m) ≤ 36/100*R := by
    by_contra! hl
    have hr := h.pos
    linarith only [h.thin 6 8 (by decide) (by decide) (by decide) D.endEq,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hl.le 2]
  have he : W.suffix 2 = univ := by
    apply eq_univ_of_forall
    intro r
    rcases D.cover r with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem W.v (by decide)
  have hh := W.suffix_cost 2
  rw [he,W.tr] at hh
  have hstep (p : ℕ) (hp : p ≤ 8) : (∑ m ∈ Icc p 8,W.D m) =
      W.D p+∑ m ∈ Icc (p+1) 8,W.D m := by
    rw [← Ioc_insert_left hp,sum_insert (by simp)]
    rw [show Ioc p 8 = Icc (p+1) 8 by ext; simp]
  rw [hstep 2 (by decide),hstep 3 (by decide),hstep 4 (by decide),hstep 5 (by decide)] at hh
  linarith only [hh,ht,hd,h.pos]

lemma close {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hs : W.SquareBound R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').2.2.1
  obtain ⟨_,d,hd,_,hr,hc⟩ := W.backwardReturn8 hz hy hR (q:=5) (d:=1) (by decide)
    (by decide) rfl D.six D.last
  rw [D.five,mem_singleton] at hd
  subst d
  obtain ⟨hd1,hd2,_,hd4⟩ := hc.2 (by decide)
  have hi := W.v_in 6 (by decide)
  have hneg : W.col8 (6+2) (W.v 6) < 0 := W.inN.mp D.last
  have hpos : 0 < -W.col8 6 (W.v 6) := neg_pos.mpr (W.inN.mp hi)
  have hsp := W.hs
  have hp := h.pos
  obtain ⟨hi1,hi2,_⟩ := (W.backwardCharge8 hz hy hR hi
    (hneg.trans (by positivity))).2 (by decide)
  have h24 := D.ne (by decide : 2 ≤ 2) (by decide : 2 < 4) (by decide)
  have hf := W.fresh_lt (m:=2) (W.v_in 4 (by decide)) (by simp [D.second,h24.symm])
  have hg := W.tailGain8 h hs (W.different 2 (by decide)).symm h24
    (W.different 3 (by decide)).symm (D.mass h (by unfold Eight.D;linarith only [hd4]))
    hf.le D.second D.third
  have hl := W.tailPay8 (D.ne (by decide) (by decide : 3 < 5) (by decide))
    D.third D.five hg (tailCost8 hp hd1 hd2)
  have ht : 0 < -W.col8 5 (W.v 5) := neg_pos.mpr (W.inN.mp (W.v_in _ (by decide)))
  exact hr.not_ge ((mul_le_mul_of_nonneg_right (tailCost8 hp hi1 hi2) ht.le).trans hl)

end NLA.Statements.MF15.Eight.TailSix8

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma unchosenEarly8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.82*R ≤ D) (hc : 1.25*R-1.75*W.s ≤ D)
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

  have he := W.trioOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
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

structure FourthPlace8 (W : Eight) (w : Fin 6) (j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  hb : (W.suffix 4).card=4
  hj : 4 < j
  hm : j ≤ 8
  hn : W.v 4 ∈ W.N j
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  hn3 : w ∈ W.N 3
  out3 : w ∉ W.suffix 4

namespace FourthPlace8
variable {W : Eight} {w : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.FourthPlace8 w j z y R)
include P
lemma spectral : W.Spectral R (W.l z) := P.hR.symm ▸ (W.duoAt P.hz P.hy P.hy').1

lemma future {r : Fin 6} (hr : r ∈ W.suffix 4) :
    ∃ k, 4 < k ∧ k ≤ 8 ∧ r ∈ W.N k := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hl,hh⟩ := mem_Icc.mp hq
  rcases hl.eq_or_lt with e|e
  · subst q
    exact ⟨j,P.hj,P.hm,P.hn⟩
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
    rw [card_compl,P.hb,card_pair (fun (e : W.v 2 = w) => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hn3))]; decide
  have he := mem_compl.mpr hr
  rwa [hc,mem_insert,mem_singleton] at he

lemma within4 : W.N 4 ⊆ W.suffix 4 := by
  intro r hr
  by_contra h
  rcases P.outside h with rfl|rfl
  · exact P.two 4 (by decide) (by decide) hr
  exact W.near (P.hn3) hr

lemma mass :
    let D := W.A (W.v 2) (W.v 2)+W.A w w-W.l z
    0.82*R ≤ D ∧ 1.25*R-1.75*W.s ≤ D := by
  let T := futureD W.A W.v 4 8
  let H := futureH W.A W.v 4 8
  have h := P.spectral
  obtain ⟨hl,hs,hb,_⟩ := W.unchosen8 (by decide) (by decide) P.hj P.hn h
  have hv : W.D 4+T < 0.4*R := by
    by_contra! hh
    have hr := h.pos
    linarith only [hl,future_sq W.A W.v 4 8,sq_nonneg R,pow_le_pow_left₀ (W.d_nn 4) hb.le 2,
      pow_le_pow_left₀ (by positivity) hh 2]
  have hm := W.suffix_cost 4
  rw [← Ioc_insert_left (by decide : 4 ≤ 8),sum_insert (by simp)] at hm
  change _ ≤ W.D 4+T at hm
  have he : W.v 2 ≠ w := fun e => W.near (W.v_in 2 (by decide)) (e.symm ▸ P.hn3)
  have hc : (W.suffix 4)ᶜ = {W.v 2,w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr P.out2)
      (singleton_subset_iff.mpr (mem_compl.mpr P.out3))) ?_
    rw [card_compl,P.hb,card_pair he];decide
  have ht := sum_add_sum_compl (W.suffix 4) (fun i => W.A i i)
  rw [hc,sum_pair he,W.tr] at ht
  dsimp only
  constructor <;> linarith only [hs,hv,hm,h.small,h.pos,ht]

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
  have hg := W.coupledGain hsp (m:=0) (x:=W.v 2) (D:=0.82*R) h13
    (by simp [h1]) hne (by linarith only [P.mass.1,hsp.pos])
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
  exact (W.inN.mp P.hn3).not_ge ((by positivity : 0 ≤ 0.82*R*(W.s*(-W.col8 1 (w)))).trans hg)

lemma secondHit : ∃ r ∈ W.N 2, r ∈ W.suffix 4 := by
  by_contra! hout
  let u := W.v 2
  have hu1 : u ∈ W.N 2 := W.v_in _ (by decide)
  have h1 : W.N 2 = {u} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (P.outside (hout r hr)).resolve_right
      (fun e => W.near hr (e.symm ▸ P.hn3)),fun e => e.symm ▸ hu1⟩
  have h2 (r) (hr : r ∈ W.N 3) (hne : r ≠ w) : ∃ q, 3 < q ∧ r ∈ W.N q := by
    have hm : r ∈ W.suffix 4 := by
      by_contra hn
      have e := (P.outside hn).resolve_right hne
      exact W.near (W.v_in 2 (by decide)) (e ▸ hr)
    obtain ⟨q,hq,_,hqr⟩ := P.future hm
    exact ⟨q,by omega,hqr⟩
  have h := P.spectral
  let D := W.A u u+W.A w w-W.l z
  have hd : 0.82*R ≤ D := P.mass.1
  have hd' : 1.25*R-1.75*W.s ≤ D := P.mass.2
  have hg := W.coupledGain h (m:=1) (v:=u) (x:=w) (D:=D) hu1
    (by simp [h1]) (fun e => W.near hu1 (e ▸ P.hn3))
    (by unfold D; linarith) (by linarith only [hd,h.pos]) h2
  exact W.unchosenMaximum8 P.hz P.hy P.hy' P.hR P.hs hd hd' (m:=1) (by decide) h1
    (by unfold D; linarith only [h.diag w]) hg (fun _ hr => P.future (P.within4 hr))

lemma thirdHit : ∃ r ∈ W.N 3, r ∈ W.suffix 4 := by
  by_contra! hall
  have h3 : W.N 3 = {w} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (P.outside (hall r hr)).resolve_left
      (fun e => P.two 3 (by decide) (by decide) (e ▸ hr)),fun e => e.symm ▸ P.hn3⟩

  exact W.unchosenEarly8 P.hz P.hy P.hy' P.hR P.hs P.mass.1 P.mass.2 h3
    (by linarith only [P.spectral.diag (W.v 2)]) (fun _ hr => P.future (P.within4 hr))
end FourthPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.FourthPlace8
open Finset Matrix
variable {W : Eight} {w : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.FourthPlace8 w j z y R)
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
    rw [card_image_of_injOn hinj,P.hb,Nat.card_Icc]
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

lemma inj : Set.InjOn W.v ↑(Icc 5 8) := by
  intro k hk l hl he
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
  have hb : W.v k ∈ W.suffix 4 := mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,hk2⟩)
  obtain ⟨f,hf,hs⟩ := P.layers
  obtain ⟨m,hm,he'⟩ := hs _ hb
  have ha : W.v k ∈ W.N m :=
      (mem_inter.mp (show W.v k ∈ W.N m ∩ W.suffix 4 by simp [hf m hm,he'])).1
  have hm' := (mem_Icc.mp hm).2
  have hh := twiceOnly8 (show m < k by omega) ha (W.v_in k hk2) (he.symm ▸ W.v_in l hl2 : W.v k ∈ W.N l)
  omega

end NLA.Statements.MF15.Eight.FourthPlace8

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
lemma unchosenFourth8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.06*R ≤ W.s)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k)
    (three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k)
    (hb : (W.suffix 4).card = 4)
    {q : ℕ} (hq : 4 < q) (h8 : q ≤ 8) : W.v 4 ∉ W.N q := by
  intro hn
  have ho : W.v 3 ∉ W.suffix 4 := by
    intro hx
    obtain ⟨k,hk,he⟩ := mem_image.mp hx
    obtain ⟨hl,ht⟩ := mem_Icc.mp hk
    exact three k hl ht (he ▸ W.v_in k ht)
  have P : W.FourthPlace8 (W.v 3) q z y R :=
    ⟨hb,hq,h8,hn,hz,hy,hy',hR,hs,two,W.v_in 3 (by decide),ho⟩
  have he : W.suffix 5 = W.suffix 4 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hu⟩)
    rw [hb]
    unfold suffix
    rw [card_image_of_injOn P.inj,Nat.card_Icc]
  have hh : W.v 4 ∈ W.suffix 5 := he.symm ▸ mem_image_of_mem W.v (show 4 ∈ Icc 4 8 by decide)
  obtain ⟨k,hk,hv⟩ := mem_image.mp hh
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact FourPlace8.close (W:=W) (j:=k) (z:=z) (y:=y) (R:=R)
    ⟨⟨by decide,hl,hu,hv,hb⟩,hz,hy,hy',hR,hs,two,ho⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset

lemma Eight.FirstPair8.cardStep {W : Eight} {p j k : ℕ} (P : W.FirstPair8 p j)
    (hk : 2 ≤ k) (hu : k < p) :
    (W.suffix k).card=(W.suffix (k+1)).card+1 := by
  have hm := P.lt
  have ht := P.hi
  have hn : W.v k ∉ W.suffix (k+1) := by
    intro h
    obtain ⟨l,hl,he⟩ := mem_image.mp h
    exact P.earlier k hk hu l (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 he
  have he : W.suffix k = insert (W.v k) (W.suffix (k+1)) := by
    unfold Eight.suffix
    rw [← Ioc_insert_left (by omega : k ≤ 8),image_insert,
      show Ioc k 8 = Icc (k+1) 8 by ext; simp]
  rw [he,card_insert_of_notMem hn]

end NLA.Statements.MF15
