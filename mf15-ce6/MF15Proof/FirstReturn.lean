import MF15Proof.FourLayers

/-! Classify the first repeated selection using its suffix size.
Derive shared bounds when levels five to eight use three rows.
Iterate a three-row block and compare its third and fourth powers. -/

namespace NLA.Statements.MF15.Eight
open Finset
variable (W : Eight)

structure FirstPair8 (p j : ℕ) : Prop where
  start : 3 ≤ p
  lt : p < j
  hi : j ≤ 8
  eq : W.v j = W.v p
  earlier : ∀ k, 2 ≤ k → k < p → ∀ l, k < l → l ≤ 8 → W.v l ≠ W.v k

lemma firstPair8 (two : ∀ q, 2 < q → q ≤ 8 → W.v 2 ∉ W.N q) :
    ∃ p j, W.FirstPair8 p j := by
  classical
  let T := (Icc 2 8).filter fun k => ∃ j, k < j ∧ j ≤ 8 ∧ W.v j = W.v k
  have ht : T.Nonempty := by
    by_contra h
    have hne (a b) (ha : a ∈ Icc 2 8) (hb : b ∈ Icc 2 8) (hl : a < b) (he : W.v b = W.v a) :
        False := h ⟨a,mem_filter.mpr ⟨ha,b,hl,(mem_Icc.mp hb).2,he⟩⟩
    have hi : Set.InjOn W.v ↑(Icc 2 8) := by
      intro a ha b hb he
      rcases lt_trichotomy a b with hl|hl|hl
      · exact (hne a b ha hb hl he.symm).elim
      · exact hl
      exact (hne b a hb ha hl he).elim
    have hc := card_le_univ ((Icc 2 8).image W.v)
    rw [card_image_of_injOn hi,Nat.card_Icc,Fintype.card_fin] at hc
    omega
  let p := T.min' ht
  obtain ⟨hp,j,hj,hu,he⟩ := mem_filter.mp (show p ∈ T from min'_mem _ _)
  have hp2 := (mem_Icc.mp hp).1
  have hp3 : 3 ≤ p := by
    by_contra! h
    have e : p = 2 := by omega
    exact two j (by omega) hu ((he.trans (congrArg W.v e)) ▸ W.v_in j hu)
  refine ⟨p,j,hp3,hj,hu,he,?_⟩
  intro k hk hkp l hl hlu hel
  exact hkp.not_ge (min'_le T k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,by omega⟩,l,hl,hlu,hel⟩))

variable {W} {p j : ℕ} (P : W.FirstPair8 p j)
include P
namespace FirstPair8

lemma spread : 9-p ≤ 2*(W.suffix p).card ∧ (W.suffix p).card ≤ 8-p := by
  constructor
  · have hh := card_eq_sum_card_fiberwise (s:=Icc p 8) (f:=W.v) (t:=W.suffix p)
      (fun m hm => mem_image_of_mem W.v hm)
    have hu (i) (_ : i ∈ W.suffix p) : ((Icc p 8).filter (fun m => W.v m = i)).card ≤ 2 := by
      refine le_trans (card_le_card (filter_subset_filter _ ?_)) (W.counts i)
      intro k hk
      exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
    rw [Nat.card_Icc] at hh
    have hm := sum_le_sum hu
    rw [sum_const,smul_eq_mul,mul_comm] at hm
    exact hh.le.trans hm
  · have hs : W.suffix p ⊆ W.suffix (p+1) := by
      intro r hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
      obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      rcases h1.eq_or_lt with e|e
      · subst k
        exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨P.lt,P.hi⟩,P.eq⟩
      exact mem_image_of_mem _ (mem_Icc.mpr ⟨e,h2⟩)
    have hc := (card_le_card hs).trans (card_image_le (s:=Icc (p+1) 8) (f:=W.v))
    rw [Nat.card_Icc] at hc
    omega

def shapes (p b : ℕ) : Prop :=
    (p=3 ∧ b=3) ∨ (p=3 ∧ b=4) ∨ (p=4 ∧ b=3) ∨
    (p=5 ∧ b=2) ∨ (p=5 ∧ b=3) ∨ (p=6 ∧ b=2)

lemma classify {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hy : y ∈ univ.erase z) (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) (hs : 0.06*R ≤ W.s)
    (two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k) :
    shapes p (W.suffix p).card := by
  have h := (W.duoAt hz hy hy').1
  have hp := P.start
  have hj := P.lt
  have hu := P.hi
  have hb := W.suffix_card h (by omega : 2 ≤ p) hj hu P.eq
  obtain ⟨hl,hm⟩ := P.spread
  have hd : j ≠ p+1 := by
    intro he
    exact W.different p (by omega) (he ▸ P.eq)
  have hn : p=4 → (W.suffix p).card ≠ 4 := by
    rintro rfl hc
    apply FourPlace8.close (W:=W) (j:=j) (z:=z) (y:=y) (R:=R)
    refine ⟨⟨by decide,hj,hu,P.eq,hc⟩,hz,hy,hy',hR,hs,two,?_⟩
    intro hv
    obtain ⟨k,hk,he⟩ := mem_image.mp hv
    exact P.earlier 3 (by decide) (by decide) k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 he
  unfold shapes
  omega
end FirstPair8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma wideMass8 {p j : ℕ} (P : W.FirstPair8 p j) (hp : p=4 ∨ p=5)
    (hb : (W.suffix 5).card=3) {R ρ : ℝ} (h : W.Spectral R ρ) :
    (∑ r ∈ W.suffix 5, W.A r r) < 0.31*R := by
  have hh : W.suffix 5 ⊆ (Ioc p 8).image W.v := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    by_cases he : k=p
    · subst k
      exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨P.lt,P.hi⟩,P.eq⟩
    exact mem_image_of_mem _ (mem_Ioc.mpr ⟨by omega,hu⟩)
  let M := ∑ r ∈ W.suffix 5, W.A r r
  let T := futureD W.A W.v p 8
  let H := futureH W.A W.v p 8
  have hm : M ≤ T := (sum_le_sum_of_subset_of_nonneg (f:=fun i => W.A i i)
    hh (fun i _ _ => W.ha i i)).trans (sum_image_le_of_nonneg fun i _ => W.ha i i)
  have hh' : (∑ i ∈ W.suffix 5, W.A i i^2) ≤ H :=
    (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => sq_nonneg _)).trans
      (sum_image_le_of_nonneg fun i _ => sq_nonneg _)
  have hs : (∑ i ∈ W.suffix 5,(2*M/3*W.A i i-M^2/9)) ≤ ∑ i ∈ W.suffix 5,W.A i i^2 := by
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (W.A i i-M/3)]
  rw [sum_sub_distrib,← mul_sum,sum_const,hb,nsmul_eq_mul] at hs
  change 2*M/3*M-↑(3:ℕ)*(M^2/9) ≤ _ at hs
  norm_num at hs
  have hn : W.v p ∈ W.N j := P.eq ▸ W.v_in j P.hi
  have hl := (W.unchosen8 P.start (by omega) P.lt hn h).1
  have ht : 0 ≤ T := future_nn W.ha W.v _ _
  have hr := h.pos
  by_contra! hv
  change 0.31*R ≤ M at hv
  linarith only [hs,hh',hl,pow_le_pow_left₀ (by positivity) (hv.trans hm) 2,
    pow_le_pow_left₀ (by positivity) hv 2,mul_nonneg (W.d_nn p) ht,sq_nonneg R]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure CommonPlace8 (W : Eight) (p j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  P : W.FirstPair8 p j
  hp : p=4 ∨ p=5
  card : (W.suffix 5).card=3
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  three : ∀ k, 3 < k → k ≤ 8 → W.v 3 ∉ W.N k
  four : p=5 → ∀ k, 4 < k → k ≤ 8 → W.v 4 ∉ W.N k

namespace CommonPlace8
variable {W : Eight} {p j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 p j z y R)
include D
lemma spec : W.Spectral R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').1
lemma square : W.SquareBound R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').2.2.1

lemma mass : (∑ r ∈ W.suffix 5, W.A r r) < 0.31*R := W.wideMass8 D.P D.hp D.card D.spec

lemma returnAt : W.v p ∈ W.N j := D.P.eq ▸ W.v_in j D.P.hi

lemma out2 : W.v 2 ∉ W.suffix 5 := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact D.two k (by omega) hu (he ▸ W.v_in k hu)
lemma out3 : W.v 3 ∉ W.suffix 5 := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact D.three k (by omega) hu (he ▸ W.v_in k hu)

lemma triple {w : Fin 6} (hw : w ∉ W.suffix 5) (ha : W.v 2 ≠ w) (hb : W.v 3 ≠ w) :
    (W.suffix 5)ᶜ = {W.v 2,W.v 3,w} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr D.out2)
    (insert_subset (mem_compl.mpr D.out3) (singleton_subset_iff.mpr (mem_compl.mpr hw)))) ?_
  rw [card_compl,D.card]
  simp [ha,hb,(W.different 2 (by decide)).symm]

lemma trace {w : Fin 6} (hw : w ∉ W.suffix 5) (ha : W.v 2 ≠ w) (hb : W.v 3 ≠ w) :
    1-0.31*R ≤ W.A (W.v 2) (W.v 2)+W.A (W.v 3) (W.v 3)+W.A w w := by
  have h := sum_add_sum_compl (W.suffix 5) (fun i => W.A i i)
  rw [D.triple hw ha hb,W.tr,sum_insert (by simp [ha,(W.different 2 (by decide)).symm]),sum_pair hb] at h
  linarith only [h,D.mass]
end CommonPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
set_option maxHeartbeats 1000000 in
lemma deepEntry8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) {q : ℕ} (hq : n+5 ≤ q) (hq' : q ≤ n+7) (h5n : x ∈ W.N q) :
    (W.A^(n+5)) x W.j ≤ R^4/12*(W.A^(n+1)) x W.j := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  obtain ⟨hu,hw⟩ := W.returnEntry8 hz hy hy' hR hn h3 hq hq' h5n
  have hr := h.pos
  have hs := W.hs
  have h1 : 0 < W.col8 (n+1) x := by
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have h2 : 6*W.col8 (n+2) x ≤ R*W.col8 (n+1) x := by
      rw [he]
      exact (charge_local W.ha W.hd W.hl hs x W.j (by omega : 3 ≤ n+3)
        (by omega : n+3 < q) (W.inN.mp h3) (W.inN.mp h5n) a b c d hab hac had hbc hbd hcd).1
    have hp : W.col8 (n+3) x+W.s*W.col8 (n+2) x = (W.A^(n+3)) x W.j :=
      lev_pair W.hd hs (n+3) x W.j
    have hx : W.col8 (n+3) x < 0 := W.inN.mp h3
    have ht : 0 < W.col8 (n+2) x := pos_of_mul_pos_right
      (show 0 < W.s*W.col8 (n+2) x by linarith only [hx,hp,powers_nn W.ha (n+3) x W.j]) hs.le
    exact pos_of_mul_pos_right ((show 0 < 6*W.col8 (n+2) x by positivity).trans_le h2) hr.le
  obtain ⟨u,v,hne,hd⟩ := h.duo
  have hratio : W.col8 (n+1) x ≤ (W.l u+W.l v)*W.col8 n x :=
    pre_ratio W.ha W.hd W.hl hs (by omega : 3 ≤ n+3) (by omega : n+3 < q)
      (W.inN.mp h3) (W.inN.mp h5n) u v hne (by omega : 2 ≤ n+1) (by omega)
  have hx := pos_of_mul_pos_right (h1.trans_le hratio) (add_pos (W.hl u) (W.hl v)).le
  have hg : (R+2*W.s)*W.col8 (n+1) x ≤ R*(W.A^(n+1)) x W.j := by
    have heq : W.col8 (n+1) x+W.s*W.col8 n x = (W.A^(n+1)) x W.j :=
      lev_pair W.hd hs (n+1) x W.j
    linarith only [mul_le_mul_of_nonneg_left (hratio.trans
      (mul_le_mul_of_nonneg_right hd hx.le)) hs.le,congrArg (fun z => R*z) heq]
  have h5 : W.col8 (n+5) x+W.s*W.col8 (n+4) x = (W.A^(n+5)) x W.j :=
    lev_pair W.hd hs (n+5) x W.j
  apply le_of_mul_le_mul_left _ (show 0 < R+2*W.s by positivity)
  have ht : 12*(W.A^(n+5)) x W.j ≤ (R+W.s)*R^3*W.col8 (n+1) x := by
    linarith only [h5,hu,mul_le_mul_of_nonneg_left hw hs.le]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ R+2*W.s by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ (R+W.s)*R^3 by positivity),
    mul_nonneg (show 0 ≤ W.s*R^4 by positivity) (powers_nn W.ha (n+1) x W.j)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma deepMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D P : ℝ} (hd : 0 < D) (hp2 : W.s*R/6 ≤ P) (hp3 : R^3/16 ≤ P*D) (hp4 : R^4/12 ≤ P*D^2)
    {u : Fin 6} (hu : W.N 2 = {u}) (hD : D ≤ W.A u u)
    (hg : P*(-W.col8 2 u) ≤ W.col8 4 u)
    (hret : ∀ r ∈ W.N 4, ∃ q, 4 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hs := W.hs
  have hr := h.pos
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp2
  let p : ℕ := 4
  have hp : 3 ≤ p := by decide
  have hp8 : p ≤ 8 := by decide
  let g := fun x => -W.col8 p x / (W.A^(p-2)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN
  obtain ⟨q,hq,hq8,hqi⟩ := hret i hi
  have hn1 : q ≠ p+1 := by rintro rfl; exact W.near hi hqi
  let L := q-p
  have hL : 2 ≤ L := by unfold L; omega
  have hL5 : L ≤ 5 := by unfold L; omega
  let bnd := P*D^(L-2)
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

  have he : (W.A^(q-2)) i W.j ≤ bnd*Y i := by
    obtain ⟨hy0,h2,h3⟩ := W.weightedEarly hp hq hi hqi h
    rcases (show q=6 ∨ q=7 ∨ q=8 by unfold p at *;omega) with rfl|rfl|rfl
    · have hh := (h2 rfl).trans (mul_le_mul_of_nonneg_right hp2 hy0.le)
      simpa [bnd,L,p,Y] using hh
    · have hh := (h3 rfl).trans (mul_le_mul_of_nonneg_right hp3 hy0.le)
      simpa [bnd,L,p,Y] using hh
    have hh := W.deepEntry8 hz hy hy' hR (n:=1) le_rfl hi (q:=8) (by decide) (by decide) hqi
    exact hh.trans (mul_le_mul_of_nonneg_right hp4 hy0.le)
  have hu1 := W.freshOne (k:=2) hu i
  have hpos : 0 < -W.col8 (2) u := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have hu2 := W.returnPad8 (t:=i) hd.le hD (L-2)
  rw [Nat.add_sub_of_le hL] at hu2
  have hn : P*(-W.col8 (2) u) ≤ W.col8 p u+M*Y u :=
    hg.trans (le_add_of_nonneg_right (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
  have hr := mul_le_mul hu2 hn (mul_pos hp' hpos).le (powers_nn W.ha _ _ _)
  have hlow : bnd*(-W.col8 p i) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    change -W.col8 p i ≤ _ at hu1
    have hbnd : 0 ≤ bnd := mul_nonneg hp'.le (pow_pos hd _).le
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
open Matrix Finset
variable (W : Eight)

lemma satCH8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (f : Fin 6 → ℝ) :
    let C := W.blockAct8 {w,u,a}
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    let T := W.A w w+W.A u u+W.A a a
    C (C (C f)) w = T*C (C f) w-E*C f w+F*f w := by
  simp [blockAct8,blockE8,detOut,hwu,hwa,hua]
  ring

lemma satLinear8 (Q : Finset (Fin 6)) (f g : Fin 6 → ℝ) (s : ℝ) (i : Fin 6) :
    W.blockAct8 Q (fun j => f j+s*g j) i = W.blockAct8 Q f i+s*W.blockAct8 Q g i := by
  simp only [blockAct8,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma satKeep8 {Q : Finset (Fin 6)} {i : Fin 6} (hi : i ∈ Q)
    {g : Fin 6 → ℝ} (hg : ∀ j, 0 ≤ g j) :
    W.A i i*g i ≤ W.blockAct8 Q g i :=
  single_le_sum (f:=fun j => W.A i j*g j) (fun j _ => mul_nonneg (W.ha _ _) (hg j)) hi

lemma satPositive8 {Q : Finset (Fin 6)} {g : Fin 6 → ℝ} (hg : ∀ j, 0 ≤ g j) (i) :
    0 ≤ W.blockAct8 Q g i := sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (hg j)

lemma satThird8 {Q : Finset (Fin 6)} (h1 : W.N 1 ⊆ Q) (h2 : W.N 2 ⊆ Q) (i) :
    W.blockAct8 Q (W.blockAct8 Q (W.col8 1)) i ≤ W.col8 3 i :=
  le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (W.blockStep8 h1 j) (W.ha _ _))
    (W.blockStep8 h2 i)

lemma satGain8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (ht : W.A w w+W.A u u+W.A a a=r+γ)
    (he : r*γ ≤ W.blockE8 w u a) (hf : 0 < W.detOut w u a)
    (f : Fin 6 → ℝ) {s : ℝ} (hs : 0 < s) (hw : f w < 0)
    (hp : ∀ i, 0 ≤ W.blockAct8 {w,u,a} f i+s*f i) :
    let C := W.blockAct8 {w,u,a}
    0 < C (C f) w ∧ (γ ≤ W.A w w → γ*(s*(-f w)) ≤ C (C f) w) := by
  intro C
  let Z := fun i => C f i+s*f i
  have he' := (mul_pos hr hγ).trans_le he
  have hx : s*(-f w) ≤ C f w := by change _ ≤ W.blockAct8 {w,u,a} f w; linarith only [hp w]
  have hx' : 0 < C f w := (mul_pos hs (neg_pos.mpr hw)).trans_le hx
  have hz : C Z w = C (C f) w+s*C f w := W.satLinear8 _ _ _ _ _
  have hy : C (C Z) w = (r+γ+s)*C (C f) w-W.blockE8 w u a*C f w+W.detOut w u a*f w := by
    have e : C Z = fun i => C (C f) i+s*C f i := funext fun i => W.satLinear8 _ _ _ _ _
    rw [e]
    unfold C
    rw [W.satLinear8,W.satCH8 hwu hwa hua,ht]
    ring
  have hh : 0 ≤ C (C Z) w := W.satPositive8 (W.satPositive8 hp) w
  have hpos : 0 < C (C f) w := by
    apply pos_of_mul_pos_right _ (show 0 ≤ r+γ+s by positivity)
    linarith only [hy,hh,mul_pos he' hx',mul_neg_of_pos_of_neg hf hw]
  refine ⟨hpos,fun hb => ?_⟩
  have hm : γ*C Z w ≤ C (C Z) w :=
    (mul_le_mul_of_nonneg_right hb (W.satPositive8 hp w)).trans
      (W.satKeep8 (show w ∈ ({w,u,a} : Finset _) by simp) (W.satPositive8 hp))
  rw [hz,hy] at hm
  apply le_of_mul_le_mul_left _ (add_pos hr hs)
  linarith only [hm,mul_neg_of_pos_of_neg hf hw,mul_le_mul_of_nonneg_right he hx'.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (r+s)*γ by positivity)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma satCubeScalar8 {r γ s b R E F D V U X Z H Y : ℝ}
    (hR : 0 < R) (hr : R ≤ 2*r) (hγ : R ≤ γ) (hs : 0 < s)
    (hb : 0 ≤ b) (hb' : b ≤ s) (hE : 0 ≤ E) (hF : r*R^2/8 ≤ F)
    (hm : r*R^2/4 ≤ γ*E-F)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (h2 : γ*U+b^2*Z ≤ X) (h3 : (F-E*b)*Z ≤ H)
    (hd : D*V = (r+γ+s)*(U+b*Z)-X-(E+s*(r+γ)+s^2)*Z)
    (hy : D*Y = s^2*H+(s*E+F)*X-s*F*(U+b*Z)) (hp : 0 < D) :
    R^3/16*V ≤ Y := by
  have hρ : 0 < r := by linarith only [hr,hR]
  have hg : 0 < γ := hR.trans_le hγ
  have hf : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hv : D*V ≤ (r+s)*U := by
    linarith only [hd,h2,mul_nonneg hE hz,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ r+γ+s by positivity)) hz,
      mul_nonneg (sq_nonneg b) hz]
  have hdiag : 0 ≤ s^2*H+(s*E+F)*b^2*Z-s*F*b*Z := by
    linarith only [mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hb')) hh,
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.le hb),
      mul_nonneg (mul_nonneg hf.le (sq_nonneg b)) hz]
  have hcoef : R^3/16*(r+s) ≤ (s*E+F)*γ-s*F := by
    linarith only [mul_le_mul_of_nonneg_left hm hs.le,
      mul_le_mul hF hγ hR.le hf.le,mul_le_mul_of_nonneg_right hr
        (show 0 ≤ R^2*s by positivity),mul_pos hρ (pow_pos hR 3),mul_pos (mul_pos hρ hs) (pow_pos hR 2)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hy,hdiag,mul_le_mul_of_nonneg_right hcoef hu,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ R^3/16 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ s*E+F by positivity)]

variable (W : Eight)
lemma satOff8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {γ : ℝ} (hu : γ ≤ W.A w w+W.A u u) (ha : γ ≤ W.A w w+W.A a a)
    {Z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ Z i) :
    let C := W.blockAct8 {w,u,a}
    γ*(C Z w-W.A w w*Z w)+W.A w w^2*Z w ≤ C (C Z) w := by
  simp only [blockAct8,sum_insert (show w ∉ ({u,a} : Finset _) by simp [hwu,hwa]),sum_pair hua]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg (W.ha w u) (hz u)),
    mul_le_mul_of_nonneg_right ha (mul_nonneg (W.ha w a) (hz a)),
    mul_nonneg (W.ha w u) (mul_nonneg (W.ha u a) (hz a)),
    mul_nonneg (W.ha w a) (mul_nonneg (W.ha a u) (hz u)),
    mul_nonneg (W.ha w u) (mul_nonneg (W.ha u w) (hz w)),
    mul_nonneg (W.ha w a) (mul_nonneg (W.ha a w) (hz w))]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma satMono8 {Q : Finset (Fin 6)} {f g : Fin 6 → ℝ} (hh : ∀ i, f i ≤ g i) (i) :
    W.blockAct8 Q f i ≤ W.blockAct8 Q g i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (W.ha i j)

lemma satDiagonal8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {Z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ Z i) :
    let C := W.blockAct8 {w,u,a}
    (W.detOut w u a-W.blockE8 w u a*W.A w w)*Z w ≤ C (C (C Z)) w := by
  intro C
  let g := fun i => if i=w then Z w else 0
  have hg (i) : 0 ≤ g i := by unfold g; split <;> [exact hz _;exact le_rfl]
  have hh (i) : g i ≤ Z i := by unfold g; split <;> simp_all only [le_refl]
  refine le_trans ?_ (W.satMono8 (W.satMono8 (W.satMono8 hh)) w)
  rw [W.satCH8 hwu hwa hua]
  have he : W.blockAct8 {w,u,a} g w = W.A w w*Z w := by simp [blockAct8,g]
  rw [he,show g w = Z w by simp [g]]
  have ht := add_nonneg (add_nonneg (W.ha w w) (W.ha u u)) (W.ha a a)
  have hx : 0 ≤ W.blockAct8 {w,u,a} (W.blockAct8 {w,u,a} g) w :=
    W.satPositive8 (W.satPositive8 hg) w
  linarith only [mul_nonneg ht hx]

set_option maxHeartbeats 1200000 in
lemma satFourth8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {r γ R : ℝ} (hR : 0 < R) (hr : R ≤ 2*r) (hγ : R ≤ γ)
    (ht : W.A w w+W.A u u+W.A a a=r+γ) (hu : W.A u u ≤ r) (ha : W.A a a ≤ r)
    (he : 0 < W.blockE8 w u a) (hf : r*R^2/8 ≤ W.detOut w u a)
    (hm : r*R^2/4 ≤ γ*W.blockE8 w u a-W.detOut w u a)
    (f : Fin 6 → ℝ) {s : ℝ} (hs : 0 < s) (hw : W.A w w ≤ s)
    (hp : ∀ i, 0 ≤ W.blockAct8 {w,u,a} f i+s*f i) :
    let C := W.blockAct8 {w,u,a}
    R^3/16*(-f w) ≤ C (C (C f)) w := by
  intro C
  let Z := fun i => C f i+s*f i
  let E := W.blockE8 w u a
  let F := W.detOut w u a
  let D := s^3+s^2*(r+γ)+s*E+F
  let b := W.A w w
  let U := C Z w-b*Z w
  have hρ : 0 < r := by linarith only [hr,hR]
  have hg : 0 < γ := hR.trans_le hγ
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hf
  change 0 < E at he
  have hz : C Z w = C (C f) w+s*C f w := W.satLinear8 _ _ _ _ _
  have hx : C (C Z) w = C (C (C f)) w+s*C (C f) w := by
    have e : C Z = fun i => C (C f) i+s*C f i := funext fun i => W.satLinear8 _ _ _ _ _
    rw [e]
    exact W.satLinear8 _ _ _ _ _
  have hch (g : Fin 6 → ℝ) : C (C (C g)) w = (r+γ)*C (C g) w-E*C g w+F*g w := by
    unfold C
    rw [W.satCH8 hwu hwa hua,ht]
  have hoff : γ*U+b^2*Z w ≤ C (C Z) w := W.satOff8 hwu hwa hua
    (by linarith only [ht,ha]) (by linarith only [ht,hu]) hp
  have hU : 0 ≤ U := sub_nonneg.mpr (W.satKeep8 (show w ∈ ({w,u,a} : Finset _) by simp) hp)
  refine satCubeScalar8 (D:=D) hR hr hγ hs (W.ha w w) hw he.le hf hm hU
    (hp w) (W.satPositive8 (W.satPositive8 (W.satPositive8 hp)) w) hoff
    (W.satDiagonal8 hwu hwa hua hp) ?_ ?_ (by unfold D; positivity)
  · change D * _ = _ * (U+b*Z w)-C (C Z) w-(E+s*(r+γ)+s^2)*Z w
    rw [show U+b*Z w=C Z w by unfold U;ring,hx,hz,hch f]
    unfold D Z
    ring
  change D * _ = s^2*C (C (C Z)) w+(s*E+F)*C (C Z) w-s*F*(U+b*Z w)
  rw [show U+b*Z w=C Z w by unfold U;ring,hch Z,hx,hz,hch f]
  unfold D Z
  ring
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma wideCubeScalar8 {r γ s b R E F D V U X Z H Y : ℝ}
    (hR : 0 < R) (hr : 0.94*R ≤ 2*r) (hγ : 0.94*R ≤ γ) (hs : 0 < s)
    (hb : 0 ≤ b) (hb' : b ≤ s) (hE : 0 ≤ E) (hF : r*R^2/15 ≤ F)
    (hm : R^3/16 ≤ γ*E-F)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (h2 : γ*U+b^2*Z ≤ X) (h3 : (F-E*b)*Z ≤ H)
    (hd : D*V = (r+γ+s)*(U+b*Z)-X-(E+s*(r+γ)+s^2)*Z)
    (hy : D*Y = s^2*H+(s*E+F)*X-s*F*(U+b*Z)) (hp : 0 < D) :
    R^3/16*V ≤ Y := by
  have hρ : 0 < r := by linarith only [hr,hR]
  have hg : 0 < γ := by linarith only [hγ,hR]
  have hf : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hv : D*V ≤ (r+s)*U := by
    linarith only [hd,h2,mul_nonneg hE hz,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ r+γ+s by positivity)) hz,
      mul_nonneg (sq_nonneg b) hz]
  have hdiag : 0 ≤ s^2*H+(s*E+F)*b^2*Z-s*F*b*Z := by
    linarith only [mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hb')) hh,
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.le hb),
      mul_nonneg (mul_nonneg hf.le (sq_nonneg b)) hz]
  have hcoef : R^3/16*(r+s) ≤ (s*E+F)*γ-s*F := by
    linarith only [mul_le_mul_of_nonneg_left hm hs.le,
      mul_le_mul hF hγ (by positivity) hf.le,mul_pos hρ (pow_pos hR 3)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hy,hdiag,mul_le_mul_of_nonneg_right hcoef hu,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ R^3/16 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ s*E+F by positivity)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma wideFourth8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {r γ R : ℝ} (hR : 0 < R) (hr : 0.94*R ≤ 2*r) (hγ : 0.94*R ≤ γ)
    (ht : W.A w w+W.A u u+W.A a a=r+γ) (hu : W.A u u ≤ r) (ha : W.A a a ≤ r)
    (he : 0 < W.blockE8 w u a) (hf : r*R^2/15 ≤ W.detOut w u a)
    (hm : R^3/16 ≤ γ*W.blockE8 w u a-W.detOut w u a)
    (f : Fin 6 → ℝ) {s : ℝ} (hs : 0 < s) (hw : W.A w w ≤ s)
    (hp : ∀ i, 0 ≤ W.blockAct8 {w,u,a} f i+s*f i) :
    let C := W.blockAct8 {w,u,a}
    R^3/16*(-f w) ≤ C (C (C f)) w := by
  intro C
  let Z := fun i => C f i+s*f i
  let E := W.blockE8 w u a
  let F := W.detOut w u a
  let D := s^3+s^2*(r+γ)+s*E+F
  let b := W.A w w
  let U := C Z w-b*Z w
  have hρ : 0 < r := by linarith only [hr,hR]
  have hg : 0 < γ := by linarith only [hγ,hR]
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hf
  change 0 < E at he
  have hz : C Z w = C (C f) w+s*C f w := W.satLinear8 _ _ _ _ _
  have hx : C (C Z) w = C (C (C f)) w+s*C (C f) w := by
    have e : C Z = fun i => C (C f) i+s*C f i := funext fun i => W.satLinear8 _ _ _ _ _
    rw [e]
    exact W.satLinear8 _ _ _ _ _
  have hch (g : Fin 6 → ℝ) : C (C (C g)) w = (r+γ)*C (C g) w-E*C g w+F*g w := by
    unfold C
    rw [W.satCH8 hwu hwa hua,ht]
  have hoff : γ*U+b^2*Z w ≤ C (C Z) w := W.satOff8 hwu hwa hua
    (by linarith only [ht,ha]) (by linarith only [ht,hu]) hp
  have hU : 0 ≤ U := sub_nonneg.mpr (W.satKeep8 (show w ∈ ({w,u,a} : Finset _) by simp) hp)
  refine wideCubeScalar8 (D:=D) hR hr hγ hs (W.ha w w) hw he.le hf hm hU
    (hp w) (W.satPositive8 (W.satPositive8 (W.satPositive8 hp)) w) hoff
    (W.satDiagonal8 hwu hwa hua hp) ?_ ?_ (by unfold D; positivity)
  · change D * _ = _ * (U+b*Z w)-C (C Z) w-(E+s*(r+γ)+s^2)*Z w
    rw [show U+b*Z w=C Z w by unfold U;ring,hx,hz,hch f]
    unfold D Z
    ring
  change D * _ = s^2*C (C (C Z)) w+(s*E+F)*C (C Z) w-s*F*(U+b*Z w)
  rw [show U+b*Z w=C Z w by unfold U;ring,hch Z,hx,hz,hch f]
  unfold D Z
  ring
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma satLoss8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {c : ℝ} (hc : 0 < c)
    (he : 0 < W.blockE8 w u a) (hf : 0 < W.detOut w u a)
    (hb : W.detOut w u a < c*W.blockE8 w u a)
    (f : Fin 6 → ℝ) {s : ℝ} (hs : 0 < s)
    (hp : ∀ i, 0 ≤ W.blockAct8 {w,u,a} f i+s*f i)
    (hn : W.blockAct8 {w,u,a} (W.blockAct8 {w,u,a} f) w < 0) :
    let C := W.blockAct8 {w,u,a}
    let d := s*W.detOut w u a/(s*W.blockE8 w u a+W.detOut w u a)
    W.A w w < d ∧ d < s*c/(s+c) ∧
      -C (C f) w ≤ (d-W.A w w)*(C f w+s*f w) := by
  intro C d
  let Z := fun i => C f i+s*f i
  let T := W.A w w+W.A u u+W.A a a
  let E := W.blockE8 w u a
  let F := W.detOut w u a
  have ht : 0 ≤ T := add_nonneg (add_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  change 0 < E at he
  change 0 < F at hf
  change F < c*E at hb
  change C (C f) w < 0 at hn
  have h0 : 0 < s*E+F := by positivity
  have hi : (s^3+s^2*T+s*E+F)*C (C f) w =
     s^2*C (C Z) w+(s*E+F)*C Z w-s*F*Z w := W.blockIdentity8 hwu hwa hua f s
  have hz : W.A w w*Z w ≤ C Z w :=
    W.satKeep8 (show w ∈ ({w,u,a} : Finset _) by simp) hp
  have hc2 : 0 ≤ C (C Z) w := W.satPositive8 (W.satPositive8 hp) w
  have hd : (s*E+F)*d=s*F := mul_div_cancel₀ _ h0.ne'
  have hL : -C (C f) w ≤ (d-W.A w w)*Z w := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hi,mul_le_mul_of_nonneg_left hz h0.le,mul_nonneg (sq_nonneg s) hc2,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s^3+s^2*T by positivity) hn.le,
      congrArg (fun x => x*Z w) hd]
  refine ⟨sub_pos.mp (pos_of_mul_pos_left ((neg_pos.mpr hn).trans_le hL) (hp w)),?_,hL⟩
  change s*F/(s*E+F) < _
  rw [div_lt_div_iff₀ h0 (add_pos hs hc)]
  linarith only [mul_lt_mul_of_pos_left hb (pow_pos hs 2)]

lemma satOutside8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    {c : ℝ} (hc : 0 < c)
    (he : 0 < W.blockE8 w u a) (hf : 0 < W.detOut w u a)
    (hb : W.detOut w u a < c*W.blockE8 w u a)
    (hn : ∀ m ≤ 2, W.N m ⊆ {w,u,a}) (hw : w ∈ W.N 3) :
    W.A w w < W.s*c/(W.s+c) ∧
    -W.col8 3 w ≤ (W.s*c/(W.s+c)-W.A w w)*((W.A^2) w W.j) := by
  have hh := W.satThird8 (hn 1 (by decide)) (hn 2 le_rfl) w
  obtain ⟨hd,hd',hg⟩ := W.satLoss8 hwu hwa hua hc he hf hb (W.col8 1) W.hs
    (W.blockPos8 (hn 0 (by decide))) (hh.trans_lt (W.inN.mp hw))
  refine ⟨hd.trans hd',(neg_le_neg hh).trans (hg.trans ?_)⟩
  refine mul_le_mul (sub_le_sub hd'.le le_rfl) ?_
    (W.blockPos8 (hn 0 (by decide)) w) (sub_nonneg.mpr (hd.trans hd').le)
  have h2 := W.blockStep8 (hn 1 (by decide)) w
  unfold col8 at h2 ⊢
  linarith only [h2,lev_pair W.hd W.hs 2 w W.j]
end NLA.Statements.MF15.Eight
