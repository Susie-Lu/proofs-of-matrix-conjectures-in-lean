import MF15Proof.Reduction

/-! Use the complementary determinant when three rows each occur twice.
Obtain recovery estimates on a saturated triple. -/

namespace NLA.Statements.MF15.Eight.SatPlace8
open Finset Matrix
variable {W : Eight} (P : W.SatPlace8 3)
include P
lemma card : (W.suffix 3).card=3 := by unfold SatPlace8 at P; omega
lemma twice {i : Fin 6} (hi : i ∈ W.suffix 3) : W.TwiceFrom8 i := by
  obtain ⟨k,l,hk,hkl,hl,he,hf⟩ := P.pair hi
  exact ⟨k,l,hk,hkl,hl,he ▸ W.v_in k (by omega),hf ▸ W.v_in l hl⟩

lemma mass {R ρ : ℝ} (h : W.Spectral R ρ) :
    (∑ i ∈ W.suffix 3,W.A i i) ≤ 0.18*R ∧ (∑ i ∈ W.suffix 3,W.A i i) ≤ 0.75*W.s := by
  obtain ⟨j,hj,hm,he⟩ := P.later (m:=3) le_rfl (by decide) (by decide)
  constructor
  · have hr := h.pos
    by_contra! hn
    have ht : 0.36*R ≤ ∑ k ∈ Icc 3 8,W.D k := by linarith only [P.cost,hn]
    linarith only [h.thin 3 j (by decide) hj hm he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : 0 ≤ 0.36*R) ht 2]
  have hf : W.v 3 ∉ W.N 1 := fun hn => (mem_compl.mp (P.early (by decide : 1 < 3) hn))
    (mem_image_of_mem _ (by decide : 3 ∈ Icc 3 8))
  have hbase : 0 ≤ lev W.S W.l W.s (1+1) (W.v 3) W.j :=
    le_of_not_gt fun hlt => hf (W.inN.mpr hlt)
  have hH : (W.A (W.v 3) (W.v 3))^2 ≤ futureH W.A W.v 3 8 := by
    rw [← he]
    exact single_le_sum (f:=fun k => W.A (W.v k) (W.v k)^2) (fun i _ => sq_nonneg _)
      (mem_Ioc.mpr ⟨hj,hm⟩)
  have hh := heavy_fresh_return W.ha W.hd W.hs (future_nn W.ha W.v 3 8) hH
    (W.heavy 3 (by decide) (by decide)) hbase
  have ht := P.cost
  rw [← Ioc_insert_left (by decide : 3 ≤ 8),sum_insert (by simp)] at ht
  change _ ≤ W.A (W.v 3) (W.v 3)+futureD W.A W.v 3 8 at ht
  by_contra! hn
  have hh' : 1.5*W.s ≤ futureD W.A W.v 3 8 + W.A (W.v 3) (W.v 3) := by linarith only [ht,hn]
  linarith only [hh,pow_le_pow_left₀ (mul_nonneg (by norm_num) W.hs.le) hh' 2,sq_nonneg W.s]

lemma triple {u v w : Fin 6} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u ∉ W.suffix 3) (hv : v ∉ W.suffix 3) (hw : w ∉ W.suffix 3) :
    (W.suffix 3)ᶜ = {u,v,w} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
    (insert_subset (mem_compl.mpr hv) (singleton_subset_iff.mpr (mem_compl.mpr hw)))) ?_
  rw [card_compl,P.card]
  simp [huv,huw,hvw]
end NLA.Statements.MF15.Eight.SatPlace8

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1700000 in
lemma satLower8 {R r x T : ℝ} (hr : x+0.82*R ≤ 2*r) (hR : 0 < R) (hx : R/4 ≤ x)
    (ht : r+x+0.82*R ≤ T) :
    let m := min x R
    9/8*R^3+3/4*r*R^2 < T^3-3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  dsimp only
  let g := T-(r+x+0.82*R)
  let q := 2*r-(x+0.82*R)
  have hg : 0 ≤ g := sub_nonneg.mpr ht
  have hq : 0 ≤ q := sub_nonneg.mpr hr
  have hT : T = r+x+0.82*R+g := by unfold g; ring
  have hr' : r = (x+0.82*R+q)/2 := by unfold q; ring
  rcases le_total x R with h|h
  · let p := x-R/4
    have hp : 0 ≤ p := sub_nonneg.mpr hx
    have hb : 0 ≤ 0.75*R-p := by unfold p; linarith only [h]
    rw [min_eq_left h,← sub_pos,hT,hr',show x=p+R/4 by unfold p; ring]
    apply lt_of_lt_of_le _ (sub_le_self _ (show 0 ≤ 0.04*p*R*(0.75*R-p) by positivity))
    ring_nf
    positivity
  let p := x-R
  have hp : 0 ≤ p := sub_nonneg.mpr h
  rw [min_eq_right h,← sub_pos,hT,hr',show x=p+R by unfold p; ring]
  ring_nf
  positivity

variable (W : Eight)
lemma satSpectralDet8 {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : W.l u+0.82*R ≤ 2*W.l z) (hu4 : R/4 ≤ W.l u) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    9/8*R^3+3/4*W.l z*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+0.82*R ≤ T := by linarith only [ht,hn]
  have hm : m ≤ W.l u := min_le_left _ _
  have hs : ∑ i ∈ B, (3*T*W.l i^2-2*W.l i^3) ≤ (3*T*m-2*m^2)*R := by
    rw [← he,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl : W.l i ≤ m := by
      refine le_min (hx i (mem_erase.mp hi).2) ?_
      rw [← he]
      exact single_le_sum (f:=W.l) (fun j _ => (W.hl j).le) hi
    have hd : 0 ≤ 3*T-2*(m+W.l i) := by
      linarith only [ht',hz,hm,hl,hR,W.hl u]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) (W.hl i).le]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  linarith only [hs,show 9/8*R^3+3/4*W.l z*R^2 < T^3-3*T*(W.l z^2+W.l u^2+m*R)+2*(W.l z^3+W.l u^3+m^2*R) from satLower8 hr hR hu4 ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
set_option maxHeartbeats 1300000 in
lemma satUpperPoly8 {R r x c : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R)
    (hc : 0.82*R ≤ c) :
    let T := r+x+c
    let S := r^2+x^2+R^2/4-2*R^2/3
    T^3-3*T*S+2*(r^3+x^3+r*(R^2/4)) < 3*c*(T^2-S) := by
  dsimp only
  let g := c-0.82*R
  have hg : 0 ≤ g := sub_nonneg.mpr hc
  rw [← sub_pos,show c=0.82*R+g by unfold g; ring]
  ring_nf
  positivity

variable (W : Eight)
lemma satSpectralUpper8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i, W.l i ≤ W.l z)
    {R T S J c : ℝ} (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R)
    (hR : 0 < R) (hc : 0.82*R ≤ c) (ht : T = W.l z+W.l y+c)
    (hp : (W.A^2).trace ≤ S+2*R^2/3) (hj : J ≤ (W.A^3).trace) :
    T^3-3*T*S+2*J < 3*c*(T^2-S) := by
  subst T
  obtain ⟨h2,h3⟩ := W.blockMoment8 hy hz he
  have hr := W.hl z
  have hx := W.hl y
  have hs := satUpperPoly8 hr hx hR hc
  dsimp only at hs
  linarith only [hs,hj,h3,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*(W.l z+W.l y) by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ W.l z+3*W.l y by positivity)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma satMargin8 {r x c E F R : ℝ} (hr : 0 < r) (hR : 0 < R) (hx : R/4 ≤ x)
    (hc : 0.82*R ≤ c) (he : r*(x+c) ≤ E) (hf : F < c*E) :
    r*R^2/4 < (x+c)*E-F := by
  have hg : R ≤ x+c := by linarith only [hx,hc,hR]
  have he' := (mul_le_mul_of_nonneg_left hg hr.le).trans he
  linarith only [hf,mul_le_mul hx he' (mul_nonneg hr.le hR.le) (by linarith only [hR,hx])]

set_option maxHeartbeats 1000000 in
lemma satDet8 {w u a z y : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R c : ℝ} (he : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hm : 0.82*R ≤ c) (ht : W.A w w+W.A u u+W.A a a = W.l z+W.l y+c)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.TwiceFrom8 i) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*(W.l y+c) ≤ E ∧ W.l z*R^2/8 < F ∧ F < c*E ∧
      W.l z*R^2/4 < (W.l y+c)*E-F := by
  intro E F
  let Q : Finset _ := {w,u,a}
  let T := W.A w w+W.A u u+W.A a a
  have h : W.Spectral R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').1
  have hl : W.SquareLow R := he.symm ▸ (W.duoAt hz hy hy').2.2.2.1
  have hs : W.SquareBound R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').2.2.1
  have hb : Qᶜ.card = 3 := by rw [card_compl,Fintype.card_fin]; simp [Q,hwu,hwa,hua]
  obtain ⟨h2,h3⟩ := W.blockCharges8 hb h hl hc
  rw [compl_compl] at h2 h3
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm,add_sum_erase _ W.l hy]
  have hr : W.l y+0.82*R ≤ 2*W.l z := by linarith only [ht,hm,h.diag u,h.diag w,h.diag a]
  have hx : R/4 ≤ W.l y := by linarith only [hn,h.small]
  have ht' : 0 ≤ T := add_nonneg (add_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  obtain ⟨_,hS,hE,hF⟩ := W.blockData8 hwu hwa hua
  change 6*F = T^3-3*T*inside9 W.A Q+2*W.triSum Q Q Q at hF
  change 2*E = T^2-inside9 W.A Q at hE
  change T = _ at ht
  have hE' : W.l z*(W.l y+c) ≤ E := by
    unfold SquareBound at hs
    rw [show 1-W.l z-R=W.l y by linarith only [hn],show 1-W.l z=W.l y+R by linarith only [hn]] at hs
    rw [ht] at hE
    change inside9 W.A Q ≤ _ at hS
    linarith only [hs,hE,hS,mul_le_mul_of_nonneg_left hm (W.hl y).le,
      mul_pos (W.hl y) h.pos,sq_nonneg c]
  have hp := W.satSpectralDet8 hy (hz y) hy' he.symm hr hx h.pos
    (show 1-18/100*R ≤ T by linarith only [ht,hn,hm])
  have hlower : W.l z*R^2/8 < F := by
    change inside9 W.A Q ≤ _ at hS
    linarith only [hp,h3,hF,mul_le_mul_of_nonneg_left hS ht']
  have hupp := W.satSpectralUpper8 hy hz he.symm h.pos hm ht h2 (W.cutCube Q)
  have hm' : F < c*E := by
    linarith only [hupp,hF,congrArg (fun r : ℝ => c*r) hE]
  exact ⟨hE',hlower,hm',satMargin8 (W.hl z) h.pos hx hm hE' hm'⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure TrioFrame8 (W : Eight) (z y : Fin 6) (R : ℝ) : Prop where
  P : W.SatPlace8 3
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s

namespace TrioFrame8
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
noncomputable def c (_ : W.TrioFrame8 z y R) := R-∑ i ∈ W.suffix 3,W.A i i
noncomputable def γ (D : W.TrioFrame8 z y R) := W.l y+D.c
include D

lemma spec : W.Spectral R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').1

lemma norm : W.l z+W.l y+R=1 := by
  linarith only [D.hR,add_sum_erase univ W.l (mem_univ z), W.norm,add_sum_erase _ W.l D.hy]
lemma secondRoot : R/4 ≤ W.l y := by linarith only [D.spec.small,D.norm]
lemma light : 0.82*R ≤ D.c ∧ R-0.75*W.s ≤ D.c := by
  unfold c
  constructor <;> linarith only [(D.P.mass D.spec).1,(D.P.mass D.spec).2]
lemma large : 1.07*R ≤ D.γ ∧ 1.25*R-0.75*W.s ≤ D.γ := by
  unfold γ
  constructor <;> linarith only [D.light.1,D.light.2,D.secondRoot]
lemma pos : 0 < D.γ := by linarith only [D.large.1,D.spec.pos]

lemma complete {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ W.suffix 3) (hu : u ∉ W.suffix 3) :
    ∃ a, w ≠ a ∧ u ≠ a ∧ (W.suffix 3)ᶜ = {w,u,a} := by
  have hc : (W.suffix 3)ᶜ.card=3 := by rw [card_compl,D.P.card];decide
  have h : ¬ (W.suffix 3)ᶜ ⊆ {w,u} := by
    intro h
    have h' := card_le_card h
    rw [hc,card_pair hwu] at h'
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h
  simp only [mem_insert,mem_singleton,not_or] at ha'
  change a ≠ w ∧ a ≠ u at ha'
  exact ⟨a,ha'.1.symm,ha'.2.symm,D.P.triple hwu ha'.1.symm ha'.2.symm hw hu (mem_compl.mp ha)⟩

lemma trace {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (W.suffix 3)ᶜ = {w,u,a}) :
    W.A w w+W.A u u+W.A a a = W.l z+D.γ := by
  have h := sum_add_sum_compl (W.suffix 3) (fun i => W.A i i)
  rw [hq,W.tr,sum_insert (show w ∉ ({u,a} : Finset _) by simp [hwu,hwa]),sum_pair hua] at h
  unfold γ c
  linarith only [h,D.norm]

lemma pair {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ W.suffix 3) (hu : u ∉ W.suffix 3) :
    D.γ ≤ W.A w w+W.A u u := by
  obtain ⟨a,hwa,hua,hq⟩ := D.complete hwu hw hu
  linarith only [D.trace hwu hwa hua hq,D.spec.diag a]

lemma coeff {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (W.suffix 3)ᶜ = {w,u,a}) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*D.γ ≤ E ∧ W.l z*R^2/8 < F ∧ F < D.c*E ∧
      W.l z*R^2/4 < D.γ*E-F := by
  refine W.satDet8 hwu hwa hua D.hz D.hy D.hy' D.hR D.light.1 ?_ ?_
  · rw [D.trace hwu hwa hua hq,γ,add_assoc]
  intro i hi
  exact D.P.twice (by rwa [← hq,compl_compl] at hi)

lemma support {w u a : Fin 6} (hq : (W.suffix 3)ᶜ = {w,u,a}) (m : ℕ) (hm : m ≤ 2) :
    W.N m ⊆ {w,u,a} := hq ▸ D.P.early (by omega : m < 3)
end TrioFrame8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.TrioFrame8
open Finset Matrix
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D
lemma gain {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (W.suffix 3)ᶜ = {w,u,a}) (hw : w ∈ W.N 1) :
    0 < W.col8 3 w ∧ (D.γ ≤ W.A w w → D.γ*(W.s*(-W.col8 1 w)) ≤ W.col8 3 w) := by
  obtain ⟨he,hf,_,_⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  obtain ⟨h1,h2⟩ := W.satGain8 hwu hwa hua hr D.pos (D.trace hwu hwa hua hq) he
    (lt_trans (by positivity) hf) (W.col8 1) W.hs (W.inN.mp hw)
    (W.blockPos8 (D.support hq 0 (by decide)))
  have h3 := W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl) w
  exact ⟨h1.trans_le h3,fun hh => (h2 hh).trans h3⟩

lemma noOne {w : Fin 6} (hw : w ∈ W.N 1) : w ∉ W.N 3 := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hw (e.symm ▸ hu)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he (mem_compl.mp (D.P.early (by decide : 1 < 3) hw))
    (mem_compl.mp (D.P.early (by decide : 2 < 3) hu))
  exact fun hn => (W.inN.mp hn).not_ge (D.gain he hwa hua hq hw).1.le

lemma outside {w : Fin 6} (hw : w ∈ W.N 3) (hb : w ∉ W.suffix 3) :
    W.A w w < W.s*D.c/(W.s+D.c) ∧
      -W.col8 3 w ≤ (W.s*D.c/(W.s+D.c)-W.A w w)*((W.A^2) w W.j) := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hu (e ▸ hw)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he hb (mem_compl.mp (D.P.early (by decide : 2 < 3) hu))
  obtain ⟨hE,hF,hh,_⟩ := D.coeff he hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  exact W.satOutside8 he hwa hua (by linarith only [D.light.1,hR])
    ((mul_pos hr D.pos).trans_le hE) (lt_trans (by positivity) hF) hh (D.support hq) hw
end NLA.Statements.MF15.Eight.TrioFrame8

namespace NLA.Statements.MF15.Eight
open Finset Matrix
set_option maxHeartbeats 900000 in
lemma trioDouble8 {a c b p q f k g l s U H V : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hs : 0 < s) (hv : 0 < V) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (ht : 0 < b*(a*c-p*q)-g*(f*c-p*k)+l*(f*q-a*k))
    (h0 : 0 ≤ f*(-V)+(a*U+p*H)+s*U) (h1 : f*(-V)+(a*U+p*H) < 0)
    (h2 : 0 ≤ k*(-V)+(q*U+c*H)+s*H) (h3 : k*(-V)+(q*U+c*H) < 0)
    (h4 : 0 ≤ b*(-V)+(g*U+l*H)+s*(-V)) :
    a*c-p*q-g*f-l*k < 0 := by
  by_contra! hd
  have hd' : 0 ≤ a*c-p*q := by linarith only [hd,mul_nonneg hg hf,mul_nonneg hl hk]
  linarith only [mul_pos ht hv,mul_nonneg hd' h4,
    mul_nonneg (mul_nonneg hl hq) h0,mul_nonneg (mul_nonneg hg hp) h2,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg (add_nonneg hc hs.le)) h1.le,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl (add_nonneg ha hs.le)) h3.le,
    mul_nonneg (mul_nonneg hs.le hd) hv.le,
    mul_nonneg hs.le (add_nonneg (mul_nonneg (mul_nonneg hg ha) hU)
      (mul_nonneg (mul_nonneg hl hc) hH))]

namespace TrioFrame8
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D
lemma doubleHigh {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (W.suffix 3)ᶜ = {w,u,a}) (hw : w ∈ W.N 1) (hu : u ∈ W.N 2) (ha : a ∈ W.N 2) :
    D.γ ≤ W.A w w := by
  obtain ⟨he,hf,_,_⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  have ht : 0 < W.detOut w u a := lt_trans (by positivity) hf
  have h0 := W.blockPos8 (D.support hq 0 (by decide))
  have h1 := W.blockStep8 (D.support hq 1 (by decide))
  have hx := (h1 u).trans_lt (W.inN.mp hu)
  have hy := (h1 a).trans_lt (W.inN.mp ha)
  simp only [blockAct8,sum_insert (show w ∉ ({u,a} : Finset _) by simp [hwu,hwa]),
    sum_pair hua] at h0 hx hy
  have hV := neg_pos.mpr (W.inN.mp hw)
  have hU : 0 ≤ W.col8 1 u := le_of_not_gt fun h => W.near (W.inN.mpr h) hu
  have hH : 0 ≤ W.col8 1 a := le_of_not_gt fun h => W.near (W.inN.mpr h) ha
  have h := trioDouble8 (W.ha u u) (W.ha a a) (W.ha u a) (W.ha a u)
    (W.ha u w) (W.ha a w) (W.ha w u) (W.ha w a) W.hs hV hU hH ht
    (by rw [neg_neg]; exact h0 u) (by rw [neg_neg]; exact hx)
    (by rw [neg_neg]; exact h0 a) (by rw [neg_neg]; exact hy) (by rw [neg_neg]; exact h0 w)
  by_contra! hh
  unfold blockE8 at he
  linarith only [h,he,mul_nonneg (sub_nonneg.mpr (D.spec.diag w)) (sub_nonneg.mpr hh.le),
    congrArg (fun x => W.A w w*x) (D.trace hwu hwa hua hq)]
end TrioFrame8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.TrioFrame8
open Finset Matrix
variable {W : Eight} {z y : Fin 6} {R : ℝ} (D : W.TrioFrame8 z y R)
include D

lemma later {i : Fin 6} (h : i ∈ W.N 3) (hb : i ∈ W.suffix 3) :
    ∃ q, 3 < q ∧ q ≤ 8 ∧ i ∈ W.N q := by
  obtain ⟨q,hq,hm,he⟩ := D.P.later (m:=3) le_rfl (by decide) (by decide)
  exact ⟨q,hq,hm,(he.trans (D.P.marked hb h).2.2) ▸ W.v_in q hm⟩

lemma second : W.N 2 = {W.v 2} := by
  let w := W.v 1
  let u := W.v 2
  have hw : w ∈ W.N 1 := W.v_in 1 (by decide)
  have hu : u ∈ W.N 2 := W.v_in 2 (by decide)
  have hwu : w ≠ u := fun e => W.near hw (e.symm ▸ hu)
  ext a
  rw [mem_singleton]
  refine ⟨fun ha => ?_,fun e => e.symm ▸ hu⟩
  by_contra hn
  have hua : u ≠ a := Ne.symm hn
  have hwa : w ≠ a := fun e => W.near hw (e.symm ▸ ha)
  have hq := D.P.triple hwu hwa hua (mem_compl.mp (D.P.early (by decide : 1 < 3) hw))
    (mem_compl.mp (D.P.early (by decide : 2 < 3) hu))
    (mem_compl.mp (D.P.early (by decide : 2 < 3) ha))
  have hd := D.doubleHigh hwu hwa hua hq hw hu ha
  have h1 : W.N 1 = {w} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => e.symm ▸ hw⟩
    have hr := D.support hq 1 (by decide) h
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with e|e|e
    · exact e
    · exact (W.near h (e.symm ▸ hu)).elim
    exact (W.near h (e.symm ▸ ha)).elim
  refine W.returnMaximum8 D.hz D.hy D.hy' D.hR D.hs
    (show 0.89*R ≤ D.γ by linarith only [D.large.1,D.spec.pos])
    (by linarith only [D.large.2,W.hs]) (m:=0) (by decide) h1 hd
    ((D.gain hwu hwa hua hq hw).2 hd) ?_
  intro r hr
  apply D.later hr
  by_contra hb
  have ht := mem_compl.mpr hb
  rw [hq,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with e|e|e
  · exact D.noOne hw (e ▸ hr)
  · exact W.near hu (e ▸ hr)
  exact W.near ha (e ▸ hr)

lemma cube : (W.A^3) (W.v 3) (W.v 3) ≤ R^3/16 := by
  obtain ⟨j,hj,hm,he⟩ := D.P.later (m:=3) le_rfl (by decide) (by decide)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hh⟩ := D.spec.quart
  have hn : W.v 3 ∈ W.N j := he ▸ W.v_in j hm
  have hs := (chargedCube W.ha W.hd W.hl W.hs (W.v 3) W.j le_rfl hj (W.neg 3 (by decide))
    (W.inN.mp hn) a b c d hab hac had hbc hbd hcd).1
  rw [← hh] at hs
  linarith only [hs,mul_nonneg (sq_nonneg R) (W.ha (W.v 3) (W.v 3))]

lemma keep {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (W.suffix 3)ᶜ = {w,u,a}) (h1 : W.N 1 = {w}) (hb : W.A w w ≤ W.s) :
    0 ≤ W.col8 4 w := by
  let Q : Finset _ := {w,u,a}
  let C := W.blockAct8 Q
  let V := -W.col8 1 w
  let i := W.v 3
  have hx : 0 < V := neg_pos.mpr (W.inN.mp (by simp [h1]))
  obtain ⟨he,hf,_,hm⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hr' := D.spec.pos
  have hρ : R ≤ 2*W.l z := by
    linarith only [D.trace hwu hwa hua hq,D.spec.diag w,D.spec.diag u,D.spec.diag a,D.large.1,hr']
  have hg : R^3/16*V ≤ C (C (C (W.col8 1))) w :=
    W.satFourth8 hwu hwa hua hr' hρ (by linarith only [D.large.1,hr']) (D.trace hwu hwa hua hq)
      (D.spec.diag u) (D.spec.diag a) ((mul_pos hr D.pos).trans_le he) hf.le hm.le
      (W.col8 1) W.hs hb (W.blockPos8 (D.support hq 0 (by decide)))
  have hl : R^3/16*V ≤ C (W.col8 3) w :=
    hg.trans (W.satMono8 (W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl)) w)
  have hcost : W.A w i*(-W.col8 3 i) ≤ R^3/16*V := by
    have hp : (W.A^2) i w*W.A w i ≤ (W.A^3) i i := by
      rw [pow_succ,Matrix.mul_apply]
      exact single_le_sum (f:=fun j => (W.A^2) i j*W.A j i)
        (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ _)
    have hu : -W.col8 3 i ≤ (W.A^2) i w*V := W.freshOne (k:=2) h1 i
    have hh : (W.A^2) i w*W.A w i ≤ R^3/16 := hp.trans D.cube
    linarith only [mul_le_mul_of_nonneg_left hu (W.ha w i),mul_le_mul_of_nonneg_right hh hx.le]
  have h3 : W.N 3 ⊆ insert i Q := by
    intro x hx
    by_cases h : x ∈ W.suffix 3
    · exact mem_insert.mpr (.inl (D.P.marked h hx).2.2.symm)
    exact mem_insert.mpr (.inr (by unfold Q; rw [← hq]; exact mem_compl.mpr h))
  have hi : i ∉ Q := by
    unfold Q
    rw [← hq,notMem_compl]
    exact mem_image_of_mem _ (by decide : 3 ∈ Icc 3 8)
  have hh := W.blockStep8 h3 w
  unfold blockAct8 at hh
  rw [sum_insert hi] at hh
  change W.A w i*W.col8 3 i+C (W.col8 3) w ≤ W.col8 4 w at hh
  linarith only [hh,hl,hcost]
end NLA.Statements.MF15.Eight.TrioFrame8
