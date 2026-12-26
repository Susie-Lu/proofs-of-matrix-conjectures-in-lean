import MF15Proof.ExtraRows

/-! Estimate a three-by-three principal block by charging excursions through its complement.
Compare moments and the determinant of the complementary triple. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

variable (W : Eight)
lemma blockCharges8 {B : Finset (Fin 6)} (hb : B.card = 3)
    {R ρ : ℝ} (h : W.Spectral R ρ) (hl : W.SquareLow R)
    (ht : ∀ i ∈ B, W.TwiceFrom8 i) :
    (W.A^2).trace ≤ inside9 W.A Bᶜ+2*R^2/3 ∧
    (W.A^3).trace ≤ W.triSum Bᶜ Bᶜ Bᶜ+9*R^3/16 := by
  have h2 : ∑ i ∈ B, (W.A^2) i i ≤ ∑ _ ∈ B, R^2/9 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨k,l,hk,hkl,_,hn,hm⟩ := ht i hi
    linarith only [hl i k l hk hkl hn hm]
  have h3 : ∑ i ∈ B, (W.A^3) i i ≤ ∑ _ ∈ B, R^3/16 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨k,l,hk,hkl,_,hn,hm⟩ := ht i hi
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have hc := (chargedCube W.ha W.hd W.hl W.hs i W.j hk hkl (W.inN.mp hn)
      (W.inN.mp hm) a b c d hab hac had hbc hbd hcd).1
    rw [← he] at hc
    linarith only [hc,mul_nonneg (sq_nonneg R) (W.ha i i)]
  rw [sum_const,hb,nsmul_eq_mul] at h2 h3
  norm_num at h2 h3
  exact ⟨by linarith only [W.cutSquare B,h2],by linarith only [W.triCut B,h3]⟩

noncomputable def blockE8 (w u a : Fin 6) :=
  W.A w w*W.A u u+(W.A w w+W.A u u)*W.A a a-
    W.A w u*W.A u w-W.A u a*W.A a u-W.A w a*W.A a w

lemma blockData8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a) :
    let T := W.A w w+W.A u u+W.A a a
    let Q : Finset _ := {w,u,a}
    let S := inside9 W.A Q
    T ≤ 1 ∧ S ≤ (W.A^2).trace ∧ 2*W.blockE8 w u a = T^2-S ∧
      6*W.detOut w u a = T^3-3*T*S+2*W.triSum Q Q Q := by
  intro T Q S
  have he : S = W.A w w^2+W.A u u^2+W.A a a^2+
      2*(W.A w u*W.A u w+W.A u a*W.A a u+W.A w a*W.A a w) := by
    simp [S,Q,inside9,side9,hwu,hwa,hua]
    ring
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun i => W.A i i)
    (subset_univ Q) (fun i _ _ => W.ha i i)
  rw [W.tr] at ht
  rw [he]
  refine ⟨?_,W.triSquare w u a hwu hwa hua,?_,W.triFormula w u a hwu hwa hua⟩
  · simpa [T,Q,hwu,hwa,hua,add_assoc] using ht
  unfold T blockE8
  ring
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma wideCharge8 {B : Finset (Fin 6)} (hb : B.card = 3)
    {R ρ : ℝ} (h : W.Spectral R ρ)
    (ht : ∀ i ∈ B, W.TwiceFrom8 i) :
    2*(W.A^3).trace ≤ 2*W.triSum Bᶜ Bᶜ Bᶜ+9*R^3/8-
      9/4*R^2*(∑ i ∈ B, W.A i i) := by
  have h3 : ∑ i ∈ B, (16*(W.A^3) i i+6*R^2*W.A i i) ≤ ∑ _ ∈ B, R^3 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨k,l,hk,hkl,_,hn,hm⟩ := ht i hi
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have hc := (chargedCube W.ha W.hd W.hl W.hs i W.j hk hkl (W.inN.mp hn)
      (W.inN.mp hm) a b c d hab hac had hbc hbd hcd).1
    rw [← he] at hc
    linarith only [hc]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,hb,nsmul_eq_mul] at h3
  norm_num at h3
  linarith only [h3,W.triCut B]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma wideMargin8 {r x c E F R : ℝ} (hr : x+0.69*R ≤ 2*r) (hR : 0 < R) (hx : R/4 ≤ x)
    (hc : 0.69*R ≤ c) (he : r*(x+c) ≤ E) (hf : F < (c+0.1*R)*E) :
    R^3/16 < (x+c)*E-F := by
  have hg : 0.94*R ≤ x+c := by linarith only [hx,hc]
  have hb : 0.47*R ≤ r := by linarith only [hr,hx]
  have he' := (mul_le_mul hb hg (by positivity) (by linarith only [hb,hR])).trans he
  linarith only [hf,mul_le_mul (show 0.15*R ≤ x-0.1*R by linarith only [hx]) he'
    (by positivity) (by linarith only [hR,hx]),pow_pos hR 3]

set_option maxHeartbeats 1000000 in
lemma wideDet8 {w u a z y : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R c : ℝ} (he : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hm : 0.69*R ≤ c) (ht : W.A w w+W.A u u+W.A a a = W.l z+W.l y+c)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.TwiceFrom8 i) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*(W.l y+c) ≤ E ∧ W.l z*R^2/15 < F ∧ F < (c+0.1*R)*E ∧
      R^3/16 < (W.l y+c)*E-F := by
  intro E F
  let Q : Finset _ := {w,u,a}
  let T := W.A w w+W.A u u+W.A a a
  have h : W.Spectral R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').1
  have hl : W.SquareLow R := he.symm ▸ (W.duoAt hz hy hy').2.2.2.1
  have hs : W.SquareBound R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').2.2.1
  have hb : Qᶜ.card = 3 := by rw [card_compl,Fintype.card_fin]; simp [Q,hwu,hwa,hua]
  obtain ⟨h2,_⟩ := W.blockCharges8 hb h hl hc
  have h3 := W.wideCharge8 hb h hc
  rw [compl_compl] at h2 h3
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm,add_sum_erase _ W.l hy]
  have hr : W.l y+0.69*R ≤ 2*W.l z := by linarith only [ht,hm,h.diag u,h.diag w,h.diag a]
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
  have hM : ∑ i ∈ Qᶜ, W.A i i = R-c := by
    have hu := sum_add_sum_compl Q (fun i => W.A i i)
    rw [W.tr] at hu
    unfold Q at hu
    rw [sum_insert (by simp [hwu,hwa]),sum_pair hua] at hu
    unfold T at ht
    linarith only [hu,ht,hn]
  rw [hM] at h3
  have hp := W.wideSpectralDet8 hy (hz y) hy' he.symm hx h.pos hm
  have hlower : W.l z*R^2/15 < F := by
    change inside9 W.A Q ≤ _ at hS
    dsimp only at hp
    rw [← ht] at hp
    linarith only [hp,h3,hF,mul_le_mul_of_nonneg_left hS ht']
  have hupp := W.wideSpectralUpper8 hy hz hx he.symm h.pos hm ht h2 (W.cutCube Q)
  have hm' : F < (c+0.1*R)*E := by
    linarith only [hupp,hF,congrArg (fun r : ℝ => (c+0.1*R)*r) hE]
  exact ⟨hE',hlower,hm',wideMargin8 hr h.pos hx hm hE' hm'⟩

def Low8 (R : ℝ) (i : Fin 6) : Prop :=
  9*(W.A^2) i i ≤ R^2 ∧ 16*(W.A^3) i i+6*R^2*W.A i i ≤ R^3

lemma twiceLow8 {R ρ : ℝ} (h : W.Spectral R ρ) (hl : W.SquareLow R)
    {i : Fin 6} (ht : W.TwiceFrom8 i) : W.Low8 R i := by
  obtain ⟨k,l,hk,hkl,_,hn,hm⟩ := ht
  refine ⟨hl i k l hk hkl hn hm,?_⟩
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
  have hc := (chargedCube W.ha W.hd W.hl W.hs i W.j hk hkl (W.inN.mp hn)
    (W.inN.mp hm) a b c d hab hac had hbc hbd hcd).1
  rw [← he] at hc
  linarith only [hc]

lemma towerCharge8 {B : Finset (Fin 6)} (hb : B.card = 3)
    {R : ℝ} (ht : ∀ i ∈ B, W.Low8 R i) :
    (W.A^2).trace ≤ inside9 W.A Bᶜ+2*R^2/3 ∧
    2*(W.A^3).trace ≤ 2*W.triSum Bᶜ Bᶜ Bᶜ+9*R^3/8-
      9/4*R^2*(∑ i ∈ B, W.A i i) := by
  have h2 : ∑ i ∈ B, (W.A^2) i i ≤ ∑ _ ∈ B, R^2/9 := by
    refine sum_le_sum fun i hi => ?_
    linarith only [(ht i hi).1]
  have h3 : ∑ i ∈ B, (16*(W.A^3) i i+6*R^2*W.A i i) ≤ ∑ _ ∈ B, R^3 :=
    sum_le_sum fun i hi => (ht i hi).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,hb,nsmul_eq_mul] at h3
  rw [sum_const,hb,nsmul_eq_mul] at h2
  norm_num at h2 h3
  exact ⟨by linarith only [W.cutSquare B,h2],by linarith only [W.triCut B,h3]⟩

lemma towerSquare8 {B : Finset (Fin 6)} (hb : B.card = 3)
    {M : ℝ} (hm : ∑ i ∈ B, W.A i i = M) :
    inside9 W.A Bᶜ ≤ (W.A^2).trace-M^2/3 := by
  have h2 : ∑ i ∈ B, (2*M/3*W.A i i-M^2/9) ≤ ∑ i ∈ B, (W.A^2) i i := by
    refine sum_le_sum fun i _ => ?_
    rw [sq W.A,Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum (f:=fun j => W.A i j*W.A j i)
      (fun j _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ i))
    linarith only [sq_nonneg (W.A i i-M/3)]
  rw [sum_sub_distrib,← mul_sum,hm,sum_const,hb,nsmul_eq_mul] at h2
  norm_num at h2
  have h3 : inside9 W.A Bᶜ ≤ ∑ i ∈ Bᶜ, (W.A^2) i i := by
    refine sum_le_sum fun i _ => ?_
    rw [sq,Matrix.mul_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      mul_nonneg (W.ha _ _) (W.ha _ _))
  change _ ≤ (∑ i, (W.A^2) i i) - _
  rw [← sum_add_sum_compl B]
  linarith only [h2,h3]

set_option maxHeartbeats 1000000 in
lemma dimDet8 {w u a z y : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R c : ℝ} (he : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hm : 0.69*R ≤ c) (ht : W.A w w+W.A u u+W.A a a = W.l z+W.l y+c)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.Low8 R i) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*(W.l y+c) ≤ E ∧ W.l z*R^2/15 < F ∧ F < (c+0.1*R)*E ∧
      R^3/16 < (W.l y+c)*E-F := by
  intro E F
  let Q : Finset _ := {w,u,a}
  let T := W.A w w+W.A u u+W.A a a
  have h : W.Spectral R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').1
  have hl : W.SquareLow R := he.symm ▸ (W.duoAt hz hy hy').2.2.2.1
  have hs : W.SquareBound R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').2.2.1
  have hb : Qᶜ.card = 3 := by rw [card_compl,Fintype.card_fin]; simp [Q,hwu,hwa,hua]
  obtain ⟨h2,h3⟩ := W.towerCharge8 hb hc
  rw [compl_compl] at h2 h3
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm,add_sum_erase _ W.l hy]
  have hr : W.l y+0.69*R ≤ 2*W.l z := by linarith only [ht,hm,h.diag u,h.diag w,h.diag a]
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
  have hM : ∑ i ∈ Qᶜ, W.A i i = R-c := by
    have hu := sum_add_sum_compl Q (fun i => W.A i i)
    rw [W.tr] at hu
    unfold Q at hu
    rw [sum_insert (by simp [hwu,hwa]),sum_pair hua] at hu
    unfold T at ht
    linarith only [hu,ht,hn]
  rw [hM] at h3
  have hp := W.wideSpectralDet8 hy (hz y) hy' he.symm hx h.pos hm
  have hlower : W.l z*R^2/15 < F := by
    change inside9 W.A Q ≤ _ at hS
    dsimp only at hp
    rw [← ht] at hp
    linarith only [hp,h3,hF,mul_le_mul_of_nonneg_left hS ht']
  have hupp := W.wideSpectralUpper8 hy hz hx he.symm h.pos hm ht h2 (W.cutCube Q)
  have hm' : F < (c+0.1*R)*E := by
    linarith only [hupp,hF,congrArg (fun r : ℝ => (c+0.1*R)*r) hE]
  exact ⟨hE',hlower,hm',wideMargin8 hr h.pos hx hm hE' hm'⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1700000 in
lemma towerLower8 {R r x T : ℝ} (hr : x+0.52*R ≤ r) (hR : 0 < R) (hx : R/4 ≤ x)
    (ht : r+x+0.52*R ≤ T) :
    let m := min x R
    9/8*R^3-9/4*R^2*(r+x+R-T) < T^3-3*T*(r^2+x^2+m*R-(r+x+R-T)^2/3)+2*(r^3+x^3+m^2*R) := by
  dsimp only
  let g := T-(r+x+0.52*R)
  let q := r-(x+0.52*R)
  have hg : 0 ≤ g := sub_nonneg.mpr ht
  have hq : 0 ≤ q := sub_nonneg.mpr hr
  have hT : T = r+x+0.52*R+g := by unfold g; ring
  have hr' : r = (x+0.52*R+q) := by unfold q; ring
  rcases le_total x R with h|h
  · let p := x-R/4
    have hp : 0 ≤ p := sub_nonneg.mpr hx
    have hb : 0 ≤ (0.75*R)^2-p^2 := sub_nonneg.mpr (pow_le_pow_left₀ hp (by unfold p; linarith only [h]) 2)
    rw [min_eq_left h,← sub_pos,hT,hr',show x=p+R/4 by unfold p; ring]
    apply lt_of_lt_of_le _ (sub_le_self _ (show 0 ≤ 0.88*R*((0.75*R)^2-p^2) by positivity))
    ring_nf
    positivity
  let p := x-R
  have hp : 0 ≤ p := sub_nonneg.mpr h
  rw [min_eq_right h,← sub_pos,hT,hr',show x=p+R by unfold p; ring]
  ring_nf
  positivity

variable (W : Eight)
lemma towerSpectralDet8 {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : W.l u+0.52*R ≤ W.l z) (hu4 : R/4 ≤ W.l u) (hR : 0 < R)
    (ht : 1-0.48*R ≤ T) :
    9/8*R^3-9/4*R^2*(1-T) < T^3-3*T*((W.A^2).trace-(1-T)^2/3)+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+0.52*R ≤ T := by linarith only [ht,hn]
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
  linarith only [hs,show 9/8*R^3-9/4*R^2*(1-T) < T^3-3*T*(W.l z^2+W.l u^2+m*R-(1-T)^2/3)+2*(W.l z^3+W.l u^3+m^2*R) by
    have ht0 := towerLower8 hr hR hu4 ht'
    dsimp only at ht0
    rw [← hn] at ht0
    exact ht0]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1400000 in
lemma towerUpperPoly8 {R r x T : ℝ} (hr : x+0.52*R ≤ r) (hR : 0 < R) (hx : R/4 ≤ x)
    (ht : r+x+0.52*R ≤ T) (hu : T ≤ r+x+R) :
    T^3-3*T*(r^2+x^2+R^2/4-2*R^2/3)+2*(r^3+x^3+x*(R^2/4)) ≤
      3*(x+0.52*R)*(T^2-(r^2+x^2+R^2/4-2*R^2/3)) := by
  let g := T-(r+x+0.52*R)
  let q := r-(x+0.52*R)
  let p := x-R/4
  have hg : 0 ≤ g := sub_nonneg.mpr ht
  have hq : 0 ≤ q := sub_nonneg.mpr hr
  have hp : 0 ≤ p := sub_nonneg.mpr hx
  have hb : 0 ≤ (0.48*R)^2-g^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ hg (by unfold g; linarith only [hu]) 2)
  rw [← sub_nonneg,show T = r+x+0.52*R+g by unfold g; ring,
    show r=x+0.52*R+q by unfold q; ring,show x=p+R/4 by unfold p; ring]
  apply le_trans _ (sub_le_self _ (show 0 ≤ ((0.48*R)^2-g^2)*(g+3*p+3*q+2.31*R) by positivity))
  ring_nf
  positivity
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma towerMoment8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R) :
    W.l z^2+W.l y^2+R^2/4 ≤ (W.A^2).trace ∧
    (W.A^3).trace ≤ W.l z^3+W.l y^3+W.l y*((W.A^2).trace-W.l z^2-W.l y^2) := by
  let B := (univ.erase z).erase y
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f y+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hy,add_assoc]
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hy]; simp
  change ∑ i ∈ B,W.l i = R at he
  have h2 : ∑ i ∈ B, (R/2*W.l i-R^2/16) ≤ ∑ i ∈ B, W.l i^2 := by
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (W.l i-R/4)]
  rw [sum_sub_distrib,← mul_sum,he,sum_const,hc,nsmul_eq_mul] at h2
  norm_num at h2
  have h3 : ∑ i ∈ B, W.l i^3 ≤ W.l y * ∑ i ∈ B,W.l i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hz i (mem_erase.mp hi).2) (sq_nonneg _)
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  constructor
  · linarith only [h2]
  linarith only [h3]

lemma towerSpectralUpper8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R T S J : ℝ} (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R)
    (hr : W.l y+0.52*R ≤ W.l z) (hx : R/4 ≤ W.l y) (hR : 0 < R)
    (ht : 1-0.48*R ≤ T) (hu : T ≤ 1)
    (hp : (W.A^2).trace ≤ S+2*R^2/3) (hj : J ≤ (W.A^3).trace) :
    T^3-3*T*S+2*J ≤ 3*(W.l y+0.52*R)*(T^2-S) := by
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm, add_sum_erase _ W.l hy]
  have ht' : W.l z+W.l y+0.52*R ≤ T := by linarith only [ht,hn]
  have hu' : T ≤ W.l z+W.l y+R := by linarith only [hn,hu]
  obtain ⟨h2,h3⟩ := W.towerMoment8 hy hz he
  have g : 0 ≤ 3*(T-(W.l y+0.52*R))-2*W.l y := by linarith only [ht',W.hl z,hr,hR]
  have g' : 0 ≤ 3*(T-(W.l y+0.52*R)) := by linarith only [ht',W.hl z]
  linarith only [towerUpperPoly8 hr hR hx ht' hu',hj,h3,
    mul_le_mul_of_nonneg_left hp g', mul_le_mul_of_nonneg_left h2 g]

noncomputable def blockAct8 (Q : Finset (Fin 6)) (f : Fin 6 → ℝ) (i : Fin 6) :=
  ∑ r ∈ Q,W.A i r*f r

lemma blockStep8 {Q : Finset (Fin 6)} {m : ℕ} (h : W.N m ⊆ Q) (i : Fin 6) :
    W.blockAct8 Q (W.col8 m) i ≤ W.col8 (m+1) i := by
  have he : W.col8 (m+1) i = ∑ r,W.A i r*W.col8 m r := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [he]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun j _ hj => mul_nonneg (W.ha i j) ?_
  exact le_of_not_gt fun hh => hj (h (W.inN.mpr hh))

lemma blockPos8 {Q : Finset (Fin 6)} (h : W.N 0 ⊆ Q) (i : Fin 6) :
    0 ≤ W.blockAct8 Q (W.col8 1) i+W.s*W.col8 1 i := by
  have hl (r : Fin 6) : W.s*(-W.col8 0 r) ≤ W.col8 1 r := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 r W.j,powers_nn W.ha 1 r W.j]
  have hs := W.blockStep8 h i
  have hh : -(W.s*W.blockAct8 Q (W.col8 0) i) ≤ W.blockAct8 Q (W.col8 1) i := by
    unfold blockAct8
    rw [mul_sum,← sum_neg_distrib]
    refine sum_le_sum fun r _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hl r) (W.ha i r)]
  linarith only [hh,mul_le_mul_of_nonneg_left hs W.hs.le]

set_option maxHeartbeats 2000000 in
lemma blockIdentity8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (f : Fin 6 → ℝ) (s : ℝ) :
    let C := W.blockAct8 {w,u,a}
    let Z := fun i => C f i+s*f i
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    let T := W.A w w+W.A u u+W.A a a
    (s^3+s^2*T+s*E+F)*C (C f) w =
       s^2*C (C Z) w+(s*E+F)*C Z w-s*F*Z w := by
  simp [blockAct8,blockE8,detOut,hwu,hwa,hua]
  ring

lemma blockSign8 {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (he : 0 ≤ W.blockE8 w u a) (hf : 0 < W.detOut w u a)
    (hb : W.detOut w u a ≤ W.A w w*W.blockE8 w u a)
    (hn : ∀ m ≤ 2, W.N m ⊆ {w,u,a}) : w ∉ W.N 3 := by
  let Q : Finset _ := {w,u,a}
  let C := W.blockAct8 Q
  let f := W.col8 1
  let Z := fun i => C f i+W.s*f i
  let T := W.A w w+W.A u u+W.A a a
  let E := W.blockE8 w u a
  let F := W.detOut w u a
  have ht : 0 ≤ T := add_nonneg (add_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  have hz (i) : 0 ≤ Z i := W.blockPos8 (hn 0 (by decide)) i
  have hc (i) : 0 ≤ C Z i := sum_nonneg fun r _ => mul_nonneg (W.ha _ _) (hz r)
  have hcc : 0 ≤ C (C Z) w := sum_nonneg fun r _ => mul_nonneg (W.ha _ _) (hc r)
  have hd : W.A w w*Z w ≤ C Z w := single_le_sum
    (f:=fun r => W.A w r*Z r) (fun r _ => mul_nonneg (W.ha _ _) (hz r)) (show w ∈ Q by simp [Q])
  have hs := W.hs
  change 0 ≤ E at he
  change 0 < F at hf
  change F ≤ W.A w w*E at hb
  have hp : 0 < W.s^3+W.s^2*T+W.s*E+F := by positivity
  have hL : 0 ≤ C (C f) w := by
    apply nonneg_of_mul_nonneg_right _ hp
    have hi : (W.s^3+W.s^2*T+W.s*E+F)*C (C f) w =
       W.s^2*C (C Z) w+(W.s*E+F)*C Z w-W.s*F*Z w := W.blockIdentity8 hwu hwa hua f W.s
    rw [hi]
    linarith only [mul_nonneg (sq_nonneg W.s) hcc,mul_nonneg hf.le (hc w),
      mul_le_mul_of_nonneg_left hd (mul_nonneg hs.le he),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hs.le) (hz w)]
  have h2 : C (C f) w ≤ C (W.col8 2) w :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (W.blockStep8 (hn 1 (by decide)) i) (W.ha _ _)
  exact fun hm => (W.inN.mp hm).not_ge (hL.trans (h2.trans (W.blockStep8 (hn 2 le_rfl) w)))

lemma towerDet8 {w u a z y : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (he : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hm : 1-0.48*R ≤ W.A w w+W.A u u)
    (hc : ∀ i ∈ ({w,u,a} : Finset (Fin 6))ᶜ, W.Low8 R i) :
    0 < W.blockE8 w u a ∧ 0 < W.detOut w u a ∧ W.detOut w u a ≤ W.A w w*W.blockE8 w u a := by
  let Q : Finset _ := {w,u,a}
  let T := W.A w w+W.A u u+W.A a a
  have h : W.Spectral R (W.l z) := he.symm ▸ (W.duoAt hz hy hy').1
  have hb : Qᶜ.card = 3 := by rw [card_compl,Fintype.card_fin]; simp [Q,hwu,hwa,hua]
  obtain ⟨h2,h3⟩ := W.towerCharge8 hb hc
  rw [compl_compl] at h2 h3
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm,add_sum_erase _ W.l hy]
  have hw : W.l y+0.52*R ≤ W.A w w := by linarith only [hn,hm,h.diag u]
  have hr := hw.trans (h.diag w)
  have hx : R/4 ≤ W.l y := by linarith only [hn,h.small]
  have ht : 1-0.48*R ≤ T := by unfold T; linarith only [hm,W.ha a a]
  have ht' : 0 ≤ T := by unfold T; exact add_nonneg (add_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  obtain ⟨hu,hS,hE,hF⟩ := W.blockData8 hwu hwa hua
  have hp := W.towerSpectralDet8 hy (hz y) hy' he.symm hr hx h.pos
    ht
  have hlower : 0 < W.detOut w u a := by
    change 6*W.detOut w u a = T^3-3*T*inside9 W.A Q+2*W.triSum Q Q Q at hF
    have hM : ∑ i ∈ Qᶜ, W.A i i = 1-T := by
      have hh := sum_add_sum_compl Q (fun i => W.A i i)
      rw [W.tr] at hh
      unfold Q at hh
      rw [sum_insert (by simp [hwu,hwa]),sum_pair hua] at hh
      unfold T
      linarith only [hh]
    have hs := W.towerSquare8 hb hM
    rw [compl_compl] at hs
    rw [hM] at h3
    linarith only [hp,h3,hF,mul_le_mul_of_nonneg_left hs ht']
  have hupp := W.towerSpectralUpper8 hy hy' he.symm hr hx h.pos ht hu h2 (W.cutCube Q)
  have hm' : W.detOut w u a ≤ (W.l y+0.52*R)*W.blockE8 w u a := by
    unfold T Q at hupp
    linarith only [hupp,hF,congrArg (fun r : ℝ => (W.l y+0.52*R)*r) hE]
  have hE' : 0 < W.blockE8 w u a := pos_of_mul_pos_right (hlower.trans_le hm')
    (add_nonneg (W.hl _).le (mul_nonneg (by norm_num) h.pos.le))
  exact ⟨hE',hlower,hm'.trans (mul_le_mul_of_nonneg_right hw hE'.le)⟩
end NLA.Statements.MF15.Eight
