import MF15Proof.OuterReturns

/-! Bound the cost of a three-row block and transfer its gain. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma triExcess {R ρ d I s m : ℝ}
    (hr : 0 < R) (hp : d ≤ ρ)
    (h : (102/100*R ≤ d ∧ I=26/100*R^2 ∧ m=38/100*R^2 ∧ 4/5*R ≤ s) ∨
         (89/100*R ≤ d ∧ I=293/1000*R^2 ∧ m=25/100*R^2 ∧ 89/100*R ≤ s)) :
    ρ*(d^2/2+I-5/32*R^2)+d^3/6+d*I ≤ (d^2-m)*(ρ+s) := by
  rcases h with ⟨hd,rfl,rfl,hs⟩|⟨hd,rfl,rfl,hs⟩
  · have hh := sub_nonneg.mpr hd
    have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 102/100*R) hd 2
    have hu : 0 ≤ d^2/2-(26/100*R^2)-38/100*R^2+5/32*R^2 := by
      linarith only [hj,sq_nonneg R]
    have hv : 0 ≤ d^2-38/100*R^2 := by linarith only [hj,sq_nonneg R]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hu,mul_nonneg (sub_nonneg.mpr hs) hv,
      pow_nonneg hh 3,mul_nonneg (pow_nonneg hh 2) hr.le,mul_nonneg hh (sq_nonneg R),pow_pos hr 3]
  · have hh := sub_nonneg.mpr hd
    have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) hd 2
    have hu : 0 ≤ d^2/2-(293/1000*R^2)-25/100*R^2+5/32*R^2 := by
      linarith only [hj,sq_nonneg R]
    have hv : 0 ≤ d^2-25/100*R^2 := by linarith only [hj,sq_nonneg R]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hu,mul_nonneg (sub_nonneg.mpr hs) hv,
      pow_nonneg hh 3,mul_nonneg (pow_nonneg hh 2) hr.le,mul_nonneg hh (sq_nonneg R),pow_pos hr 3]

lemma triEstimate {R ρ a c P F K B J M I s m : ℝ}
    (hr : 0 < R) (hs : 0 < s) (ha : a ≤ ρ) (hc : c ≤ ρ)
    (hd : 89/100*R ≤ a+c-ρ) (ht : 1-(a+c) ≤ 36/100*R)
    (hm : 0 ≤ m)
    (hx : ρ*((a+c-ρ)^2/2+I-5/32*R^2)+(a+c-ρ)^3/6+(a+c-ρ)*I ≤
      ((a+c-ρ)^2-m)*(ρ+s))
    (hl : 5/16*R^2 ≤ J-ρ^2) (hh : M-ρ^3 ≤ (1-ρ)*(J-ρ^2))
    (hJ : J ≤ a^2+c^2+2*(P+F+K)+2*I)
    (hM : a^3+c^3+3*((a+c)*P+a*F+c*K+B) ≤ M) :
    B-c*F-a*K ≤ (a*(a+c-ρ)-m)*(s+c) := by
  have hd' : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hd
  have hp : 0 ≤ ρ := by linarith only [ha,hc,hd']
  have hpos : 0 ≤ a+c := by linarith only [hp,hd']
  have hj : 0 ≤ J-ρ^2 := (by positivity : 0 ≤ 5/16*R^2).trans hl
  have hcoef : 0 ≤ 3*(a+c-ρ)-2*(1-ρ) := by linarith only [hd,ht,hr]
  have hu : B-c*F-a*K ≤ ρ*((a+c-ρ)^2/2+I-5/32*R^2)+(a+c-ρ)^3/6+(a+c-ρ)*I := by
    linarith only [hM,mul_le_mul_of_nonneg_left hJ hpos,hh,mul_nonneg hcoef hj,
      mul_le_mul_of_nonneg_left hl hp]
  linarith only [hu,hx,mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)) hd',
    mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hc)) hd',mul_nonneg (sub_nonneg.mpr hc) hm]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma cutSquare (B : Finset (Fin 6)) :
    (W.A^2).trace ≤ inside9 W.A Bᶜ+2*∑ i ∈ B, (W.A^2) i i := by
  have hside (i) : side9 W.A univ i = (W.A^2) i i := by rw [sq,Matrix.mul_apply]; rfl
  have hm : ∑ i ∈ Bᶜ, side9 W.A B i ≤ ∑ i ∈ B, (W.A^2) i i := by
    unfold side9
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← hside]
    unfold side9
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Bᶜ)
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)))
    exact sum_le_sum fun _ _ => (mul_comm _ _).le
  have hsum : (∑ i ∈ Bᶜ, (W.A^2) i i) = (∑ i ∈ Bᶜ, side9 W.A B i) + inside9 W.A Bᶜ := by
    unfold inside9
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← hside]
    exact (sum_add_sum_compl B (fun j => W.A i j*W.A j i)).symm
  change (∑ i, (W.A^2) i i) ≤ _
  rw [← sum_add_sum_compl B]
  linarith only [hsum,hm]

lemma cutCube (B : Finset (Fin 6)) :
    W.triSum B B B ≤ (W.A^3).trace := by
  change _ ≤ ∑ i, (W.A^3) i i
  rw [← W.triFull]
  unfold triSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)))
  refine sum_le_sum fun _ _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _))

lemma cutThree (u v t : Fin 6) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    W.A u u^3+W.A v v^3+3*((W.A u u+W.A v v)*(W.A u v*W.A v u)+
      W.A u u*(W.A t u*W.A u t)+W.A v v*(W.A t v*W.A v t)+W.A t u*W.A u v*W.A v t) ≤
      (W.A^3).trace := by
  have hh := W.cutCube {u,v,t}
  simp [triSum,huv,hut,hvt] at hh
  linarith only [hh,pow_nonneg (W.ha t t) 3,
    mul_nonneg (W.ha t t) (mul_nonneg (W.ha u t) (W.ha t u)),
    mul_nonneg (W.ha t t) (mul_nonneg (W.ha v t) (W.ha t v)),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v u) (W.ha u t))]

lemma cutTwo {I : ℝ} {u v t : Fin 6} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (he : (W.innerSet t)ᶜ = {u,v,t})
    (hi : W.A t t^2/2+(∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ I) :
    (W.A^2).trace ≤ W.A u u^2+W.A v v^2+2*(W.A u v*W.A v u+
      W.A t u*W.A u t+W.A t v*W.A v t)+2*I := by
  have hh := W.cutSquare (W.innerSet t)
  rw [he] at hh
  simp [inside9,side9,huv,hut,hvt] at hh
  linarith only [hh,hi]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1400000 in
lemma blockUpperPoly8 {R r x T : ℝ} (hr : x+0.64*R ≤ r) (hR : 0 < R) (hx : R/4 ≤ x)
    (ht : r+x+0.64*R ≤ T) (hu : T ≤ r+x+R) :
    T^3-3*T*(r^2+x^2+R^2/4-2*R^2/3)+2*(r^3+x^3+r*(R^2/4)) ≤
      3*(x+0.64*R)*(T^2-(r^2+x^2+R^2/4-2*R^2/3)) := by
  let g := T-(r+x+0.64*R)
  let q := r-(x+0.64*R)
  let p := x-R/4
  have hg : 0 ≤ g := sub_nonneg.mpr ht
  have hq : 0 ≤ q := sub_nonneg.mpr hr
  have hp : 0 ≤ p := sub_nonneg.mpr hx
  have hb : 0 ≤ (0.36*R)^2-g^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ hg (by unfold g; linarith only [hu]) 2)
  rw [← sub_nonneg,show T = r+x+0.64*R+g by unfold g; ring,
    show r=x+0.64*R+q by unfold q; ring,show x=p+R/4 by unfold p; ring]
  apply le_trans _ (sub_le_self _ (show 0 ≤ ((0.36*R)^2-g^2)*(g+3*p+3*q+2.67*R) by positivity))
  ring_nf
  positivity
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma blockMoment8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i, W.l i ≤ W.l z)
    {R : ℝ} (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R) :
    W.l z^2+W.l y^2+R^2/4 ≤ (W.A^2).trace ∧
    (W.A^3).trace ≤ W.l z^3+W.l y^3+W.l z*((W.A^2).trace-W.l z^2-W.l y^2) := by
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
  have h3 : ∑ i ∈ B, W.l i^3 ≤ W.l z * ∑ i ∈ B,W.l i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  constructor
  · linarith only [h2]
  linarith only [h3]

lemma blockSpectralUpper8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i, W.l i ≤ W.l z)
    {R T S J : ℝ} (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R)
    (hr : W.l y+0.64*R ≤ W.l z) (hx : R/4 ≤ W.l y) (hR : 0 < R)
    (ht : 1-0.36*R ≤ T) (hu : T ≤ 1)
    (hp : (W.A^2).trace ≤ S+2*R^2/3) (hj : J ≤ (W.A^3).trace) :
    T^3-3*T*S+2*J ≤ 3*(W.l y+0.64*R)*(T^2-S) := by
  have hn : W.l z+W.l y+R = 1 := by
    linarith only [he,add_sum_erase univ W.l (mem_univ z),W.norm, add_sum_erase _ W.l hy]
  have ht' : W.l z+W.l y+0.64*R ≤ T := by linarith only [ht,hn]
  have hu' : T ≤ W.l z+W.l y+R := by linarith only [hn,hu]
  obtain ⟨h2,h3⟩ := W.blockMoment8 hy hz he
  have g : 0 ≤ 3*(T-(W.l y+0.64*R))-2*W.l z := by linarith only [ht',W.hl z]
  have g' : 0 ≤ 3*(T-(W.l y+0.64*R)) := by linarith only [ht',W.hl z]
  linarith only [blockUpperPoly8 hr hR hx ht' hu',hj,h3,
    mul_le_mul_of_nonneg_left hp g', mul_le_mul_of_nonneg_left h2 g]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
set_option maxHeartbeats 1300000 in
lemma wideUpperPoly8 {R r x c : ℝ} (hr : 0 < r) (hx : 0 < x) (hR : 0 < R)
    (hc : 0.69*R ≤ c) :
    let T := r+x+c
    let S := r^2+x^2+R^2/4-2*R^2/3
    T^3-3*T*S+2*(r^3+x^3+r*(R^2/4)) < 3*(c+0.1*R)*(T^2-S) := by
  dsimp only
  let g := c-0.69*R
  have hg : 0 ≤ g := sub_nonneg.mpr hc
  rw [← sub_pos,show c=0.69*R+g by unfold g; ring]
  ring_nf
  positivity

variable (W : Eight)
lemma wideSpectralUpper8 {z y : Fin 6} (hy : y ∈ univ.erase z) (hz : ∀ i, W.l i ≤ W.l z)
    {R T S J c : ℝ} (hx : R/4 ≤ W.l y) (he : ∑ i ∈ (univ.erase z).erase y, W.l i = R)
    (hR : 0 < R) (hc : 0.69*R ≤ c) (ht : T = W.l z+W.l y+c)
    (hp : (W.A^2).trace ≤ S+2*R^2/3) (hj : J ≤ (W.A^3).trace) :
    T^3-3*T*S+2*J < 3*(c+0.1*R)*(T^2-S) := by
  subst T
  obtain ⟨h2,h3⟩ := W.blockMoment8 hy hz he
  have hr := W.hl z
  have hx0 := W.hl y
  have hs := wideUpperPoly8 hr hx0 hR hc
  dsimp only at hs
  linarith only [hs,hj,h3,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*(W.l z+W.l y-0.1*R) by linarith only [hx,hR,hr]),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ W.l z+3*W.l y-0.3*R by linarith only [hx,hR,hr])]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma triMass {R ρ : ℝ} (h : W.Spectral R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    1-18/100*R+W.A t t/2 ≤ ∑ i ∈ (W.innerSet t)ᶜ, W.A i i := by
  have hr := h.pos
  have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
    by_contra! hh
    linarith only [h.thin 2 q le_rfl hq hm he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
  obtain ⟨hc,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hb : W.A t t+2*∑ i ∈ W.innerSet t, W.A i i ≤ ∑ m ∈ Icc 2 8, W.D m := by
    rw [← sum_fiberwise_of_maps_to (s := Icc 2 8) (t := W.suffix 2) (g := W.v)
      (fun m hm => mem_image_of_mem W.v hm),mul_sum]
    rw [← add_sum_erase _ _ ht]
    apply add_le_add
    · obtain ⟨m,hm,he⟩ := mem_image.mp (show t ∈ (Icc 2 8).image W.v from ht)
      refine le_trans ?_ (single_le_sum (f:=W.D) (fun j _ => W.d_nn j) (mem_filter.mpr ⟨hm,he⟩))
      rw [D,he]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hc ht hn hi
    have hsub : ({a,b} : Finset ℕ) ⊆ (Icc 2 8).filter (fun m => W.v m = i) :=
      insert_subset (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,ea⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩,eb⟩))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => W.d_nn j))
    rw [sum_pair hab.ne,D,D,ea,eb,two_mul]
  have hs := sum_add_sum_compl (W.innerSet t) (fun i => W.A i i)
  rw [W.tr] at hs
  linarith only [hs,hb,hl]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma triBlock {a c b p q f k g l s U H V R ρ X Z : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hs : 0 < s) (hv : 0 < V)
    (hr : 0 < R) (hρ : 89/100*R ≤ ρ) (_hs' : 4/5*R ≤ s)
    (ha' : a ≤ ρ) (hc' : c ≤ ρ) (hdiag : 89/100*R ≤ a+c-ρ)
    (hd : ρ*(a+c-ρ) ≤ a*c-p*q-g*f-l*k)
    (ht : 0 < a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g))
    (h0 : -s*U ≤ a*U+p*H+f*(-V)) (h1 : a*U+p*H+f*(-V) ≤ X)
    (h2 : -s*H ≤ q*U+c*H+k*(-V)) (h3 : q*U+c*H+k*(-V) ≤ Z)
    (h4 : -s*(-V) ≤ g*U+l*H+b*(-V)) :
    s*(a+c-ρ)*V ≤ g*X+l*Z := by
  have hr' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd' : 0 ≤ a*c-p*q := by
    linarith only [hd,mul_nonneg hg hf,mul_nonneg hl hk,mul_le_mul_of_nonneg_left hdiag hr'.le,mul_pos hr' hr]
  have h5 : s*(a*c-p*q-g*f-l*k)*V + s*(g*a*U+l*c*H) ≤ g*(c+s)*X+l*(a+s)*Z := by
    linarith only [mul_pos ht hv,mul_le_mul_of_nonneg_left h4 hd',
      mul_le_mul_of_nonneg_left h0 (mul_nonneg hl hq),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hg hp),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hg (add_nonneg hc hs.le)),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hl (add_nonneg ha hs.le))]
  have h6 : s*(a*c-p*q-g*f-l*k)*V + s*(a+c-ρ)*(s*V) ≤ (ρ+s)*(g*X+l*Z) := by
    have hpos : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hdiag
    have hh : s*V ≤ g*U+l*H := by linarith only [h4,mul_nonneg hb hv.le]
    linarith only [h5,mul_le_mul_of_nonneg_left (h0.trans h1) (mul_nonneg hg (sub_nonneg.mpr hc')),
      mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hl (sub_nonneg.mpr ha')),
      mul_le_mul_of_nonneg_left hh (mul_nonneg hs.le hpos)]
  apply le_of_mul_le_mul_left _ (add_pos hr' hs)
  linarith only [h6,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hs.le) hv.le]

variable (W : Eight) {R ρ : ℝ}

lemma triGain (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    : W.s*(W.A u u+W.A v v-ρ)*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  have hm' (i) := W.innerStep hb ht hn i
  simp only [he',sum_insert (show u ∉ ({v,t} : Finset _) by simp [huv,hut]),
    sum_pair hvt] at hm'
  have hdiag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
    have hout : (W.suffix 2)ᶜ = {u,v} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
        (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
      rw [card_compl,hb,card_pair huv]; decide
    have hsum := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
    rw [hout,sum_pair huv,W.tr] at hsum
    have hr := h.pos
    have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
      by_contra! hh
      linarith only [h.thin 2 q le_rfl hq hm he,
        pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
    linarith only [hsum,(W.suffix_cost 2).trans hl.le,h.small]
  have hpair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
    let r := 1-ρ
    have hr := h.pos
    have hr0 : 5*R ≤ 4*r := h.small
    have ht' : r-36/100*R ≤ W.A u u+W.A v v-ρ := by
      have hx := W.innerMass h hq hm he ht hn
      have hx' := W.triMass h hq hm he ht hn
      rw [he'] at hx'
      simp [huv,hut,hvt] at hx'
      unfold r
      linarith only [hx',hx.2]
    have hl : 0 ≤ r-36/100*R := by linarith only [hr0,hr]
    have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
      linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
    unfold SquareBound at hj
    unfold r at hh
    linarith only [W.triSquare u v t huv hut hvt,hj,hh,sq_nonneg (W.A t t)]
  refine triBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u) (W.ha u t)
    (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (neg_pos.mpr (W.inN.mp hn))
    h.pos ((W.highOutside h le_rfl hq hm he hb hu).trans (h.diag u)) hs
    (h.diag u) (h.diag v) hdiag hpair
    (W.innerDet h hc hd hs hq hm he ht hn huv hu hv).1 ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' u).2
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

def triCase (R m : ℝ) (t : Fin 6) :=
  (W.A t t ≤ 1/10*R ∧ m=38/100*R^2) ∨ (89/100*R ≤ W.s ∧ m=25/100*R^2)

lemma triData (h : W.Spectral R ρ) (hc : W.MidCost R) (hf : W.FineCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    {m : ℝ} (hx : W.triCase R m t) :
    let a := W.A u u
    let c := W.A v v
    W.A t u*W.A u v*W.A v t-c*(W.A t u*W.A u t)-a*(W.A t v*W.A v t) ≤
      (a*(a+c-ρ)-m)*(W.s+c) := by
  intro a c
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  have hr := h.pos
  have ha : a ≤ ρ := h.diag u
  have hv' : c ≤ ρ := h.diag v
  have ht' := (W.innerMass h hq hm he ht hn).2
  have ht'' := W.triMass h hq hm he ht hn
  rw [he'] at ht''
  simp [huv,hut,hvt] at ht''
  have hm' : 1-18/100*R-W.A t t/2 ≤ a+c := by unfold a c; linarith only [ht'']
  have hd : 89/100*R ≤ a+c-ρ := by linarith only [hm',ht',h.small]
  have hp : a+c-ρ ≤ ρ := by linarith only [ha,hv']
  have hsum (B : ℝ) (hB : ∀ i p q, 2 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
       (W.A^2) i i ≤ B) :
       (∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 3*B := by
    have hl : (∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ ∑ _i ∈ W.innerSet t, B := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hb ht hn hi
      exact hB i a b ha hab hb (ea ▸ W.v_in a (by omega)) (eb ▸ W.v_in b hb)
    rw [sum_const,innerSet,card_erase_of_mem ht,hb,nsmul_eq_mul] at hl
    norm_num at hl
    exact hl
  obtain ⟨hl,hh⟩ := W.fineTrace h
  have hnn : 0 ≤ m := by rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> positivity
  have hS : 1-(a+c) ≤ 36/100*R := by linarith only [hm',ht']
  rcases hx with ⟨h1,rfl⟩|⟨h1,rfl⟩
  · have hI : W.A t t^2/2+(∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 26/100*R^2 := by
      have hu' := hsum (85/1000*R^2) (fun i p q hp hq hm hi hj => (hc hs i p q hp hq hm hi hj).1)
      linarith only [hu',pow_le_pow_left₀ (W.ha _ _) h1 2]
    have hd' : 102/100*R ≤ a+c-ρ := by linarith only [hm',h1,h.small]
    exact triEstimate hr W.hs ha hv' hd hS hnn
      (triExcess hr hp (.inl ⟨hd',rfl,rfl,hs⟩)) hl hh
      (W.cutTwo huv hut hvt he' hI) (W.cutThree u v t huv hut hvt)
  have hI : W.A t t^2/2+(∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 293/1000*R^2 := by
    have hu' := hsum (76/1000*R^2) (fun i p q hp hq hm hi hj => (hf h1 i p q hp hq hm hi hj).1)
    linarith only [hu',pow_le_pow_left₀ (W.ha _ _) ht' 2,sq_nonneg R]
  exact triEstimate hr W.hs ha hv' hd hS hnn
    (triExcess hr hp (.inr ⟨hd,rfl,rfl,h1⟩)) hl hh
    (W.cutTwo huv hut hvt he' hI) (W.cutThree u v t huv hut hvt)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma triFee {a c g l p k f s Z V X Y H m T D U : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hg : 0 ≤ g) (_hl : 0 ≤ l) (hf : 0 ≤ f)
    (hs : 0 < s) (hv : 0 < V) (hZ : 0 < Z) (hm : m ≤ a*D)
    (hgain : s*D*V ≤ g*X+l*(-Z))
    (hB : g*p*k-c*(g*f)-a*(l*k) ≤ (a*D-m)*(s+c))
    (h1 : -s*H ≤ -Z) (h2 : c*H+k*(-V) ≤ -Z)
    (hy : s*V ≤ Y)
    (hkeep : g*(a*X+p*(-Z)+f*Y)-T*V ≤ g*U) :
    (s*m-T)*V ≤ g*U := by
  have hlow : (s+c)*Z ≤ s*k*V := by
    linarith only [mul_le_mul_of_nonneg_left h1 hc,mul_le_mul_of_nonneg_left h2 hs.le]
  have hfee : (g*p-a*l)*Z ≤ (a*D-m)*s*V+s*(g*f)*V := by
    rcases le_total (g*p-a*l) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hZ.le).trans
        (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hs.le) hv.le)
          (mul_nonneg (mul_nonneg hs.le (mul_nonneg hg hf)) hv.le))
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hs hc)
    linarith only [mul_le_mul_of_nonneg_left hlow h,mul_le_mul_of_nonneg_right hB (mul_pos hs hv).le,
      mul_nonneg (mul_nonneg (sq_nonneg s) (mul_nonneg hg hf)) hv.le]
  linarith only [hkeep,hfee,mul_le_mul_of_nonneg_left hgain ha,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hg hf)]

variable (W : Eight) {R ρ : ℝ}

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}
lemma triStep (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hf : W.FineCost R) (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (ht : W.v 1 ∈ W.suffix 2) (h1 : (W.N 1).card ≤ 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hv2 : v ∈ W.N 2) (h2 : W.N 2 ⊆ {v,W.v 2})
    {m : ℝ} (hm' : W.triCase R m (W.v 1)) :
    (W.s*m-(W.A^3) (W.v 2) (W.v 2))*W.X 1 ≤ W.A (W.v 1) u*W.col8 3 u := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  let i := W.v 2
  let t := W.v 1
  have hn : t ∈ W.N 1 := W.v_in 1 (by decide)
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  have hx := W.xp 1 (by decide)
  have hr := h.pos
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have hit : i ≠ t := W.different 1 (by decide)
  have hg := W.triGain h hj hc hd hs hq hm he ht hn huv hu hv
  have hB := W.triData h hc hf hs hq hm he ht hn huv hu hv hm'
  have hcube : W.A t u*W.A u i*W.A i t ≤ (W.A^3) i i := by
    have hh := single_le_sum (f:=fun r => W.A i r*(W.A^2) r i)
      (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ t)
    rw [← Matrix.mul_apply,← pow_succ'] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (square_edge W.ha t u i) (W.ha i t)]
  have loss : -((W.A^3) i i*W.X 1) ≤ W.A t u*W.A u i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i t*W.X 1 ≤ W.col8 2 i at hh
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (W.ha t u) (W.ha u i)),
      mul_le_mul_of_nonneg_right hcube hx.le]
  have keep : W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t+
      W.A u i*W.col8 2 i ≤ W.col8 3 u := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
      (subset_univ ({u,t,v,i} : Finset _)) (fun r _ hr =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr
          (mem_insert.mpr (.inr (mem_insert.mpr (.inr (h2 (W.inN.mpr h'))))))))
    rw [sum_insert (by simp [hut,huv,hui] : u ∉ ({t,v,i} : Finset _)),
      sum_insert (by simp [hvt.symm,hit.symm] : t ∉ ({v,i} : Finset _)),sum_pair hvi] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    linarith only [hh]
  have ha := W.highOutside h le_rfl hq hm he hb hu
  have hdiag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
    have hmass := W.triMass h hq hm he ht hn
    have hset : (W.innerSet t)ᶜ = {u,v,t} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,innerSet,hu,hv]
      rw [card_compl,innerSet,card_erase_of_mem ht,hb]
      simp [huv,hut,hvt]
    change 1-18/100*R+W.A t t/2 ≤ ∑ j ∈ (W.innerSet t)ᶜ, W.A j j at hmass
    rw [hset] at hmass
    simp [huv,hut,hvt] at hmass
    have hsmall : W.A t t ≤ 36/100*R := (W.innerMass h hq hm he ht hn).2
    linarith only [hmass,hsmall,h.small]
  have hm0 : m ≤ W.A u u*(W.A u u+W.A v v-ρ) := by
    have hh := mul_le_mul ha hdiag (by positivity) (W.ha u u)
    rcases hm' with ⟨_,rfl⟩|⟨_,rfl⟩ <;> linarith only [hh,sq_nonneg R]
  let Z := -W.col8 2 v
  have hz : 0 < Z := neg_pos.mpr (W.inN.mp hv2)
  have hz' : -Z = W.col8 2 v := neg_neg _
  have hv1 : -W.s*W.col8 1 v ≤ -Z := by
    rw [hz']
    unfold col8
    linarith only [lev_pair W.hd W.hs 2 v W.j,powers_nn W.ha 2 v W.j]
  have hv2' : W.A v v*W.col8 1 v+W.A v t*(-W.X 1) ≤ -Z := by
    rw [hz',show -W.X 1 = W.col8 1 t from neg_neg _]
    exact W.only_lower hn h1 hvt
  refine triFee (W.ha u u) (W.ha v v) (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs hx hz hm0 (X:=W.col8 2 u) (p:=W.A u v) (Y:=W.col8 2 t) ?_ hB hv1 hv2'
    (W.after_dip 1) ?_
  · rw [hz']; exact hg
  rw [hz']
  change _ - (W.A^3) i i*W.X 1 ≤ W.A t u*W.col8 3 u
  linarith only [loss,mul_le_mul_of_nonneg_left keep (W.ha t u)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma triSix (h : W.Spectral R ρ) (h1 : (W.N 1).card ≤ 1) (h3 : (W.N 3).card ≤ 1)
    (hn : W.v 3 ∈ W.N 6) {x : Fin 6} (hx : x ≠ W.v 3)
    (hg : R^3/16*W.X 1 ≤ W.A (W.v 1) x*W.col8 3 x) : False := by
  let e := W.v 3
  let t := W.v 1
  have hh : 0 ≤ W.col8 3 x :=
    le_of_not_gt fun h' => hx (card_le_one.mp h3 x (W.inN.mpr h') _ (W.v_in 3 (by decide)))
  have hbad : (W.A^3) e x*W.col8 3 x + (W.A^3) e e * (-W.X 3) < 0 := by
    rw [show -W.X 3 = W.col8 3 e from neg_neg _]
    have hl := pair_lower (fun r => (W.A^3) e r * W.col8 3 r) x e hx (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h' => hr
        (card_le_one.mp h3 r (W.inN.mpr h') e (W.v_in 3 (by decide)))))
    refine hl.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
    exact W.inN.mp hn
  have hlow : W.X 3 ≤ (W.A^2) e t*W.X 1 := by
    have hu := W.simpleSum (by decide) h1 2 e
    change -(W.A^2) e t * W.X 1 ≤ W.col8 3 e at hu
    change -W.col8 3 e ≤ _
    linarith only [hu]
  have hp : (W.A^2) e t*W.A t x ≤ (W.A^3) e x := by
    rw [pow_succ W.A 2,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^2) e r * W.A r x)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ t)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hc : 16*(W.A^3) e e ≤ R^3 := by
    rw [hR]
    exact cube_cost W.ha W.hd W.hl W.hs e W.j (p:=3) le_rfl (by decide : 3 < 6)
      (W.neg 3 (by decide)) (W.inN.mp hn) a b c d hab hac had hbc hbd hcd
  change _ ≤ W.A t x*W.col8 3 x at hg
  linarith only [hbad,mul_le_mul_of_nonneg_right hp hh,
    mul_le_mul_of_nonneg_right hc (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left hlow (pow_nonneg h.pos.le 3),
    mul_le_mul_of_nonneg_left hg (powers_nn W.ha 2 e t)]

set_option maxHeartbeats 500000 in
lemma triFinish (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ) (hw : W.AllShiftCost R)
    (ha : W.AllCost R) (hf : W.FineCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    :
    1 < (W.N 1).card := by
  by_contra! h1
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨t,hn,ht⟩ := W.noHighStart h ha hw hf hs hq hm he
  have ht1 := card_le_one.mp h1 t hn _ (W.v_in 1 (by decide))
  subst t
  have hg := W.outerThird h hj hc hd hs hq hm he ht h1
  have hcard := W.outerChoice h hj hc hd hw ha hf hs hq hm he
  obtain ⟨v,hv,hvi⟩ := exists_mem_ne (by omega : 1 < (W.N 2).card) (W.v 2)
  have h2 : W.N 2 ⊆ {v,W.v 2} := by
    have hsub : ({v,W.v 2} : Finset _) ⊆ W.N 2 :=
      insert_subset hv (singleton_subset_iff.mpr (W.v_in 2 (by decide)))
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvi,hcard])).symm.subset
  have hv' : v ∉ W.suffix 2 := by
    intro hvs
    rcases (W.innerFill hb ht hn v hvs).1 2 hv with ⟨_,_,e⟩|⟨e,_⟩
    · exact hvi e.symm
    omega
  have htwo : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,hb]; decide
  obtain ⟨u,hu,huv⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have hu' := mem_compl.mp hu
  have hdiag := W.highOutside h le_rfl hq hm he hb hu'
  have hr := h.pos
  have hp := W.xp 1 (by decide)
  have hiq : W.v 2 ∈ W.N q := he ▸ W.v_in q hm
  have hstep (m : ℝ) := W.triStep (m:=m) h hj hf hc hd hs hq hm he ht h1 huv hu' hv' hv h2
  have hnu : u ∉ W.N 3 := by
    intro hun
    have h1' : u ∉ W.N 1 := fun h' => hu' ((card_le_one.mp h1 u h' _ hn).symm ▸ ht)
    have hs' := hdiag.trans (W.fresh_lt (m:=1) hun h1').le
    have hcost := (hf hs' _ 2 q le_rfl hq hm (W.v_in 2 (by decide)) hiq).2
    have hl := hstep (m:=25/100*R^2) (.inr ⟨hs',rfl⟩)
    have hx : 0 < W.s*(25/100*R^2)-(W.A^3) (W.v 2) (W.v 2) := by
      linarith only [hcost,mul_le_mul_of_nonneg_right hs' (sq_nonneg R),pow_pos hr 3]
    have hh : W.col8 3 u < 0 := W.inN.mp hun
    exact (mul_pos hx hp).not_ge (hl.trans (mul_nonpos_of_nonneg_of_nonpos (W.ha _ _) hh.le))
  have h3 : (W.N 3).card ≤ 1 := by
    have hset : (W.suffix 2)ᶜ = {u,v} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset hu
        (singleton_subset_iff.mpr (mem_compl.mpr hv'))) ?_
      rw [card_pair huv,htwo]
    have uniq (i) (hi : i ∈ W.N 3) : i = W.v 3 := by
      by_cases h' : i ∈ W.suffix 2
      · rcases (W.innerFill hb ht hn i h').1 3 hi with ⟨_,_,e⟩|⟨e,_⟩
        · exact e.symm
        omega
      have hh := mem_compl.mpr h'
      rw [hset,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · contradiction
      exact (W.near hv hi).elim
    exact card_le_one.mpr fun i hi j hj => (uniq i hi).trans (uniq j hj).symm
  have h6 := (W.laterChoice h hj hc hd hw ha hf hs hq hm he h1 h3).1
  rcases le_total (W.A (W.v 1) (W.v 1)) (1/10*R) with hh|hh
  · have hcost := (hc hs _ 2 q le_rfl hq hm (W.v_in 2 (by decide)) hiq).2
    have hl := hstep (m:=38/100*R^2) (.inl ⟨hh,rfl⟩)
    have hx : R^3/16 ≤ W.s*(38/100*R^2)-(W.A^3) (W.v 2) (W.v 2) := by
      linarith only [hcost,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
    have hu3 : u ≠ W.v 3 := fun e => hnu (e.symm ▸ W.v_in 3 (by decide))
    exact W.triSix h h1 h3 h6 hu3 ((mul_le_mul_of_nonneg_right hx hp.le).trans hl)
  have ht3 : W.v 1 ≠ W.v 3 := by
    intro e
    rw [e] at hg
    exact (W.inN.mp (W.v_in 3 (by decide))).not_ge
      ((by positivity : 0 ≤ 625/1000*R^2*W.X 1).trans hg)
  apply W.triSix h h1 h3 h6 ht3
  linarith only [mul_le_mul hh hg (by positivity) (W.ha _ _)]
end NLA.Statements.MF15.Eight
