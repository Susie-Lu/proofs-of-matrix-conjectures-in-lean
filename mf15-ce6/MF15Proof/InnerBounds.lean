import MF15Proof.RefinedCosts

/-! Obtain bounds for each diagonal of the complementary pair.
Handle early visits by a suffix row using the complementary determinant. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma detScalar {R r x m T : ℝ} (hr : 89/100*R ≤ r) (hR : 0 < R) (hx : 0 ≤ x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    22/10*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 22/10*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxr hx) hR.le,
        mul_le_mul_of_nonneg_right hxr (sq_nonneg R),mul_le_mul_of_nonneg_right hr (sq_nonneg R),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hx) hR.le,mul_nonneg hx (sq_nonneg R),pow_pos hR 3]
    · rw [hm,min_eq_right h]
      have hx' := sub_nonneg.mpr h
      have hr' := sub_nonneg.mpr (h.trans hxr)
      linarith only [mul_nonneg (mul_nonneg hr' hx') hR.le,
        mul_nonneg hr' (sq_nonneg R),mul_nonneg hx' (sq_nonneg R),pow_pos hR 3]
  have hT : L ≤ T := ht
  have hq : 0 ≤ T^2+T*L+L^2-3*(r^2+x^2+m*R) := by
    linarith only [he,pow_le_pow_left₀ hL hT 2,mul_le_mul_of_nonneg_right hT hL]
  linarith only [hlow,mul_nonneg (sub_nonneg.mpr hT) hq]

variable (W : Eight)
lemma powerTrace (n : ℕ) : (W.A^n).trace = ∑ i, W.l i^n := by
  have hinv := nonsing_inv_mul W.S ((isUnit_iff_isUnit_det W.S).mp W.hd.1)
  rw [W.hd.2.2, conj_pow_aux W.S _ W.hd.1, diagonal_pow, trace_mul_comm, ← Matrix.mul_assoc,
    hinv, Matrix.one_mul, trace_diagonal]
  rfl

lemma spectralDet {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 89/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    22/10*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+82/100*R ≤ T := by linarith only [ht,hn]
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
  linarith only [hs,detScalar hr hR (W.hl u).le hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1700000 in
lemma wideLower8 {R r x c : ℝ} (hr : x ≤ r) (hR : 0 < R) (hx : R/4 ≤ x)
    (hc : 0.69*R ≤ c) :
    let T := r+x+c
    9/8*R^3-9/4*R^2*(R-c)+2/5*r*R^2 < T^3-3*T*(r^2+x^2+x*R)+2*(r^3+x^3+x^2*R) := by
  let u := r-x
  let v := x-R/4
  let w := c-0.69*R
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hx
  have hw : 0 ≤ w := sub_nonneg.mpr hc
  dsimp only
  rw [← sub_pos,show r=x+u by unfold u;ring,show x=R/4+v by unfold v;ring,
    show c=0.69*R+w by unfold w;ring]
  ring_nf
  positivity

variable (W : Eight)
lemma wideSpectralDet8 {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R c : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hu4 : R/4 ≤ W.l u) (hR : 0 < R)
    (hc : 0.69*R ≤ c) :
    let T := W.l z+W.l u+c
    9/8*R^3-9/4*R^2*(R-c)+2/5*W.l z*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  intro T
  let B := (univ.erase z).erase u
  let m := W.l u
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hs : ∑ i ∈ B, (3*T*W.l i^2-2*W.l i^3) ≤ (3*T*m-2*m^2)*R := by
    rw [← he,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl : W.l i ≤ m := hx i (mem_erase.mp hi).2
    have hd : 0 ≤ 3*T-2*(m+W.l i) := by
      unfold T
      change W.l i ≤ W.l u at hl
      unfold m
      linarith only [hz,hl,hR,W.hl u,hc]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) (W.hl i).le]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  have hg := wideLower8 hz hR hu4 hc
  unfold T m at *
  linarith only [hg,hs]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
set_option maxHeartbeats 1700000 in
lemma blockLower8 {R r x T : ℝ} (hr : x+0.64*R ≤ r) (hR : 0 < R) (hx : R/4 ≤ x)
    (ht : r+x+0.64*R ≤ T) :
    let m := min x R
    9/8*R^3 < T^3-3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  dsimp only
  let g := T-(r+x+0.64*R)
  let q := r-(x+0.64*R)
  have hg : 0 ≤ g := sub_nonneg.mpr ht
  have hq : 0 ≤ q := sub_nonneg.mpr hr
  have hT : T = r+x+0.64*R+g := by unfold g; ring
  have hr' : r = x+0.64*R+q := by unfold q; ring
  rcases le_total x R with h|h
  · let p := x-R/4
    have hp : 0 ≤ p := sub_nonneg.mpr hx
    have hb : 0 ≤ 0.75*R-p := by unfold p; linarith only [h]
    rw [min_eq_left h,← sub_pos,hT,hr',show x=p+R/4 by unfold p; ring]
    apply lt_of_lt_of_le _ (sub_le_self _ (show 0 ≤ 0.16*p*R*(0.75*R-p) by positivity))
    ring_nf
    positivity
  let p := x-R
  have hp : 0 ≤ p := sub_nonneg.mpr h
  rw [min_eq_right h,← sub_pos,hT,hr',show x=p+R by unfold p; ring]
  ring_nf
  positivity

variable (W : Eight)
lemma wingSpectralDet8 {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : W.l u+0.64*R ≤ W.l z) (hu4 : R/4 ≤ W.l u) (hR : 0 < R)
    (ht : 1-36/100*R ≤ T) :
    9/8*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+0.64*R ≤ T := by linarith only [ht,hn]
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
  linarith only [hs,show 9/8*R^3 < T^3-3*T*(W.l z^2+W.l u^2+m*R)+2*(W.l z^3+W.l u^3+m^2*R) from blockLower8 hr hR hu4 ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

variable (W : Eight)
noncomputable def triSum (B C D : Finset (Fin 6)) :=
  ∑ i ∈ B, ∑ j ∈ C, ∑ k ∈ D, W.A i j*W.A j k*W.A k i

lemma triRot (B C D : Finset (Fin 6)) : W.triSum B C D = W.triSum C D B := by
  unfold triSum
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

lemma triFull (B : Finset (Fin 6)) : W.triSum B univ univ = ∑ i ∈ B, (W.A^3) i i := by
  unfold triSum
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ',Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [sq,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun k _ => (mul_assoc _ _ _)

lemma triSplit (B C D : Finset (Fin 6)) :
    W.triSum univ C D ≤ W.triSum Bᶜ C D+W.triSum B univ univ := by
  unfold triSum
  rw [← sum_add_sum_compl B,add_comm]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ C)
      (fun j _ _ => sum_nonneg fun k _ => mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)))
  exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ D)
    fun k _ _ => mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)

lemma triCut (B : Finset (Fin 6)) :
    (W.A^3).trace ≤ W.triSum Bᶜ Bᶜ Bᶜ+3*∑ i ∈ B, (W.A^3) i i := by
  have h1 := W.triSplit B univ univ
  have h2 := W.triSplit B univ Bᶜ
  have h3 := W.triSplit B Bᶜ Bᶜ
  rw [W.triRot Bᶜ univ univ] at h1
  rw [W.triRot Bᶜ univ Bᶜ] at h2
  change ∑ i, (W.A^3) i i ≤ _
  rw [← W.triFull,← W.triFull]
  linarith only [h1,h2,h3]

lemma triSquare (u v w : Fin 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    W.A u u^2 + W.A v v^2 + W.A w w^2 +
      2*(W.A u v*W.A v u+W.A v w*W.A w v+W.A u w*W.A w u) ≤ (W.A^2).trace := by
  let B := (univ.erase w).erase u
  have hv : v ∈ B := mem_erase.mpr ⟨huv.symm,mem_erase.mpr ⟨hvw,mem_univ _⟩⟩
  have hn (r) : 0 ≤ side9 W.A B r := sum_nonneg fun i _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hm (r) : W.A r v * W.A v r ≤ side9 W.A B r :=
    single_le_sum (f:=fun i => W.A r i * W.A i r)
      (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) hv
  have hL : side9 W.A B v ≤ inside9 W.A B :=
    single_le_sum (f:=side9 W.A B) (fun i _ => hn i) hv
  have he := (pairtrace9 W.ha u w huw (B:=B) rfl).2.2.1
  linarith only [he,hm u,hm w,hm v,hL,mul_nonneg (W.ha u w) (W.ha w u)]

noncomputable def detOut (u v w : Fin 6) :=
  W.A u u*(W.A v v*W.A w w-W.A v w*W.A w v)-
  W.A u v*(W.A v u*W.A w w-W.A v w*W.A w u)+
  W.A u w*(W.A v u*W.A w v-W.A v v*W.A w u)

lemma triFormula (u v w : Fin 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    6*W.detOut u v w = (W.A u u+W.A v v+W.A w w)^3-
      3*(W.A u u+W.A v v+W.A w w)*(W.A u u^2+W.A v v^2+W.A w w^2+
        2*(W.A u v*W.A v u+W.A v w*W.A w v+W.A u w*W.A w u))+
      2*W.triSum {u,v,w} {u,v,w} {u,v,w} := by
  simp [detOut,triSum,huv,huw,hvw]
  ring

lemma fullDet {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (u v w : Fin 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (ht : 1-18/100*R ≤ W.A u u+W.A v v+W.A w w) :
    107/100*ρ*R+416/1000*R^2 ≤ W.A u u*W.A v v + (W.A u u+W.A v v)*W.A w w -
      W.A u v*W.A v u-W.A v w*W.A w v-W.A u w*W.A w u := by
  have hr := h.pos
  have hp : 0 < ρ := by linarith only [h.rho]
  have hr' : 1-ρ-R ≤ ρ := by
    obtain ⟨z,hz,hmax⟩ := h.top
    obtain ⟨i,j,k,m,hij,hik,him,hjk,hjm,hkm,hR⟩ := h.quart
    let B : Finset _ := {i,j,k,m}
    have he : (∑ n ∈ B, W.l n) = R := by
      simp [B,hij,hik,him,hjk,hjm,hkm,hR,add_assoc]
    have hs : Bᶜ.card = 2 := by
      rw [card_compl,Fintype.card_fin]
      simp [B,hij,hik,him,hjk,hjm,hkm]
    obtain ⟨r,s,hrs,hh⟩ := card_eq_two.mp hs
    have ht' := sum_add_sum_compl B W.l
    rw [hh,sum_pair hrs,he,W.norm] at ht'
    linarith only [ht',hz,hmax r,hmax s]
  have hm : 0 ≤ 1-18/100*R := by linarith only [h.small,hp,hr]
  have hs := pow_le_pow_left₀ hm ht 2
  unfold SquareBound at hj
  linarith only [hs,hj,W.triSquare u v w huv huw hvw,
    mul_le_mul_of_nonneg_left h.small hp.le,mul_le_mul_of_nonneg_right h.small hr.le,
    mul_pos hp hr,sq_nonneg R]

lemma blockSign {a c b p q f k g l s U H V : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hs : 0 < s) (hu : 0 ≤ U) (hh : 0 ≤ H) (hv : 0 < V)
    (hd : g*f+l*k < a*c-p*q)
    (ht : 0 < a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g))
    (h0 : -s*U ≤ a*U+p*H+f*(-V)) (h1 : a*U+p*H+f*(-V) ≤ 0)
    (h2 : -s*H ≤ q*U+c*H+k*(-V)) (h3 : q*U+c*H+k*(-V) ≤ 0)
    (h4 : -s*(-V) ≤ g*U+l*H+b*(-V)) : False := by
  have hd' : 0 < a*c-p*q := lt_of_le_of_lt (add_nonneg (mul_nonneg hg hf) (mul_nonneg hl hk)) hd
  have hx : p*H ≤ f*V := by linarith only [h1,mul_nonneg ha hu]
  have hy : q*U ≤ k*V := by linarith only [h3,mul_nonneg hc hh]
  have h5 : g*p*H+l*q*U ≤ (g*f+l*k)*V := by
    linarith only [mul_le_mul_of_nonneg_left hx hg,mul_le_mul_of_nonneg_left hy hl]
  linarith only [mul_pos ht hv,mul_le_mul_of_nonneg_left h4 hd'.le,
    mul_le_mul_of_nonneg_left h0 (mul_nonneg hl hq),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hg hp),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hg hc),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hl ha),
    mul_lt_mul_of_pos_left (h5.trans_lt (mul_lt_mul_of_pos_right hd hv)) hs]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def MidCost (R : ℝ) : Prop :=
  4/5*R ≤ W.s → ∀ i p q, 2 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
    (W.A^2) i i ≤ 85/1000*R^2 ∧ (W.A^3) i i ≤ 24/100*R^3

def InnerBound (R ρ : ℝ) : Prop :=
  89/100*R ≤ ρ → ∀ T : ℝ, 1-18/100*R ≤ T →
    22/10*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace

def innerHit (t : Fin 6) (m : ℕ) (i : Fin 6) : Prop :=
  (2 ≤ m ∧ m ≤ 8 ∧ W.v m = i) ∨ (m=1 ∧ i=t)

lemma innerFill {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    (i : Fin 6) (hi : i ∈ W.suffix 2) :
    (∀ m, i ∈ W.N m → W.innerHit t m i) ∧ ∃ p q, p < q ∧ W.innerHit t p i ∧ W.innerHit t q i := by
  classical
  let B := W.suffix 2
  let f := fun r => (Icc 2 8).filter (fun m => W.v m = r)
  let g := fun r => if r = t then insert 1 (f r) else f r
  have he (r) : (g r).card = (f r).card + (if r = t then 1 else 0) := by
    by_cases h : r = t
    · subst r; simp [g,card_insert_of_notMem (by simp [f] : 1 ∉ f t)]
    simp [g,h]
  have hmem (r m) : m ∈ g r ↔ W.innerHit t m r := by
    by_cases h : r = t
    · subst r; simp [g,f,innerHit,and_assoc,or_comm]
    simp [g,f,h,innerHit,and_assoc]
  have hneg (r m) (hmg : m ∈ g r) : r ∈ W.N m := by
    rcases (hmem r m).mp hmg with ⟨_,hm,rfl⟩|⟨rfl,rfl⟩
    · exact W.v_in _ hm
    exact hn
  have hle (r) : (g r).card ≤ 2 :=
    two_dips W.ha W.hd W.hl W.hs r W.j _ fun m hm => W.inN.mp (hneg r m hm)
  have hsum : ∑ r ∈ B, (g r).card = 8 := by
    have hf : 7 = ∑ r ∈ B, (f r).card := by
      have hh := card_eq_sum_card_fiberwise (s:=Icc 2 8) (f:=W.v) (t:=B)
        (fun m hm => mem_image_of_mem W.v hm)
      rw [Nat.card_Icc] at hh
      exact hh
    change t ∈ B at ht
    simp_rw [he,sum_add_distrib,← hf]
    simp [ht]
  have hi' : 1 < (g i).card := by
    change i ∈ B at hi
    have hh := sum_le_sum (s:=B.erase i) (fun r _ => hle r)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,show B.card = 4 from hc] at hh
    rw [← add_sum_erase _ _ hi] at hsum
    omega
  constructor
  · intro m hm
    rw [← hmem]
    by_contra hh
    have hu := two_dips W.ha W.hd W.hl W.hs i W.j (insert m (g i)) (by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact W.inN.mp hm
      exact W.inN.mp (hneg i k hk))
    rw [card_insert_of_notMem hh] at hu
    omega
  obtain ⟨p,q,hp,hq,hne⟩ := one_lt_card_iff.mp hi'
  rcases lt_or_gt_of_ne hne with e|e
  · exact ⟨p,q,e,(hmem i p).mp hp,(hmem i q).mp hq⟩
  exact ⟨q,p,e,(hmem i q).mp hq,(hmem i p).mp hp⟩

noncomputable def innerSet (t : Fin 6) := (W.suffix 2).erase t

lemma innerTwice {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) {i : Fin 6} (hi : i ∈ W.innerSet t) :
    ∃ p q, 2 ≤ p ∧ p < q ∧ q ≤ 8 ∧ W.v p = i ∧ W.v q = i := by
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  obtain ⟨p,q,hq,ha,hb⟩ := (W.innerFill hc ht hn i hi).2
  rcases ha with ⟨hp,_,he⟩|⟨_,e⟩
  · rcases hb with ⟨_,hm,hf⟩|⟨_,e⟩
    · exact ⟨p,q,hp,hq,hm,he,hf⟩
    contradiction
  contradiction

lemma innerMass {R ρ : ℝ} (h : W.Spectral R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    1-18/100*R ≤ ∑ i ∈ (W.innerSet t)ᶜ, W.A i i ∧ W.A t t ≤ 36/100*R := by
  have hr := h.pos
  have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
    by_contra! hh
    linarith only [h.thin 2 q le_rfl hq hm he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
  obtain ⟨hc,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hb : 2*∑ i ∈ W.innerSet t, W.A i i ≤ ∑ m ∈ Icc 2 8, W.D m := by
    rw [← sum_fiberwise_of_maps_to (s := Icc 2 8) (t := W.suffix 2) (g := W.v)
      (fun m hm => mem_image_of_mem W.v hm),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset t (W.suffix 2))
      (fun _ _ _ => sum_nonneg fun j _ => W.d_nn j))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hc ht hn hi
    have hsub : ({a,b} : Finset ℕ) ⊆ (Icc 2 8).filter (fun m => W.v m = i) :=
      insert_subset (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,ea⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩,eb⟩))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => W.d_nn j))
    rw [sum_pair hab.ne,D,D,ea,eb,two_mul]
  have hs := sum_add_sum_compl (W.innerSet t) (fun i => W.A i i)
  rw [W.tr] at hs
  exact ⟨by linarith only [hs,hb,hl], (single_le_sum (f:=fun i => W.A i i)
    (fun i _ => W.ha i i) ht).trans ((W.suffix_cost 2).trans hl.le)⟩

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma innerCube (h : W.Spectral R ρ) (hc : W.MidCost R) (hs : 4/5*R ≤ W.s)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    6*(∑ i ∈ W.innerSet t, (W.A^3) i i) ≤ 22/10*R^3 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have h2 := W.v_in 2 (by decide)
  have hi : W.v 2 ∈ W.innerSet t :=
    mem_erase.mpr ⟨fun e => W.near hn (e ▸ h2), mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)⟩
  have hx := (hc hs _ 2 q le_rfl hq hm h2 (he ▸ W.v_in q hm)).2
  have hy : (∑ i ∈ (W.innerSet t).erase (W.v 2), (W.A^3) i i) ≤
      ∑ _i ∈ (W.innerSet t).erase (W.v 2), R^3/16 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hb ht hn hi
    have ha' : a ≠ 2 := by rintro rfl; exact hne ea.symm
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hR⟩ := h.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs i W.j (p:=a) (by omega) hab
      (W.inN.mp (ea ▸ W.v_in a (by omega))) (W.inN.mp (eb ▸ W.v_in b hb))
      x y z w hxy hxz hxw hyz hyw hzw
    rw [← hR] at hh
    linarith only [hh]
  have hb' : (W.innerSet t).card = 3 := by rw [innerSet,card_erase_of_mem ht,hb]
  rw [sum_const,card_erase_of_mem hi,hb',nsmul_eq_mul] at hy
  norm_num at hy
  rw [← add_sum_erase _ _ hi]
  linarith only [hy,hx,pow_nonneg h.pos.le 3]

lemma innerDet (h : W.Spectral R ρ) (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    0 < W.detOut u v t ∧ 1-18/100*R ≤ W.A u u+W.A v v+W.A t t ∧ W.A t t ≤ 36/100*R := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  obtain ⟨hmass,hb'⟩ := W.innerMass h hq hm he ht hn
  rw [he'] at hmass
  simp [huv,hut,hvt,← add_assoc] at hmass
  rw [← sub_le_iff_le_add] at hmass
  refine ⟨?_,hmass,hb'⟩
  have hg := hd ((W.highOutside h le_rfl hq hm he hb hu).trans (h.diag u)) _ hmass
  have hl := W.triCut (W.innerSet t)
  rw [he'] at hl
  have ha := W.innerCube h hc hs hq hm he ht hn
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,ha,W.triFormula u v t huv hut hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t huv hut hvt) hp]

lemma innerEarly {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) {k : ℕ} (hk : k ≤ 1) :
    W.N k ⊆ (W.innerSet t)ᶜ := by
  intro i hi
  refine mem_compl.mpr fun he => ?_
  obtain ⟨hne,he⟩ := mem_erase.mp he
  rcases (W.innerFill hc ht hn i he).1 k hi with ⟨hl,-⟩|⟨_,eq⟩
  · omega
  contradiction

lemma innerStep {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) (i : Fin 6) :
    -W.s*W.col8 1 i ≤ ∑ j ∈ (W.innerSet t)ᶜ, W.A i j*W.col8 1 j ∧
    (∑ j ∈ (W.innerSet t)ᶜ, W.A i j*W.col8 1 j) ≤ W.col8 2 i := by
  have hsum (k : ℕ) (hk : k ≤ 1) :
      (∑ j ∈ (W.innerSet t)ᶜ, W.A i j*W.col8 k j) ≤ W.col8 (k+1) i := by
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    exact W.innerEarly hc ht hn hk (W.inN.mpr hneg)
  refine ⟨?_,hsum 1 le_rfl⟩
  refine le_trans (mul_le_mul_of_nonpos_left (hsum 0 (by decide)) (neg_nonpos.mpr W.hs.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp : -W.s*W.col8 0 j ≤ W.col8 1 j := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 j W.j,powers_nn W.ha 1 j W.j]
  linarith only [mul_le_mul_of_nonneg_left hp (W.ha i j)]

lemma innerSecond (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {v : Fin 6} (ht : v ∈ W.suffix 2) (hv1 : v ∈ W.N 1) :
    (W.N 2).card ≤ 2 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  by_contra! hcard
  have htwo : 1 < ((W.N 2).erase (W.v 2)).card := by
    rw [card_erase_of_mem (W.v_in 2 (by decide))]; omega
  obtain ⟨u,x,hu,hx,hux⟩ := one_lt_card_iff.mp htwo
  have hout (i) (hi : i ∈ (W.N 2).erase (W.v 2)) : i ∉ W.suffix 2 := by
    intro hh
    rcases (W.innerFill hb ht hv1 i hh).1 2 (mem_erase.mp hi).2 with ⟨_,_,e⟩|⟨e,_⟩
    · exact (mem_erase.mp hi).1 e.symm
    omega
  have hu' := hout u hu
  have hx' := hout x hx
  have huv : u ≠ v := fun e => hu' (e.symm ▸ ht)
  have hxv : x ≠ v := fun e => hx' (e.symm ▸ ht)
  have he' : (W.innerSet v)ᶜ = {u,x,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu',hx']
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [hux,huv,hxv]
  obtain ⟨hdet,hmass,hb'⟩ := W.innerDet h hc hd hs hq hm he ht hv1 hux hu' hx'
  have hd' := W.fullDet h hj u x v hux huv hxv hmass
  have hp := h.pos
  have hg : W.A v u*W.A u v+W.A v x*W.A x v < W.A u u*W.A x x-W.A u x*W.A x u := by
    linarith only [hd',mul_le_mul hb' (h.diag u) (W.ha u u) (by positivity),
      mul_le_mul hb' (h.diag x) (W.ha x x) (by positivity),
      mul_pos (show 0 < ρ by linarith only [h.rho]) hp,sq_nonneg R]
  replace hu := (mem_erase.mp hu).2
  replace hx := (mem_erase.mp hx).2
  have hnn (i) (hi : i ∈ W.N 2) : 0 ≤ W.col8 1 i :=
    le_of_not_gt fun h' => W.near (W.inN.mpr h') hi
  have hs (i) := W.innerStep hb ht hv1 i
  simp only [he',sum_insert (show u ∉ ({x,v} : Finset _) by simp [hux,huv]),
    sum_pair hxv] at hs
  have hneg : 0 < -W.col8 1 v := neg_pos.mpr (W.inN.mp hv1)
  refine blockSign (W.ha u u) (W.ha x x) (W.ha u x) (W.ha x u) (W.ha u v)
    (W.ha x v) (W.ha v u) (W.ha v x) W.hs (hnn u hu) (hnn x hx) hneg hg
    hdet ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (hs u).1
  · simpa [add_assoc] using (hs u).2.trans (show W.col8 2 u ≤ 0 from (W.inN.mp hu).le)
  · simpa [add_assoc] using (hs x).1
  · simpa [add_assoc] using (hs x).2.trans (show W.col8 2 x ≤ 0 from (W.inN.mp hx).le)
  simpa [add_assoc] using (hs v).1

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

variable (W : Eight) {R ρ : ℝ}

lemma innerPair (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    89/100*ρ*R+2398/10000*R^2 ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hout : (W.suffix 2)ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair huv]; decide
  have hs := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
  rw [hout,sum_pair huv,W.tr] at hs
  have hr := h.pos
  have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
    by_contra! hh
    linarith only [h.thin 2 q le_rfl hq hm he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
  have hm' : 1-36/100*R ≤ W.A u u+W.A v v := by
    linarith only [hs,(W.suffix_cost 2).trans hl.le]
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have hsq := pow_le_pow_left₀ (by linarith only [h.small,h.rho,hr] : 0 ≤ 1-36/100*R) hm' 2
  unfold SquareBound at hj
  linarith only [hsq,hj,W.triSquare u v t huv hut hvt,sq_nonneg (W.A t t),
    mul_le_mul_of_nonneg_right h.small (by linarith only [h.rho] : 0 ≤ ρ),
    mul_le_mul_of_nonneg_right h.small hr.le]
end NLA.Statements.MF15.Eight
