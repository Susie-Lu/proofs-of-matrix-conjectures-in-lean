import MF15Proof.TwoReturns

/-! Recover a negative predecessor by a four-row block calculation. -/

namespace NLA.Statements.MF15.Eight

lemma fourElim {a c p w f k U H V Y s : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hf : 0 ≤ f) (hk : 0 ≤ k)
    (hv : 0 < V) (hs : 0 < s) (ha : 0 ≤ a) (hY : 0 ≤ Y) (hpair : 0 ≤ a*c-p*w)
    (h0 : -s*U ≤ a*U+p*H-f*V)
    (h1 : w*U+c*H-k*V ≤ Y) :
    (a*c-p*w)*H ≤ a*(Y+k*V) := by
  rcases le_or_gt H 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hpair hn).trans (by positivity)
  have hh : 0 ≤ a*U+p*H := by
    rcases le_total U 0 with h|h
    · linarith only [h0,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) h,mul_nonneg hf hv.le]
    linarith only [mul_nonneg ha h,mul_nonneg hp hn.le]
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_nonneg hw hh]

lemma fourWeigh {Δ d r Z Y M V : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hΔ : r*d ≤ Δ) (hY : 0 ≤ Y) (hv : 0 ≤ V) (hm : 0 ≤ M)
    (hh : Δ*Z ≤ r*(Y+M*V)) :
    d*Z ≤ Y+M*V := by
  rcases le_or_gt Z 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.le hn).trans (by positivity)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hh,mul_le_mul_of_nonneg_right hΔ hn.le]

lemma fourWeighZ {Δ d r Z Y M V : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hΔ : r*d ≤ Δ) (hY : 0 ≤ Y) (hv : 0 ≤ V) (hm : M ≤ Δ)
    (hh : Δ*Z ≤ r*(Y+M*V)) :
    d*Z ≤ Y+d*r*V := by
  have hpos := (mul_pos hr hd).trans_le hΔ
  apply le_of_mul_le_mul_left _ hpos
  linarith only [mul_le_mul_of_nonneg_left hh hd.le,mul_le_mul_of_nonneg_right hΔ hY,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_pos hd hr).le hv)]

set_option maxHeartbeats 800000 in
lemma fourPay {R s T B A W V J Y Z L P : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40)
    (ht : R^2/4 ≤ T) (hb : 0 ≤ B) (hj : 0 < J) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hl : 0 ≤ L)
    (hA : 89/100*R*B ≤ A) (hw : 89/100*R*Y ≤ W)
    (hc : W+Z+L ≤ (B+T)*(s*J))
    (hp : A*J ≤ W+s*Y+L) (hv : 89/100*R*V ≤ 89/100*R*s*J+Y+P) (hp' : s*P ≤ L) :
    B ≤ T/30 ∧ A*J+Z ≤ R*T*J/32 ∧ s*V ≤ T*J/30 := by
  have ht0 := (by positivity : 0 < R^2/4).trans_le ht
  have hw0 := (by positivity : 0 ≤ 89/100*R*Y).trans hw
  have h0 : W+Z+L ≤ (B+T)*(R/40*J) :=
    hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' hj.le) (by positivity))
  have h1 : 35*s*Y ≤ W := by
    linarith only [hw,mul_le_mul_of_nonneg_right hs' hy,mul_nonneg hr.le hy]
  have h2 : A*J+Z ≤ (B+T)*R*J/36 := by
    linarith only [hp,h0,h1,hz,hl,mul_pos (add_pos_of_nonneg_of_pos hb ht0) (mul_pos hr hj)]
  have h3 : B ≤ T/30 := by
    apply le_of_mul_le_mul_right _ (mul_pos hr hj)
    linarith only [h2,mul_le_mul_of_nonneg_right hA hj.le,hz,mul_pos ht0 (mul_pos hr hj)]
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos hr hj).le
  refine ⟨h3,by linarith only [h2,h4,mul_pos ht0 (mul_pos hr hj)],?_⟩
  have hsq : s^2 ≤ T/400 := by
    linarith only [pow_le_pow_left₀ hs.le hs' 2,ht]
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hv hs.le,hp',h1,h0,hw0,hz,h4,
    mul_le_mul_of_nonneg_right hsq (mul_pos hr hj).le,mul_pos ht0 (mul_pos hr hj)]

lemma fourCharge {R ρ s T B A J Z V G C : ℝ}
    (hr : 0 < R) (_hs : 0 < s) (hs' : s ≤ R/40) (_hρ : 0 < ρ)
    (ht : 0 < T) (hj : 0 < J) (hb : 0 ≤ B) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (h1 : B ≤ T/30) (h2 : A*J+Z ≤ R*T*J/32)
    (h3 : 89/100*R*(G*J) ≤ 89/100*R*Z + s*(Z+89/100*R*ρ*V))
    (h4 : C ≤ A+G+2*s*B) :
    C*J ≤ R*T*J/25+ρ*s*V := by
  have h5 : 30*s*Z ≤ 89/100*R*Z := by
    linarith only [mul_le_mul_of_nonneg_right hs' hz,mul_nonneg hr.le hz]
  have h6 : G*J ≤ 31/30*Z+ρ*s*V := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h3,h5]
  linarith only [mul_le_mul_of_nonneg_right h4 hj.le,h6,h2,mul_nonneg ha hj.le,
    mul_le_mul_of_nonneg_right hs' (mul_nonneg hb hj.le),
    mul_le_mul_of_nonneg_right h1 (mul_pos hr hj).le,mul_pos (mul_pos hr ht) hj]

set_option maxHeartbeats 700000 in
lemma fourFee {R ρ s E J V C D : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40) (hρ : 89/100*R ≤ ρ)
    (he : 0 ≤ E) (hj : 0 < J) (_hv : 0 ≤ V)
    (h3 : s*V ≤ (E+R^2/4)*J/30)
    (hc : C*J ≤ R*(E+R^2/4)*J/25+ρ*s*V)
    (hd : (ρ+4/5*R)*E+(336/1000*ρ-335/10000*R)*R^2 < D+C)
    (restore : 0 < D → C*J ≤ R*(E+R^2/4)*J/25) :
    (ρ+s)*E+monoFee R ρ s < D := by
  have hp := (by positivity : 0 < 89/100*R).trans_le hρ
  have h0 : C ≤ (R/25+ρ/30)*(E+R^2/4) := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [hc,mul_le_mul_of_nonneg_left h3 hp.le]
  have h1 : (ρ+s)*((E+R^2/4)/2) ≤ D := by
    linarith only [h0,hd,mul_le_mul_of_nonneg_right hs' he,
      mul_le_mul_of_nonneg_right hs' (sq_nonneg R),mul_le_mul_of_nonneg_right hρ (sq_nonneg R),
      mul_nonneg hp.le he,mul_nonneg hr.le he,pow_pos hr 3]
  have hpos := (by positivity : 0 < (ρ+s)*((E+R^2/4)/2)).trans_le h1
  have h5 : C ≤ R*(E+R^2/4)/25 := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [restore hpos]
  unfold monoFee
  linarith only [h5,hd,mul_le_mul_of_nonneg_right hs' he,mul_nonneg hr.le he,
    pow_pos hr 3,mul_pos hs (pow_pos hr 2)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure BackFour (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  small : W.Small R ρ q
  hs : W.s ≤ R/40
  four : q = 4
  sq : W.SquareLow R
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma card : (W.suffix 2).card = 4 := (W.twoShape (W.suffix_card D.spec le_rfl D.hq D.hm D.he)).1

lemma hut : u ≠ t := fun e => D.hu (e.symm ▸ D.ht)
lemma hvt : v ≠ t := fun e => D.hv (e.symm ▸ D.ht)
lemma hi : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
lemma hui : u ≠ W.v 2 := fun e => D.hu (e.symm ▸ D.hi)
lemma hvi : v ≠ W.v 2 := fun e => D.hv (e.symm ▸ D.hi)
lemma hit : W.v 2 ≠ t := fun e => W.near D.hn (e ▸ W.v_in 2 (by decide))
lemma hiq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
lemma vp : 0 < -W.col8 1 t := neg_pos.mpr (W.inN.mp D.hn)
lemma outside : (W.suffix 2)ᶜ = {u,v} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr D.hu)
    (singleton_subset_iff.mpr (mem_compl.mpr D.hv))) ?_
  rw [card_compl,D.card,card_pair D.huv]; decide

lemma inner : (W.innerSet t)ᶜ = {u,v,t} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,innerSet,D.hu,D.hv]
  rw [card_compl,innerSet,card_erase_of_mem D.ht,D.card]
  simp [D.huv,D.hut,D.hvt]

lemma mass : 1-ρ-36/100*R ≤ W.A u u+W.A v v-ρ := by
  have hx := W.innerMass D.spec D.hq D.hm D.he D.ht D.hn
  have hx' := W.triMass D.spec D.hq D.hm D.he D.ht D.hn
  rw [D.inner] at hx'
  simp [D.huv,D.hut,D.hvt] at hx'
  linarith only [hx',hx.2]

lemma diag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
  linarith only [D.mass,D.spec.small]

lemma pair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
  let r := 1-ρ
  have hr := D.spec.pos
  have hr0 : 5*R ≤ 4*r := D.spec.small
  have hl : 0 ≤ r-36/100*R := by linarith only [hr0,hr]
  have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
    have ht' : r-36/100*R ≤ W.A u u+W.A v v-ρ := D.mass
    linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
  have hj := D.square
  unfold SquareBound at hj
  unfold r at hh
  linarith only [W.triSquare u v t D.huv D.hut D.hvt,hj,hh,sq_nonneg (W.A t t)]

lemma pairE : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t-W.A (W.v 2) t*W.A t (W.v 2) := by
  let r := 1-ρ
  have hr := D.spec.pos
  have hr0 : 5*R ≤ 4*r := D.spec.small
  have hl : 0 ≤ r-36/100*R := by linarith only [hr0,hr]
  have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
    have ht' : r-36/100*R ≤ W.A u u+W.A v v-ρ := D.mass
    linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
  have hj := D.square
  unfold SquareBound at hj
  unfold r at hh
  linarith only [W.loopSquare (W.v 2) u v t D.huv D.hut D.hui D.hvt D.hvi D.hit.symm,hj,hh,sq_nonneg (W.A (W.v 2) (W.v 2)),sq_nonneg (W.A t t)]

lemma swap : W.BackFour R ρ q t v u :=
  ⟨D.spec,D.square,D.small,D.hs,D.four,D.sq,D.hq,D.hm,D.he,D.ht,D.hn,D.huv.symm,D.hv,D.hu⟩

lemma rho : 0 < ρ := by linarith only [D.spec.rho]
lemma rhod : 89/100*R ≤ ρ := (D.small.high D.hu).trans (D.spec.diag u)
lemma delta : ρ*(89/100*R) ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
  linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag D.rho.le,
    mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
lemma dpos : 0 < 89/100*R := mul_pos (by norm_num) D.spec.pos

lemma nn (single : (W.N 2).card ≤ 1) {r : Fin 6} (hr : r ≠ W.v 2) : 0 ≤ W.col8 2 r :=
  le_of_not_gt fun h => hr (card_le_one.mp single _ (W.inN.mpr h) _ (W.v_in 2 (by decide)))

lemma low : W.A (W.v 2) (W.v 2) < W.s := by
  refine W.fresh_lt (m:=0) (W.v_in 2 (by decide)) fun hh => ?_
  exact (W.inN.mp hh).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
    (W.inN.mp D.hiq) D.hq.ne 0 (by decide) (by have := D.hq; omega))
lemma earlyI (m : ℕ) (hm : m ≤ 1) : 0 ≤ W.col8 m (W.v 2) := by
  apply le_of_not_gt
  intro hh
  rcases (W.innerFill D.card D.ht D.hn _ D.hi).1 m (W.inN.mpr hh) with ⟨e,_⟩|⟨_,e⟩
  · omega
  exact D.hit e

lemma restore (m : ℕ) (hm : m ≤ 1) (j : Fin 6) :
    W.A j (W.v 2)*W.col8 m (W.v 2) + (∑ r ∈ (W.innerSet t)ᶜ, W.A j r*W.col8 m r)
      ≤ W.col8 (m+1) j := by
  have hi : W.v 2 ∉ (W.innerSet t)ᶜ := by simp [innerSet,D.hi,D.hit]
  rw [← sum_insert hi (f:=fun r => W.A j r*W.col8 m r)]
  unfold col8
  conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hr =>
    mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => hr ?_)
  exact mem_insert.mpr (.inr (W.innerEarly D.card D.ht D.hn hm (W.inN.mpr hn)))

lemma restoreT :
    -W.s*W.col8 1 t+W.s*W.A t (W.v 2)*W.col8 0 (W.v 2) ≤
      ∑ r ∈ (W.innerSet t)ᶜ, W.A t r*W.col8 1 r := by
  have hs := mul_le_mul_of_nonpos_left (D.restore 0 (by decide) t) (neg_nonpos.mpr W.hs.le)
  calc
    _ ≤ -W.s * ∑ r ∈ (W.innerSet t)ᶜ, W.A t r*W.col8 0 r := by linarith only [hs]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hp : -W.s*W.col8 0 j ≤ W.col8 1 j := by
        unfold col8
        linarith only [lev_pair W.hd W.hs 1 j W.j,powers_nn W.ha 1 j W.j]
      linarith only [mul_le_mul_of_nonneg_left hp (W.ha t j)]

lemma iCap : W.X 2 ≤ W.s*W.col8 1 (W.v 2) := by
  change -W.col8 2 (W.v 2) ≤ _
  unfold col8
  linarith only [lev_pair W.hd W.hs 2 (W.v 2) W.j,powers_nn W.ha 2 (W.v 2) W.j]

lemma restored (hd : 0 < W.detOut u v t) :
    let i := W.v 2
    (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) +
      (W.A u u*W.A v v-W.A u v*W.A v u)*(W.s*W.A t i*W.col8 0 i) ≤
    (ρ+W.s)*(W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*(W.col8 2 v-W.A v i*W.col8 1 i)) := by
  intro i
  have h0 (j) := (W.innerStep D.card D.ht D.hn j).1
  have h1 (j) := D.restore 1 le_rfl j
  have ht := D.restoreT
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h0 h1 ht
  refine restoredBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v)
    (W.ha v u) (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t)
    W.hs D.vp D.spec.pos ((D.small.high D.hu).trans (D.spec.diag u))
    (D.spec.diag u) (D.spec.diag v) D.diag D.pair hd ?_ ?_ ?_ ?_
    (mul_nonneg (mul_nonneg W.hs.le (W.ha _ _)) (D.earlyI 0 (by decide))) ?_
  · linarith only [h0 u]
  · linarith only [h1 u]
  · linarith only [h0 v]
  · linarith only [h1 v]
  linarith only [ht]

lemma jp : 0 < W.col8 1 (W.v 2) :=
  pos_of_mul_pos_right ((W.xp 2 (by decide)).trans_le D.iCap) W.hs.le

lemma restoreI (j : Fin 6) :
    W.A j (W.v 2)*W.col8 1 (W.v 2)-W.s*W.col8 1 j ≤ W.col8 2 j := by
  linarith only [(W.innerStep D.card D.ht D.hn j).1,D.restore 1 le_rfl j]

lemma elim (single : (W.N 2).card ≤ 1) :
    (W.A u u*W.A v v-W.A u v*W.A v u)*W.col8 1 v ≤ ρ*(W.col8 2 v+W.A v t*(-W.col8 1 t)) := by
  have h0 := (W.innerStep D.card D.ht D.hn u).1
  have h1 := (W.innerStep D.card D.ht D.hn v).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h0 h1
  refine le_trans (fourElim (U:=W.col8 1 u) (W.ha u v) (W.ha v u) (W.ha u t) (W.ha v t)
    D.vp W.hs (W.ha u u) ((D.nn single) D.hvi) ((mul_pos D.rho D.dpos).le.trans D.delta)
    (by linarith only [h0]) (by linarith only [h1])) ?_
  exact mul_le_mul_of_nonneg_right (D.spec.diag u) (add_nonneg ((D.nn single) D.hvi)
    (mul_nonneg (W.ha v t) D.vp.le))

lemma weight (single : (W.N 2).card ≤ 1) (r : Fin 6) :
    let M := W.A u u*W.A v v-W.A u v*W.A v u
    M*(W.A r u*W.col8 1 u+W.A r v*W.col8 1 v) ≤
      ρ*((W.A r u*W.col8 2 u+W.A r v*W.col8 2 v)+(W.A r u*W.A u t+W.A r v*W.A v t)*(-W.col8 1 t)) := by
  intro M
  unfold M
  linarith only [mul_le_mul_of_nonneg_left (D.elim single) (W.ha r v),
    mul_le_mul_of_nonneg_left (D.swap.elim single) (W.ha r u)]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma K2low :
    let i := W.v 2
    W.A i t*(-W.col8 1 t) ≤ W.s*W.col8 1 i+W.A i u*W.col8 1 u+W.A i v*W.col8 1 v := by
  intro i
  have h1 : (∑ r ∈ W.innerSet t, W.A i r*W.col8 1 r) ≤ (W.A^2) i W.j := by
    rw [pow_two,Matrix.mul_apply]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (W.innerSet t))
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)))
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (W.ha _ _)
    have h0 : 0 ≤ W.col8 0 r := le_of_not_gt fun hh =>
      (mem_compl.mp (W.innerEarly D.card D.ht D.hn (by decide : 0 ≤ 1) (W.inN.mpr hh))) hr
    have hp := lev_pair W.hd W.hs 1 r W.j
    rw [pow_one] at hp
    unfold col8 at *
    linarith only [hp,mul_nonneg W.hs.le h0]
  have h2 : W.col8 2 i+W.s*W.col8 1 i = (W.A^2) i W.j := lev_pair W.hd W.hs 2 i W.j
  have h3 : (∑ r, W.A i r*W.col8 1 r) = W.col8 2 i := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [← sum_add_sum_compl (W.innerSet t),D.inner,
    sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),sum_pair D.hvt] at h3
  linarith only [h1,h2,h3]

lemma backSquare :
    let i := W.v 2
    (W.A^2) i i ≤ W.A i u*W.A u i+W.A i v*W.A v i+(W.A i t*W.A t i+R^2/4) := by
  intro i
  have hi : i ∈ W.innerSet t := mem_erase.mpr ⟨D.hit,D.hi⟩
  have h0 : (∑ r ∈ (W.innerSet t).erase i, W.A i r*W.A r i) ≤
      ∑ _r ∈ (W.innerSet t).erase i, R^2/9 := by
    refine sum_le_sum fun r hr => ?_
    have hk := (W.fiveRest D.spec D.sq D.card D.ht D.hn hr).1
    refine le_trans ?_ hk
    rw [pow_two,Matrix.mul_apply,mul_comm]
    exact single_le_sum (f:=fun j => W.A r j*W.A j r)
      (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ i)
  have hc : ((W.innerSet t).erase i).card = 2 := by
    rw [card_erase_of_mem hi,innerSet,card_erase_of_mem D.ht,D.card]
  rw [sum_const,hc,nsmul_eq_mul] at h0
  norm_num at h0
  rw [pow_two,Matrix.mul_apply,← sum_add_sum_compl (W.innerSet t),D.inner,
    sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),sum_pair D.hvt,
    ← add_sum_erase _ _ hi]
  have hh : W.A i i ≤ R/40 := D.low.le.trans D.hs
  linarith only [h0,pow_le_pow_left₀ (W.ha i i) hh 2,sq_nonneg R]

lemma fourKeep (single : (W.N 2).card ≤ 1) :
    let i := W.v 2
    (W.A^2) i u*W.col8 2 u+(W.A^2) i v*W.col8 2 v+(W.A^2) i t*W.col8 2 t ≤
    (W.A^2) i i*W.X 2 := by
  intro i
  have hi : W.col8 4 i < 0 := by
    have h := D.hiq
    rw [D.four] at h
    exact W.inN.mp h
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => (W.A^2) i r*W.col8 2 r)
    (subset_univ ({u,v,t,i} : Finset _)) (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) ((D.nn single) (fun e => hr (by simp [e,i]))))
  have he : (∑ r, (W.A^2) i r*W.col8 2 r) = W.col8 4 i := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
  have hui : u ≠ i := D.hui
  have hvi : v ≠ i := D.hvi
  have hit : i ≠ t := D.hit
  rw [he,sum_insert (by simp [D.huv,D.hut,hui] : u ∉ ({v,t,i} : Finset _)),
    sum_insert (by simp [D.hvt,hvi] : v ∉ ({t,i} : Finset _)),sum_pair hit.symm] at hh
  change _ ≤ (W.A^2) i i*(-W.col8 2 i)
  linarith only [hh,hi]

lemma part (j : Fin 6) :
    let i := W.v 2
    W.A i u*W.A u j+W.A i v*W.A v j+W.A i t*W.A t j ≤ (W.A^2) i j := by
  intro i
  rw [pow_two,Matrix.mul_apply,add_assoc,← sum_pair D.hvt (f:=fun r => W.A i r*W.A r j),
    ← sum_insert (f:=fun r => W.A i r*W.A r j) (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut])]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma cap (single : (W.N 2).card ≤ 1) :
    let i := W.v 2
    let B := W.A i u*W.A u i+W.A i v*W.A v i
    let F := (W.A i u*W.A u u+W.A i v*W.A v u)*W.col8 2 u+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.col8 2 v
    let Z := W.A i t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
    let L := (W.A i u*W.A u t+W.A i v*W.A v t)*W.col8 2 t
    F+Z+L ≤ (B+(W.A i t*W.A t i+R^2/4))*(W.s*W.col8 1 i) := by
  intro i B F Z L
  have hx := (D.nn single) D.hui
  have hy := (D.nn single) D.hvi
  have ht := (D.nn single) D.hit.symm
  have hk := mul_le_mul D.backSquare D.iCap (W.xp 2 (by decide)).le
    ((powers_nn W.ha 2 _ _).trans D.backSquare)
  unfold F Z L B i
  linarith only [hk,(D.fourKeep single),mul_le_mul_of_nonneg_right (D.part u) hx,
    mul_le_mul_of_nonneg_right (D.part v) hy,mul_le_mul_of_nonneg_right (D.part t) ht,
    mul_nonneg (mul_nonneg (W.ha (W.v 2) t) (W.ha t t)) ht]

lemma absorb (r : Fin 6) :
    let i := W.v 2
    (W.A r u*W.A u i+W.A r v*W.A v i+W.A r t*W.A t i)*W.col8 1 i ≤
    W.A r u*W.col8 2 u+W.A r v*W.col8 2 v+W.s*W.col8 2 r+W.A r t*W.col8 2 t := by
  intro i
  have h := (W.innerStep D.card D.ht D.hn r).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h
  unfold i
  linarith only [mul_le_mul_of_nonneg_left (D.restoreI u) (W.ha r u),
    mul_le_mul_of_nonneg_left (D.restoreI v) (W.ha r v),
    mul_le_mul_of_nonneg_left (D.restoreI t) (W.ha r t),mul_le_mul_of_nonneg_left h W.hs.le]

lemma boundV (single : (W.N 2).card ≤ 1) :
    let i := W.v 2
    89/100*R*(W.A i t*(-W.col8 1 t)) ≤ 89/100*R*W.s*W.col8 1 i+
      (W.A i u*W.col8 2 u+W.A i v*W.col8 2 v)+(W.A i u*W.A u t+W.A i v*W.A v t)*(-W.col8 1 t) := by
  intro i
  have h := fourWeigh D.dpos D.rho D.delta
    (add_nonneg (mul_nonneg (W.ha i u) ((D.nn single) D.hui)) (mul_nonneg (W.ha i v) ((D.nn single) D.hvi)))
    D.vp.le (add_nonneg (mul_nonneg (W.ha i u) (W.ha u t)) (mul_nonneg (W.ha i v) (W.ha v t)))
    ((D.weight single) i)
  unfold i at *
  linarith only [h,mul_le_mul_of_nonneg_left D.K2low D.dpos.le]

lemma boundG (single : (W.N 2).card ≤ 1) :
    let i := W.v 2
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    let Z := W.A i t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
    89/100*R*(G*W.col8 1 i) ≤ 89/100*R*Z+W.s*(Z+89/100*R*ρ*(W.A i t*(-W.col8 1 t))) := by
  intro i G Z
  have h := fourWeighZ D.dpos D.rho D.delta
    (add_nonneg (mul_nonneg (W.ha t u) ((D.nn single) D.hui)) (mul_nonneg (W.ha t v) ((D.nn single) D.hvi)))
    D.vp.le (M:=W.A t u*W.A u t+W.A t v*W.A v t)
    (by linarith only [D.pair,mul_pos D.rho (D.dpos.trans_le D.diag)]) ((D.weight single) t)
  unfold G Z i
  have hp := D.dpos
  have ha := W.ha (W.v 2) t
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha W.hs.le),
    mul_le_mul_of_nonneg_left (D.restoreI u) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t u)),
    mul_le_mul_of_nonneg_left (D.restoreI v) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t v))]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma triangle :
    let i := W.v 2
    let A := (W.A i u*W.A u u+W.A i v*W.A v u)*W.A u i+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.A v i+
      (W.A i u*W.A u t+W.A i v*W.A v t)*W.A t i
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    W.highTri i u v t ≤ A+G+2*W.s*(W.A i u*W.A u i+W.A i v*W.A v i) := by
  intro i A G
  have hui : u ≠ i := D.hui
  have hvi : v ≠ i := D.hvi
  have hit : i ≠ t := D.hit
  have hl : W.A i i ≤ W.s := D.low.le
  simp [highTri,A,G,D.huv,D.hut,hui,D.hvt,hvi,D.huv.symm,D.hut.symm,hui.symm,
    D.hvt.symm,hvi.symm,hit.symm]
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (W.ha i u) (W.ha u i)),
    mul_le_mul_of_nonneg_right hl (mul_nonneg (W.ha i v) (W.ha v i))]

set_option maxHeartbeats 1300000 in
lemma charge (single : (W.N 2).card ≤ 1) :
    let i := W.v 2
    let T := W.A i t*W.A t i+R^2/4
    let J := W.col8 1 i
    let V := W.A i t*(-W.col8 1 t)
    let C := W.highTri i u v t
    W.s*V ≤ T*J/30 ∧ C*J ≤ R*T*J/25+ρ*W.s*V ∧
      (0 < W.detOut u v t → C*J ≤ R*T*J/25) := by
  intro i T J V C
  let B := W.A i u*W.A u i+W.A i v*W.A v i
  let A := (W.A i u*W.A u u+W.A i v*W.A v u)*W.A u i+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.A v i+
      (W.A i u*W.A u t+W.A i v*W.A v t)*W.A t i
  let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
  let Z := W.A i t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
  let f := W.A i u*W.A u t+W.A i v*W.A v t
  let Y := W.A i u*W.col8 2 u+W.A i v*W.col8 2 v
  let F := (W.A i u*W.A u u+W.A i v*W.A v u)*W.col8 2 u+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.col8 2 v
  have hf := add_nonneg (mul_nonneg (W.ha i u) (W.ha u t)) (mul_nonneg (W.ha i v) (W.ha v t))
  have hu := (D.nn single) D.hui
  have hv := (D.nn single) D.hvi
  have ht := (D.nn single) D.hit.symm
  have hr := D.spec.pos
  have hj : 0 < J := D.jp
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have hy : 0 ≤ Y := add_nonneg (mul_nonneg (W.ha _ _) hu) (mul_nonneg (W.ha _ _) hv)
  have hz : 0 ≤ Z := mul_nonneg (W.ha i t) (add_nonneg (mul_nonneg (W.ha _ _) hu) (mul_nonneg (W.ha _ _) hv))
  have h1 : 89/100*R*B ≤ A := by
    unfold B A
    linarith only [mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_nonneg (W.ha i u) (W.ha u i)),
      mul_le_mul_of_nonneg_right (D.small.high D.hv) (mul_nonneg (W.ha i v) (W.ha v i)),
      mul_nonneg (mul_nonneg (W.ha i u) (W.ha u v)) (W.ha v i),
      mul_nonneg (mul_nonneg (W.ha i v) (W.ha v u)) (W.ha u i),mul_nonneg hf (W.ha t i)]
  have h2 : 89/100*R*Y ≤ F := by
    unfold Y F
    linarith only [mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_nonneg (W.ha i u) hu),
      mul_le_mul_of_nonneg_right (D.small.high D.hv) (mul_nonneg (W.ha i v) hv),
      mul_nonneg (mul_nonneg (W.ha i u) (W.ha u v)) hv,
      mul_nonneg (mul_nonneg (W.ha i v) (W.ha v u)) hu]
  have h3 : A*J ≤ F+W.s*Y+f*W.col8 2 t := by
    unfold A J F Y f i
    linarith only [mul_le_mul_of_nonneg_left (D.absorb u) (W.ha (W.v 2) u),
      mul_le_mul_of_nonneg_left (D.absorb v) (W.ha (W.v 2) v)]
  have h4 : W.s*(f*(-W.col8 1 t)) ≤ f*W.col8 2 t := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (D.small.second t) hf
  have hT : R^2/4 ≤ T := le_add_of_nonneg_left (mul_nonneg (W.ha _ _) (W.ha _ _))
  have ha := (mul_nonneg D.dpos.le hb).trans h1
  obtain ⟨hb',ha',hv'⟩ := fourPay hr W.hs D.hs hT hb hj hy hz (mul_nonneg hf ht) h1 h2
    (D.cap single) h3 (D.boundV single) h4
  have htri : C ≤ A+G+2*W.s*B := D.triangle
  refine ⟨hv',fourCharge hr W.hs D.hs D.rho ((by positivity : 0 < R^2/4).trans_le hT)
    hj hb hz ha hb' ha' (D.boundG single) htri,?_⟩
  intro hd
  have h0 : G*J ≤ Z := by
    have hΔ := ((mul_pos D.rho D.dpos).le.trans D.delta)
    have hp := add_pos D.rho W.hs
    apply le_of_mul_le_mul_left _ hp
    unfold G J Z i
    linarith only [mul_le_mul_of_nonneg_left (D.restored hd) (W.ha (W.v 2) t),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg (add_nonneg hd.le
        (mul_nonneg hp.le (mul_nonneg W.hs.le (D.dpos.le.trans D.diag)))) D.vp.le),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg hΔ (mul_nonneg
        (mul_nonneg W.hs.le (W.ha t (W.v 2))) (D.earlyI 0 (by decide))))]
  linarith only [h0,ha',mul_le_mul_of_nonneg_right htri hj.le,
    mul_le_mul_of_nonneg_right D.hs (mul_nonneg hb hj.le),
    mul_le_mul_of_nonneg_right hb' (mul_pos hr hj).le,
    mul_pos (mul_pos hr ((by positivity : 0 < R^2/4).trans_le hT)) hj]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

set_option maxHeartbeats 1000000 in
lemma trace {z x : Fin 6} (hz : ∀ j, W.l j ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ j ∈ univ.erase z, W.l j ≤ W.l x)
    (hR : ∑ j ∈ (univ.erase z).erase x, W.l j = R) (heq : W.l z = ρ) :
    let i := W.v 2
    (ρ+4/5*R)*(W.A i t*W.A t i)+(336/1000*ρ-335/10000*R)*R^2 <
      W.detOut u v t+W.highTri i u v t := by
  intro i
  have h := D.spec
  have hti : t ≠ i := D.hit.symm
  have hui : u ≠ i := D.hui
  have hvi : v ≠ i := D.hvi
  have huv := D.huv
  have hut := D.hut
  have hvt := D.hvt
  have he' := D.inner
  have hii := D.low
  have hs := D.hs
  have hq2 := D.hq
  have hm := D.hm
  have he := D.he
  have ht := D.ht
  have hn := D.hn
  have hC := W.loopCube h hq2 hm he ht hn
  obtain ⟨hmass,hb'⟩ := W.innerMass h hq2 hm he ht hn
  rw [he'] at hmass
  simp [huv,hut,hvt,← add_assoc] at hmass
  rw [← sub_le_iff_le_add] at hmass

  have he'' : ((W.innerSet t).erase i)ᶜ = {u,v,t,i} := by
    ext j
    have hh : j ∈ (W.innerSet t)ᶜ ↔ j ∈ ({u,v,t} : Finset _) := by rw [he']
    simp only [mem_compl,mem_insert,mem_singleton,mem_erase] at hh ⊢
    by_cases hji : j = i
    · simp [hji]
    simp only [ne_eq,hji,not_false_eq_true,true_and,or_false]
    exact hh
  have hg := W.monoSpectral hx (hz x) hx' hR (by rw [heq]; exact D.rhod) h.pos hmass
  rw [heq] at hg
  have hl := W.triCut ((W.innerSet t).erase i)
  rw [he''] at hl
  let T := W.A u u+W.A v v+W.A t t
  have hp : 0 ≤ T := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hx0 := W.triMass h hq2 hm he ht hn
  rw [he'] at hx0
  simp [huv,hut,hvt] at hx0
  have hh : ρ+4/5*R+W.A i i+W.A t t ≤ T := by
    unfold T i
    linarith only [hx0,hb',h.small,hii,hs,h.pos]
  have hiT : W.A i i ≤ T := by linarith only [hh,W.ha t t,h.pos,D.rho]
  have h1 := mul_le_mul_of_nonneg_left (W.loopSquare i u v t huv hut hui hvt hvi hti) hp
  have h2 := mul_le_mul_of_nonneg_right hh (mul_nonneg (W.ha i t) (W.ha t i))
  have h3 := mul_le_mul_of_nonneg_right hiT (sq_nonneg (W.A i i))
  unfold T i at h1 h2 h3
  have ht' := W.loopTrace i u v t huv hut hui hvt hvi hti
  unfold i at hl ht' ⊢
  linarith only [hg,hl,hC,W.triFormula u v t huv hut hvt,h1,h2,h3,ht',pow_nonneg (W.ha (W.v 2) (W.v 2)) 3]

lemma bound (single : (W.N 2).card ≤ 1) {z x : Fin 6} (hz : ∀ j, W.l j ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ j ∈ univ.erase z, W.l j ≤ W.l x)
    (hR : ∑ j ∈ (univ.erase z).erase x, W.l j = R) (heq : W.l z = ρ) :
    (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t := by
  obtain ⟨h1,h2,h3⟩ := (D.charge single)
  exact fourFee D.spec.pos W.hs D.hs D.rhod (mul_nonneg (W.ha _ _) (W.ha _ _)) D.jp
    (mul_nonneg (W.ha _ _) D.vp.le) h1 h2 (D.trace hz hx hx' hR heq) h3

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma fifth : W.s ≤ 1/5*R := by linarith only [D.hs,D.spec.pos]
lemma fee : 0 ≤ monoFee R ρ W.s := monoPos D.spec.pos D.rhod D.fifth

lemma keep (j : Fin 6) (f : Fin 6 → ℝ) (hf : ∀ r, f r = W.A j r*W.col8 2 r) :
    f u+f v+f (W.v 2) ≤ ∑ r, f r := by
  rw [add_assoc,← sum_pair D.hvi,← sum_insert (by simp [D.huv,D.hui] : u ∉ ({v,W.v 2} : Finset _))]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hr => ?_
  rw [hf]
  refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr ?_)
  by_cases hi : r ∈ W.suffix 2
  · simp [D.small.inside (by decide) hi (W.inN.mpr h')]
  have hh := mem_compl.mpr hi
  rw [D.outside] at hh
  simp at hh ⊢
  tauto

lemma keepU :
    let i := W.v 2
    W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t-
      W.A u i*W.X 2 ≤ W.col8 3 u := by
  intro i
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
    (subset_univ ({u,t,v,i} : Finset _)) (fun r _ hr => by
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr ?_)
      by_cases hi : r ∈ W.suffix 2
      · simp [D.small.inside (by decide) hi (W.inN.mpr h'),i]
      have he := mem_compl.mpr hi
      rw [D.outside] at he
      simp at he ⊢
      tauto)
  have hui : u ≠ i := D.hui
  have hit : i ≠ t := D.hit
  rw [sum_insert (by simp [D.hut,D.huv,hui] : u ∉ ({t,v,i} : Finset _)),
    sum_insert (by simp [D.hvt.symm,hit.symm] : t ∉ ({v,i} : Finset _)),sum_pair D.hvi] at hh
  change _ - W.A u i*(-W.col8 2 i) ≤ _
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

variable (hd : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t)
include hd

lemma positive : 0 < W.detOut u v t :=
  lt_of_le_of_lt (add_nonneg (mul_nonneg (add_pos D.rho W.hs).le
    (mul_nonneg (W.ha _ _) (W.ha _ _))) D.fee) hd

lemma creditI :
    let i := W.v 2
    (172/1000*R^2+W.A i t*W.A t i)*(-W.col8 1 t) ≤
      W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*(W.col8 2 v-W.A v i*W.col8 1 i) := by
  intro i
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hr := D.spec.pos
  have hM : (ρ+W.s)*(172/1000*R^2-W.s*(89/100*R)) ≤ monoFee R ρ W.s := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 89/100*R)
    linarith only [monoScalarPay D.spec.pos D.rhod W.hs,mul_nonneg W.hs.le D.fee]
  apply le_of_mul_le_mul_left _ (add_pos hp W.hs)
  unfold i
  linarith only [D.restored (D.positive hd),mul_le_mul_of_nonneg_right hd.le D.vp.le,
    mul_le_mul_of_nonneg_right hM D.vp.le,
    mul_nonneg ((by positivity : 0 ≤ ρ*(89/100*R)).trans D.delta)
      (mul_nonneg (mul_nonneg W.hs.le (W.ha t (W.v 2))) (D.earlyI 0 (by decide))),
    mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hp W.hs) (mul_pos W.hs D.vp)).le]

set_option maxHeartbeats 800000 in
lemma high (hn : u ∈ W.N 1) :
    (1/5*R^2+W.A (W.v 2) t*W.A t (W.v 2))*(-W.col8 1 u) ≤ W.col8 3 u := by
  have hr := D.spec.pos
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hρ := (D.small.high D.hu).trans (D.spec.diag u)
  have ha := D.small.under.trans (D.small.high D.hu)
  have hb : W.A t t+W.s ≤ ρ := by
    linarith only [(W.innerMass D.spec D.hq D.hm D.he D.ht D.hn).2,hρ,D.hs,hr]
  obtain ⟨hkl,hΔ,hD⟩ := twinDet (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u)
    (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t)
    (mul_nonneg (W.ha (W.v 2) t) (W.ha t (W.v 2))) W.hs hr hρ (D.spec.diag v) D.fifth D.diag
    D.pairE hd.le
  have h0 (j) := (W.innerStep D.card D.ht D.hn j).1
  have h1 (j) := D.restore 1 le_rfl j
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h0 h1
  have hu : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hn)
  have hh := twinAdj (H:=W.col8 1 v) (W.ha u v) (W.ha v u) (W.ha u t) (W.ha v t)
    (W.ha t u) (W.ha t v) (W.ha t t) W.hs hu D.vp hp ha (W.ha v v) hb hkl hΔ hD
    (by linarith only [h0 u]) (by linarith only [h0 v]) (by linarith only [h0 t])
  have hc := D.iCap.trans (mul_le_mul_of_nonneg_right ha (D.earlyI 1 le_rfl))
  linarith only [hh,D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_left (D.small.second t) (W.ha u t),
    mul_le_mul_of_nonneg_left (h1 u) (W.ha u u),mul_le_mul_of_nonneg_left (h1 v) (W.ha u v),
    mul_nonneg (W.ha u v) (mul_nonneg (W.ha v (W.v 2)) (D.earlyI 1 le_rfl))]

lemma highMax :
    let i := W.v 2
    (172/1000*R^2+W.A i t*W.A t i)*max 0 (-W.col8 1 u) ≤ W.col8 3 u := by
  intro i
  by_cases h : u ∈ W.N 1
  · have hu : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp h)
    rw [max_eq_right hu.le]
    unfold i
    linarith only [D.high hd h,mul_pos (pow_pos D.spec.pos 2) hu]
  have hu : 0 ≤ W.col8 1 u := le_of_not_gt (fun h' => h (W.inN.mpr h'))
  rw [max_eq_left (neg_nonpos.mpr hu),mul_zero]
  exact le_of_not_gt fun hh => h (D.small.back (k:=1) D.hu (W.inN.mpr hh))

lemma gainT :
    let i := W.v 2
    (172/1000*R^2+W.A i t*W.A t i)*(-W.col8 1 t) ≤
      W.col8 3 t+W.A t i*W.X 2 := by
  intro i
  have hk := D.keep t (fun r => W.A t r*W.col8 2 r) (fun _ => rfl)
  have hh : (∑ r, W.A t r * W.col8 2 r) = W.col8 3 t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  change _ ≤ W.col8 3 t+W.A t i*(-W.col8 2 i)
  unfold i
  linarith only [hk,hh,D.creditI hd,
    mul_nonneg (W.ha t u) (mul_nonneg (W.ha u (W.v 2)) D.jp.le),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v (W.v 2)) D.jp.le)]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma loss (single : (W.N 2).card ≤ 1) :
    let i := W.v 2;
    -(R^2/9*W.X 2) ≤ ∑ r ∈ W.innerSet t, W.A i r*W.col8 3 r := by
  intro i
  let e := W.v 3
  have nn (r) (hr : r ∈ W.innerSet t) (hne : r ≠ e) : 0 ≤ W.A i r*W.col8 3 r :=
    mul_nonneg (W.ha _ _) (le_of_not_gt fun hh => hne
      (D.small.inside (by decide) (mem_erase.mp hr).2 (W.inN.mpr hh)))
  have hp := W.xp 2 (by decide)
  by_cases he : e ∈ W.innerSet t
  · have hei : e ≠ i := fun h => W.near (W.v_in 2 (by decide))
      (show i ∈ W.N 3 from h ▸ (show e ∈ W.N 3 from W.v_in 3 (by decide)))
    have hee := (W.fiveRest D.spec D.sq D.card D.ht D.hn (mem_erase.mpr ⟨hei,he⟩)).1
    have hsq : W.A i e*W.A e i ≤ R^2/9 := by
      refine le_trans ?_ hee
      rw [pow_two,Matrix.mul_apply,mul_comm]
      exact single_le_sum (f:=fun r => W.A e r*W.A r e)
        (fun r _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ i)
    have h3 : W.A e i*W.col8 2 i ≤ W.col8 3 e := by
      have hy := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A e r*W.col8 2 r)
        (subset_univ ({i} : Finset _)) (fun r _ hr => mul_nonneg (W.ha _ _)
          ((D.nn single) (by simpa only [mem_singleton] using hr)))
      rw [sum_singleton] at hy
      unfold col8 at hy ⊢
      rwa [← Matrix.mul_apply,← lev_next W.hd] at hy
    rw [← add_sum_erase _ _ he]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun r hr =>
      nn r (mem_erase.mp hr).2 (mem_erase.mp hr).1)
    have heq : W.X 2 = -W.col8 2 i := rfl
    linarith only [mul_le_mul_of_nonneg_left h3 (W.ha i e),mul_le_mul_of_nonneg_right hsq hp.le,
      congrArg (fun x => W.A i e*W.A e i*x) heq]
  refine le_trans (neg_nonpos.mpr (by positivity)) (sum_nonneg fun r hr =>
    nn r hr (fun h => he (h ▸ hr)))

lemma impossible (single : (W.N 2).card ≤ 1) (hd : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t) :
    False := by
  let i := W.v 2
  let U := max 0 (-W.col8 1 u)
  let H := max 0 (-W.col8 1 v)
  let P := 172/1000*R^2+W.A i t*W.A t i
  have hP : 0 ≤ P := add_nonneg (by positivity) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h2 := (W.innerStep D.card D.ht D.hn i).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h2
  have hI : W.X 2 ≤ W.A i u*U+W.A i v*H+W.A i t*(-W.col8 1 t) := by
    change -W.col8 2 i ≤ _
    unfold U H
    linarith only [h2,mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 u)) (W.ha i u),
      mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 v)) (W.ha i v)]
  have h4 : (∑ r, W.A i r*W.col8 3 r) < 0 := by
    have hh := D.hiq
    rw [D.four] at hh
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
    exact W.inN.mp hh
  rw [← sum_add_sum_compl (W.innerSet t),D.inner,
    sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),sum_pair D.hvt] at h4
  have hd' : (ρ+W.s)*(W.A i t*W.A t i)+monoFee R ρ W.s < W.detOut v u t := by
    rw [show W.detOut v u t = W.detOut u v t by unfold detOut; ring]
    exact hd
  have hh := mul_le_mul_of_nonneg_left hI hP
  unfold P U H i at hh
  unfold i at h4
  linarith only [hh,h4,(D.loss single),
    mul_le_mul_of_nonneg_left (D.highMax hd) (W.ha (W.v 2) u),
    mul_le_mul_of_nonneg_left (D.swap.highMax hd') (W.ha (W.v 2) v),
    mul_le_mul_of_nonneg_left (D.gainT hd) (W.ha (W.v 2) t),
    mul_pos (pow_pos D.spec.pos 2) (W.xp 2 (by decide))]
end BackFour

theorem returnFourExtra (W : Eight) (he : W.v 4 = W.v 2) : 1 < (W.N 2).card := by
  by_contra! hn
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ _)
  obtain ⟨x,hx,hx'⟩ := exists_max_image (univ.erase z) W.l (by rw [← card_pos]; simp)
  let R := ∑ j ∈ (univ.erase z).erase x, W.l j
  obtain ⟨h,-,hj,hsq,-⟩ := W.duoAt hz hx hx'
  have hs : W.s ≤ R/40 := by unfold R; linarith only [W.fourBelow hz hx hx' he]
  have D : W.Small R (W.l z) 4 := ⟨h,by decide,by decide,he,by linarith only [hs,h.pos]⟩
  obtain ⟨t,ht,hs'⟩ := W.mustMeet (by decide : 2 < 4) (by decide) he
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have B : W.BackFour R (W.l z) 4 t u v :=
    ⟨h,hj,D,hs,rfl,hsq,by decide,by decide,he,hs',ht,huv,mem_compl.mp hu,mem_compl.mp hv⟩
  exact B.impossible hn (B.bound hn hz hx hx' rfl rfl)
end NLA.Statements.MF15.Eight
