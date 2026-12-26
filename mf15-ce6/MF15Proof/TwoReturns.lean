import MF15Proof.SingleReturn

/-! Bound the gain for two successive returns. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 1000000 in
lemma twinAdj {a c p w f k g l b s U H V ρ G : ℝ}
    (hp : 0 ≤ p) (_hw : 0 ≤ w) (hf : 0 ≤ f) (_hk : 0 ≤ k)
    (_hg : 0 ≤ g) (hl : 0 ≤ l) (hb : 0 ≤ b) (hs : 0 < s)
    (hu : 0 < U) (hv : 0 < V) (hr : 0 < ρ)
    (ha : s ≤ a) (hc : 0 ≤ c) (ht : b+s ≤ ρ)
    (hkl : k*l ≤ (a-s)*ρ)
    (hΔ : G ≤ (a+s)*(c+s)-p*w)
    (hD : G*ρ ≤ (a+s)*((c+s)*(b+s)-k*l)-p*(w*(b+s)-k*g)+f*(w*l-(c+s)*g))
    (hx : 0 ≤ a*(-U)+p*H+f*(-V)-s*U)
    (hy : 0 ≤ w*(-U)+c*H+k*(-V)+s*H)
    (hz : 0 ≤ g*(-U)+l*H+b*(-V)-s*V) :
    (G-s^2)*U ≤ a*(a*(-U)+p*H+f*(-V))+p*(w*(-U)+c*H+k*(-V))+f*s*V := by
  let X := a*(-U)+p*H+f*(-V)-s*U
  let Y := w*(-U)+c*H+k*(-V)+s*H
  change 0 ≤ X at hx
  change 0 ≤ Y at hy
  have hcs := add_pos_of_nonneg_of_pos hc hs
  have hbs := add_pos_of_nonneg_of_pos hb hs
  have h : G*U ≤ (a-s)*X+p*Y := by
    rcases le_total (p*k) ((c+s)*f) with h|h
    · have h1 := mul_le_mul_of_nonneg_right hΔ hu.le
      have h2 := mul_le_mul_of_nonneg_right h hv.le
      have h3 := mul_nonneg hcs.le hx
      have h4 := mul_nonneg (sub_nonneg.mpr ha) hx
      unfold X Y at *
      linarith only [h1,h2,h3,h4]
    apply le_of_mul_le_mul_left _ hr
    have h1 := mul_le_mul_of_nonneg_right hD hu.le
    have h2 := mul_le_mul_of_nonneg_right hkl hx
    have h3 := mul_le_mul_of_nonneg_right ht (mul_nonneg hp hy)
    have h4 := mul_nonneg (sub_nonneg.mpr h) hz
    have h5 := mul_nonneg (mul_pos hcs hbs).le hx
    have h6 := mul_nonneg (mul_nonneg hf hl) hy
    unfold X Y at *
    linarith only [h1,h2,h3,h4,h5,h6]
  unfold X Y at h
  linarith only [h]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

set_option maxHeartbeats 900000 in
lemma twinDet {a c p w f k g l b s R ρ E : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hf : 0 ≤ f) (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (he : 0 ≤ E) (hs : 0 < s) (hR : 0 < R)
    (hρ : 89/100*R ≤ ρ) (hc' : c ≤ ρ) (hs' : s ≤ 1/5*R)
    (hd : 89/100*R ≤ a+c-ρ)
    (hpair : ρ*(a+c-ρ) ≤ a*c-p*w-g*f-l*k-E)
    (hdet : (ρ+s)*E+monoFee R ρ s ≤ a*(c*b-k*l)-p*(w*b-k*g)+f*(w*l-c*g)) :
    let G := 1/5*R^2+E+s^2
    k*l ≤ (a-s)*ρ ∧ G ≤ (a+s)*(c+s)-p*w ∧
      G*ρ ≤ (a+s)*((c+s)*(b+s)-k*l)-p*(w*(b+s)-k*g)+f*(w*l-(c+s)*g) := by
  intro G
  have hr : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h1 := mul_le_mul_of_nonneg_left hd hr.le
  have h2 := mul_le_mul_of_nonneg_right hρ hR.le
  have h3 := mul_nonneg hg hf
  have h4 := mul_nonneg hl hk
  have h5 := mul_nonneg hp hw
  have h6 := mul_le_mul_of_nonneg_right hs' hr.le
  have h7 : ρ*(89/100*R) ≤ a*c-p*w-g*f-l*k-E := h1.trans hpair
  unfold G
  refine ⟨?_,?_,?_⟩
  · linarith only [h7,h5,h3,he,mul_le_mul_of_nonneg_left hc' ha,h6,h2,sq_nonneg R]
  · linarith only [h7,h2,h3,h4,mul_nonneg ha hs.le,mul_nonneg hc hs.le,sq_nonneg R]
  have h8 : 1/5*R^2*ρ ≤ monoFee R ρ s+s*ρ*(89/100*R)+s^2*(89/100*R) := by
    unfold monoFee
    linarith only [mul_le_mul_of_nonneg_right hρ (sq_nonneg R),
      mul_le_mul_of_nonneg_right hρ (mul_nonneg hs.le hR.le),
      mul_nonneg hR.le (sq_nonneg (s-12/100*R)),mul_nonneg hs.le (sq_nonneg R),pow_pos hR 3]
  have h9 : ρ+89/100*R ≤ a+c := by linarith only [hd,hR]
  linarith only [hdet,h8,mul_le_mul_of_nonneg_left h7 hs.le,
    mul_le_mul_of_nonneg_right h9 (sq_nonneg s),
    mul_nonneg hs.le he,mul_nonneg (mul_nonneg hs.le hb) (add_nonneg ha hc),
    mul_nonneg (sq_nonneg s) hb,pow_pos hs 3]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure Twin (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  small : W.Small R ρ q
  hs : W.s ≤ 1/5*R
  bound : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t
  cost : ∀ e L, 2 ≤ L → L ≤ 5 → e ∈ W.N 3 → e ∈ W.N (3+L) →
    (W.A^L) e e ≤ 172/1000*R^2*(89/100*R)^(L-2)
  sq : W.SquareLow R
  cycles : ∀ r j, r ∈ W.N 4 → r ∈ W.N j → 4 < j → j ≤ 8 →
    (W.A^4) r r ≤ R^4/32 ∧ (W.A^5) r r ≤ R^5/20
  five : 5 ≤ q
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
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

lemma fee : 0 ≤ monoFee R ρ W.s :=
  monoPos D.spec.pos ((D.small.high D.hu).trans (D.spec.diag u)) D.hs

lemma positive : 0 < W.detOut u v t := by
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  exact lt_of_le_of_lt (add_nonneg (mul_nonneg (add_pos hp W.hs).le
    (mul_nonneg (W.ha _ _) (W.ha _ _))) D.fee) D.bound

lemma swap : W.Twin R ρ q t v u := by
  refine ⟨D.spec,D.square,D.small,D.hs,?_,D.cost,D.sq,D.cycles,D.five,D.hq,D.hm,D.he,D.ht,D.hn,D.huv.symm,D.hv,D.hu⟩
  rw [show W.detOut v u t = W.detOut u v t by unfold detOut; ring]
  exact D.bound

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

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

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

lemma eff (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    let a := W.A u u
    let c := W.A v v
    let b := W.A t t
    let p := W.A u v
    let w := W.A v u
    let f := W.A u t
    let k := W.A v t
    let g := W.A t u
    let l := W.A t v
    let s := W.s
    let d := a+c-ρ
    let h := c-p*w/(a+s)
    let j := k-w*f/(a+s)
    let U := -W.col8 1 u
    let V := -W.col8 1 t
    let Z := -W.col8 2 v
    d ≤ h ∧ h ≤ ρ ∧ ρ*d+l*k ≤ a*h ∧
    h*((s+b)*V+g*U) ≤ l*k*V ∧ d+s+b ≤ a ∧
    (h+s)*Z ≤ s*j*V ∧ (a*c-p*w+s*c)*U ≤ p*k*V := by
  have hm' (i) := W.innerStep D.card D.ht D.hn i
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at hm'
  have hr := D.spec.pos
  refine effective (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha v u) (W.ha u v)
    (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (show 0 < -W.col8 1 u from neg_pos.mpr (W.inN.mp hu1)) D.vp
    (D.spec.diag u) (D.spec.diag v) (lt_of_lt_of_le (by positivity) D.diag) D.pair ?_ ?_ (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma iCap : W.X 2 ≤ W.s*W.col8 1 (W.v 2) := by
  change -W.col8 2 (W.v 2) ≤ _
  unfold col8
  linarith only [lev_pair W.hd W.hs 2 (W.v 2) W.j,powers_nn W.ha 2 (W.v 2) W.j]

lemma restored :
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
    (D.spec.diag u) (D.spec.diag v) D.diag D.pair D.positive ?_ ?_ ?_ ?_
    (mul_nonneg (mul_nonneg W.hs.le (W.ha _ _)) (D.earlyI 0 (by decide))) ?_
  · linarith only [h0 u]
  · linarith only [h1 u]
  · linarith only [h0 v]
  · linarith only [h1 v]
  linarith only [ht]

lemma improved :
    let i := W.v 2
    (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) +
      (W.A u u*W.A v v-W.A u v*W.A v u)*(W.s*W.A t i*W.col8 0 i) ≤
    (ρ+W.s)*(W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*W.col8 2 v) := by
  intro i
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  refine le_trans D.restored ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (W.ha _ _) (D.earlyI 1 le_rfl)))
      (W.ha _ _)) _) (add_pos hp W.hs).le

lemma pairHigh : ρ*(89/100*R) ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag hp.le,
    mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]

lemma restoreGain :
    let i := W.v 2
    (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) ≤
    (ρ+W.s)*(W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*W.col8 2 v) := by
  intro i
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hr := D.spec.pos
  exact (le_add_of_nonneg_right (mul_nonneg ((by positivity : 0 ≤ ρ*(89/100*R)).trans D.pairHigh)
    (mul_nonneg (mul_nonneg W.hs.le (W.ha t i)) (D.earlyI 0 (by decide))))).trans D.improved

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma pay :
    let d := 89/100*R
    d*(ρ+W.s)*(172/1000*R^2-W.s*d) ≤ (d-W.s)*monoFee R ρ W.s :=
  monoScalarPay D.spec.pos ((D.small.high D.hu).trans (D.spec.diag u)) W.hs

lemma margin : monoFee R ρ W.s ≤ W.detOut u v t := by
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  exact (le_add_of_nonneg_left (mul_nonneg (add_pos hp W.hs).le
    (mul_nonneg (W.ha _ _) (W.ha _ _)))).trans D.bound.le

lemma creditI :
    let i := W.v 2
    (172/1000*R^2+W.A i t*W.A t i)*(-W.col8 1 t) ≤
      W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*(W.col8 2 v-W.A v i*W.col8 1 i) := by
  intro i
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hr := D.spec.pos
  have hM : (ρ+W.s)*(172/1000*R^2-W.s*(89/100*R)) ≤ monoFee R ρ W.s := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 89/100*R)
    linarith only [D.pay,mul_nonneg W.hs.le D.fee]
  apply le_of_mul_le_mul_left _ (add_pos hp W.hs)
  unfold i
  linarith only [D.restored,mul_le_mul_of_nonneg_right D.bound.le D.vp.le,
    mul_le_mul_of_nonneg_right hM D.vp.le,
    mul_nonneg ((by positivity : 0 ≤ ρ*(89/100*R)).trans D.pairHigh)
      (mul_nonneg (mul_nonneg W.hs.le (W.ha t (W.v 2))) (D.earlyI 0 (by decide))),
    mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hp W.hs) (mul_pos W.hs D.vp)).le]

lemma credit :
    let i := W.v 2
    172/1000*R^2*(-W.col8 1 t) ≤
      W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*(W.col8 2 v-W.A v i*W.col8 1 i) := by
  intro i
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (W.ha i t) (W.ha t i))) D.vp.le).trans D.creditI

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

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
    (mul_nonneg (W.ha (W.v 2) t) (W.ha t (W.v 2))) W.hs hr hρ (D.spec.diag v) D.hs D.diag
    D.pairE D.bound.le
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

lemma nnU : 0 ≤ W.col8 3 u := by
  by_contra! hh
  have hn := D.small.back (k:=1) D.hu (W.inN.mpr hh)
  have h0 : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hn)
  exact hh.not_ge ((mul_nonneg (add_nonneg (by positivity)
    (mul_nonneg (W.ha _ _) (W.ha _ _))) h0.le).trans (D.high hn))

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma powerNegative (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    89/100*R*(172/1000*R^2)*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u := by
  have hr := D.spec.pos
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hc : W.X 2 ≤ W.A u u*W.col8 1 (W.v 2) :=
    D.iCap.trans (mul_le_mul_of_nonneg_right (D.small.under.trans (D.small.high D.hu))
      (D.earlyI 1 le_rfl))
  have hz : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp hv2)
  have hD : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u :=
    (mul_nonneg hp.le (by positivity)).trans D.pairHigh
  obtain ⟨hh,hh',hhD,_,_,hz',_⟩ := D.eff hu1 hv2
  have hj := D.diag.trans hh
  have hm : 0 < W.A u u+W.s := add_pos_of_nonneg_of_pos (W.ha _ _) W.hs
  refine monoNegative (p:=W.A u v) (k:=W.A v t-W.A v u*W.A u t/(W.A u u+W.s)) (l:=W.A t v)
    (X:=W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2))
    (W.ha u u) ((by positivity : 0 ≤ 89/100*R).trans hj) (W.ha t u) (W.ha u t) (by positivity)
    W.hs D.small.under hh' (D.small.high D.hu) D.vp hz D.positive D.margin D.pay ?_ ?_ ?_ hz' ?_
  · linarith only [hhD,mul_nonneg (W.ha t v) (W.ha v t),
      mul_le_mul_of_nonneg_right (D.small.high D.hu) W.hs.le,
      mul_le_mul_of_nonneg_left D.diag hp.le]
  · unfold detOut
    field_simp
    linarith only [mul_nonneg hD (mul_nonneg (W.ha t t) hm.le),
      mul_nonneg (mul_nonneg W.hs.le (W.ha t v)) (mul_nonneg (W.ha v u) (W.ha u t))]
  · linarith only [D.restoreGain,
      mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hp W.hs) (mul_pos W.hs D.vp)).le]
  linarith only [D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_left (D.small.second t) (W.ha u t)]

lemma powerSimple (hu : 0 ≤ W.col8 2 u) (hv : 0 ≤ W.col8 2 v) :
    89/100*R*(W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2)) ≤ W.col8 3 u := by
  have hc := D.iCap.trans (mul_le_mul_of_nonneg_right D.small.under (D.earlyI 1 le_rfl))
  have ht : 0 ≤ W.col8 2 t := (mul_pos W.hs D.vp).le.trans (D.small.second t)
  linarith only [D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_right (D.small.high D.hu) hu,
    mul_nonneg (W.ha u v) hv,mul_nonneg (W.ha u t) ht]

lemma power (hu1 : u ∈ W.N 1) :
    89/100*R*(172/1000*R^2)*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u+W.A t v*W.col8 3 v := by
  by_cases hv : v ∈ W.N 2
  · exact (D.powerNegative hu1 hv).trans (le_add_of_nonneg_right (mul_nonneg (W.ha _ _) D.swap.nnU))
  have hu := W.near hu1
  have hv' : 0 ≤ W.col8 2 v := le_of_not_gt fun hn => hv (W.inN.mpr hn)
  have hu' : 0 ≤ W.col8 2 u := le_of_not_gt fun hn => hu (W.inN.mpr hn)
  have hr := D.spec.pos
  linarith only [mul_le_mul_of_nonneg_left D.credit (by positivity : 0 ≤ 89/100*R),
    mul_le_mul_of_nonneg_left (D.powerSimple hu' hv') (W.ha t u),
    mul_le_mul_of_nonneg_left (D.swap.powerSimple hv' hu') (W.ha t v)]

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma singleOne (hu1 : u ∈ W.N 1) (j) (hj : j ≠ t) (hj' : j ≠ u) : 0 ≤ W.col8 1 j := by
  by_contra! hneg
  have hn := W.inN.mpr hneg
  have hh := W.innerEarly D.card D.ht D.hn le_rfl hn
  have h0 := W.v_in 0 (by decide)
  have hh' := W.innerEarly D.card D.ht D.hn (by decide) h0
  have htu : W.v 0 ≠ t := fun e => W.near h0 (e.symm ▸ D.hn)
  have huu : W.v 0 ≠ u := fun e => W.near h0 (e.symm ▸ hu1)
  rw [D.inner] at hh hh'
  simp only [mem_insert,mem_singleton] at hh hh'
  have he : j = W.v 0 := by grind
  exact W.near h0 (he ▸ hn)

lemma capI (hu1 : u ∈ W.N 1) :
    W.X 2 ≤ W.A (W.v 2) t*(-W.col8 1 t)+W.A (W.v 2) u*(-W.col8 1 u) := by
  let i := W.v 2
  have hh := pair_lower (fun r => W.A i r*W.col8 1 r) t u D.hut.symm
    (fun r ht hu => mul_nonneg (W.ha _ _) (D.singleOne hu1 r ht hu))
  change -W.col8 2 i ≤ W.A i t*(-W.col8 1 t)+W.A i u*(-W.col8 1 u)
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

lemma restoredT (hu1 : u ∈ W.N 1) : 172/1000*R^2*(-W.col8 1 t) ≤ W.col8 3 t+W.A t (W.v 2)*W.A (W.v 2) u*(-W.col8 1 u) := by
  let i := W.v 2
  have hk := D.keep t (fun r => W.A t r*W.col8 2 r) (fun _ => rfl)
  have he : W.X 2 = -W.col8 2 (W.v 2) := rfl
  have hc := D.capI hu1
  rw [he] at hc
  have hh : (∑ r, W.A t r * W.col8 2 r) = W.col8 3 t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  linarith only [hk,hh,D.creditI,mul_le_mul_of_nonneg_left hc (W.ha t (W.v 2)),
    mul_nonneg (W.ha t u) (mul_nonneg (W.ha u (W.v 2)) (D.earlyI 1 le_rfl)),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v (W.v 2)) (D.earlyI 1 le_rfl))]
lemma repeated {j : Fin 6} (hj : j ∈ W.suffix 2) (hne : j ≠ t) (hn : j ∈ W.N 3) :
    ∃ r, 3 < r ∧ r ≤ 8 ∧ j ∈ W.N r := by
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨hne,hj⟩)
  have ha' : a ≠ 2 := by
    rintro rfl
    exact W.near (show j ∈ W.N 2 from ea ▸ W.v_in 2 (by decide)) hn
  exact ⟨b,by omega,hb,eb ▸ W.v_in b hb⟩

lemma es : W.v 3 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)
lemma eu : W.v 3 ≠ u := fun e => D.hu (e ▸ D.es)
lemma ev : W.v 3 ≠ v := fun e => D.hv (e ▸ D.es)
lemma nn (j) (hj : j ≠ W.v 3) : 0 ≤ W.col8 3 j := by
  by_contra! hneg
  have hn := W.inN.mpr hneg
  by_cases hs : j ∈ W.suffix 2
  · rcases (W.innerFill D.card D.ht D.hn j hs).1 3 hn with ⟨_,_,e⟩|⟨e,_⟩
    · exact hj e.symm
    omega
  have he := mem_compl.mpr hs
  rw [D.outside,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact D.nnU.not_gt hneg
  exact D.swap.nnU.not_gt hneg

lemma cap (hu1 : u ∈ W.N 1) :
    W.X 3 ≤ (W.A^2) (W.v 3) t*(-W.col8 1 t)+(W.A^2) (W.v 3) u*(-W.col8 1 u) := by
  let e := W.v 3
  have hh := pair_lower (fun r => (W.A^2) e r * W.col8 1 r) t u D.hut.symm
    (fun r ht hu => mul_nonneg (powers_nn W.ha _ _ _) (D.singleOne hu1 r ht hu))
  have hs : (∑ r, (W.A^2) e r*W.col8 1 r) = W.col8 3 e := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
  change -W.col8 3 e ≤ (W.A^2) e t*(-W.col8 1 t)+(W.A^2) e u*(-W.col8 1 u)
  linarith only [hh,hs]

lemma only (k : ℕ) (hk : 3 ≤ k) (hm : k ≤ 8) (j) (hj : j ≠ W.v k) : 0 ≤ W.col8 k j := by
  rcases eq_or_lt_of_le hk with rfl|hh
  · exact D.nn _ hj
  by_contra! hneg
  have hn := W.inN.mpr hneg
  rw [D.small.only.2 k hh hm,mem_singleton] at hn
  contradiction

lemma loss (k L : ℕ) (hk : 3 ≤ k) (hm : k ≤ 8) (i) :
    -(W.A^L) i (W.v k)*W.X k ≤ W.col8 (k+L) i := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun r => (W.A^L) i r*W.col8 k r)
    (subset_univ ({W.v k} : Finset _)) (fun r _ hr => mul_nonneg (powers_nn W.ha _ _ _)
      (D.only k hk hm r (fun e => hr (mem_singleton.mpr e))))
  rw [sum_singleton] at h
  change -_*(-W.col8 k (W.v k)) ≤ _
  unfold col8 at h ⊢
  rw [← Matrix.mul_apply,← W.lev_long,show k+1+L=k+L+1 by omega] at h
  linarith only [h]

lemma payOne (k L : ℕ) (hk : 3 ≤ k) (hm : k ≤ 8) (i j) (hj : j ≠ W.v k) :
    (W.A^L) i j*W.col8 k j-(W.A^L) i (W.v k)*W.X k ≤ W.col8 (k+L) i := by
  have h := pair_lower (fun r => (W.A^L) i r*W.col8 k r) j (W.v k) hj
    (fun r _ hr => mul_nonneg (powers_nn W.ha _ _ _) (D.only k hk hm r hr))
  change _-_*(-W.col8 k (W.v k)) ≤ _
  unfold col8 at h ⊢
  rw [← Matrix.mul_apply,← W.lev_long,show k+1+L=k+L+1 by omega] at h
  linarith only [h]

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma outsideK {k : ℕ} (hk : 3 ≤ k) (hm : k ≤ 8) : 0 ≤ W.col8 k u :=
  D.only k hk hm u (fun e => D.hu (e.symm ▸ mem_image_of_mem W.v
    (mem_Icc.mpr ⟨by omega,hm⟩ : k ∈ Icc 2 8)))

lemma pushHigh {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 7) (h2 : 0 ≤ W.col8 2 u) :
    69/100*R*W.col8 n u ≤ W.col8 (n+1) u := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp : 0 ≤ W.col8 (2+m) u := by
    by_cases he : m = 0
    · subst m; exact h2
    exact D.outsideK (by omega) (by omega)
  have hh := single_le_sum (f:=fun r => W.A u r*(W.A^(3+m)) r W.j)
    (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ u)
  rw [← Matrix.mul_apply,← pow_succ'] at hh
  have h1 : W.col8 (3+m) u+W.s*W.col8 (2+m) u=(W.A^(3+m)) u W.j := by
    unfold col8
    rw [show 2+m+1=3+m by omega]
    exact lev_pair W.hd W.hs _ _ _
  have h3 : W.col8 (3+m+1) u+W.s*W.col8 (3+m) u=(W.A^(3+m+1)) u W.j :=
    lev_pair W.hd W.hs _ _ _
  have hx : 69/100*R+W.s ≤ W.A u u := by linarith only [D.hs,D.small.high D.hu]
  linarith only [hh,h3,mul_le_mul_of_nonneg_right hx (D.outsideK hn (by omega)),
    mul_le_mul_of_nonneg_left (show W.col8 (3+m) u ≤ (W.A^(3+m)) u W.j
      by linarith only [h1,mul_nonneg W.hs.le hp]) (W.ha u u)]

lemma grow (k : ℕ) (hk : k ≤ 5) (h2 : 0 ≤ W.col8 2 u) :
    (69/100*R)^k*W.col8 3 u ≤ W.col8 (3+k) u := by
  have hr := D.spec.pos
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
      (D.pushHigh (by omega) (by omega) h2)

lemma big (hu : u ∈ W.N 1) : 1/5*R^2*(-W.col8 1 u) ≤ W.col8 3 u := by
  have h : 0 ≤ -W.col8 1 u := (neg_pos.mpr (W.inN.mp hu)).le
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (W.ha _ _) (W.ha _ _))) h).trans (D.high hu)

lemma up (hu : u ∈ W.N 1) : 0 ≤ W.col8 2 u :=
  le_of_not_gt fun h => W.near hu (W.inN.mpr h)

lemma gains (hu : u ∈ W.N 1) (k : ℕ) (hk : k ≤ 5) :
    (69/100*R)^k*(89/100*R*(172/1000*R^2)*(-W.col8 1 t)) ≤
      W.A t u*W.col8 (3+k) u+W.A t v*W.col8 (3+k) v := by
  have hr := D.spec.pos
  have hn : 0 ≤ (69/100*R)^k := by positivity
  have hh := mul_le_mul_of_nonneg_left (D.grow k hk (D.up hu)) (W.ha t u)
  by_cases hv : v ∈ W.N 2
  · linarith only [hh,mul_le_mul_of_nonneg_left (D.powerNegative hu hv) hn,
      mul_nonneg (W.ha t v) (D.swap.outsideK (by omega : 3 ≤ 3+k) (by omega))]
  have h2 : 0 ≤ W.col8 2 v := le_of_not_gt fun h => hv (W.inN.mpr h)
  linarith only [hh,mul_le_mul_of_nonneg_left (D.power hu) hn,
    mul_le_mul_of_nonneg_left (D.swap.grow k hk h2) (W.ha t v)]

lemma fourthLoss : W.X 4 ≤ W.A (W.v 4) (W.v 3)*W.X 3 := by
  have hh := D.loss 3 1 le_rfl (by decide) (W.v 4)
  rw [pow_one] at hh

  change -W.col8 (3+1) (W.v 4) ≤ _
  linarith only [hh]

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma xi : W.v 4 ≠ W.v 2 := by
  intro e
  have ht := D.five
  have hn := W.inN.mp (show W.v 2 ∈ W.N 4 from e ▸ W.v_in 4 (by decide))
  exact hn.not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
    (W.inN.mp D.hiq) D.hq.ne 4 (by decide) (by omega))

lemma xs : W.v 4 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 4 ∈ Icc 2 8)

lemma repeatFour (hx : W.v 4 ≠ t) :
    ∃ L, 2 ≤ L ∧ L ≤ 4 ∧ W.v 4 ∈ W.N (4+L) := by
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨hx,D.xs⟩)
  have h2 : a ≠ 2 := by rintro rfl; exact D.xi ea.symm
  have h3 : a ≠ 3 := by
    rintro rfl
    exact W.near (show W.v 4 ∈ W.N 3 from ea ▸ W.v_in 3 (by decide)) (W.v_in 4 (by decide))
  have hn : W.v 4 ∈ W.N b := eb ▸ W.v_in b hb
  have h5 : b ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) hn
  refine ⟨b-4,by omega,by omega,?_⟩
  rwa [show 4+(b-4)=b by omega]

lemma costFour {L : ℕ} (hl : 2 ≤ L) (hm : L ≤ 4) (hn : W.v 4 ∈ W.N (4+L)) :
    (W.A^L) (W.v 4) (W.v 4) ≤ R^L/9 ∧
    (3 ≤ L → (W.A^L) (W.v 4) (W.v 4) ≤ R^L/16) ∧
    (L=4 → (W.A^L) (W.v 4) (W.v 4) ≤ R^L/32) := by
  have hr := D.spec.pos
  have h4 := W.v_in 4 (by decide)
  rcases (show L=2 ∨ L=3 ∨ L=4 from by omega) with rfl|rfl|rfl
  · refine ⟨?_,by intro h; omega,by intro h; omega⟩
    linarith only [D.sq _ _ _ (by decide) (by decide) h4 hn]
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := D.spec.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs _ _ (by decide : 3 ≤ 4)
      (by decide : 4 < 4+3) (W.inN.mp h4) (W.inN.mp hn) a b c d hab hac had hbc hbd hcd
    rw [← he] at hh
    exact ⟨by linarith only [hh,pow_pos hr 3],fun _ => by linarith only [hh],by intro h; omega⟩
  have hh := (D.cycles _ _ h4 hn (by decide) (by decide)).1
  exact ⟨by linarith only [hh,pow_pos hr 4],fun _ => by linarith only [hh,pow_pos hr 4],fun _ => hh⟩

lemma pathMul (a b c : Fin 6) (k L : ℕ) :
    (W.A^k) a b * (W.A^L) b c ≤ (W.A^(k+L)) a c := by
  rw [pow_add,Matrix.mul_apply]
  exact single_le_sum (f:=fun r => (W.A^k) a r*(W.A^L) r c)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ b)

lemma edgeRight (a b c : Fin 6) (k : ℕ) :
    (W.A^k) a b * W.A b c ≤ (W.A^(k+1)) a c := by
  simpa only [pow_one] using D.pathMul a b c k 1

lemma edgeLeft (a b c : Fin 6) (k : ℕ) :
    W.A a b * (W.A^k) b c ≤ (W.A^(k+1)) a c := by
  simpa only [pow_one,Nat.add_comm 1 k] using D.pathMul a b c 1 k

lemma returnBad {L : ℕ} (hn : W.v 4 ∈ W.N (4+L)) (j) (hj : j ≠ W.v 4) :
    (W.A^L) (W.v 4) j*W.col8 4 j < (W.A^L) (W.v 4) (W.v 4)*W.X 4 := by
  exact sub_neg.mp ((D.payOne 4 L (by decide) (by decide) _ j hj).trans_lt (W.inN.mp hn))

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma et (hu1 : u ∈ W.N 1) : W.v 3 ≠ t := by
  intro he
  have hr := D.spec.pos
  let i := W.v 2
  let x := W.v 4
  let U := -W.col8 1 u
  have hup : 0 < U := neg_pos.mpr (W.inN.mp hu1)
  have hx := W.xp 4 (by decide)
  have h3 : W.X 3 ≤ W.A t i*W.A i u*U := by
    change -W.col8 3 (W.v 3) ≤ _
    rw [he]
    unfold i U
    linarith only [D.restoredT hu1,mul_nonneg (sq_nonneg R) D.vp.le]
  have h4 : W.X 4 ≤ W.A x t*W.A t i*W.A i u*U := by
    have hh := D.fourthLoss
    rw [he] at hh
    unfold x
    linarith only [hh,mul_le_mul_of_nonneg_left h3 (W.ha (W.v 4) t)]
  have hxt : x ≠ t := by
    intro hx'
    exact W.near (W.v_in 3 (by decide))
      (show W.v 3 ∈ W.N 4 from (hx'.trans he.symm) ▸ W.v_in 4 (by decide))
  obtain ⟨L,hL,hL',hn⟩ := D.repeatFour hxt
  have hc := mul_le_mul_of_nonneg_right (D.costFour hL hL' hn).1 hx.le
  have hti : t ≠ i := D.hit.symm
  have hxi : W.A x t*W.A t i ≤ (W.A^2) x i := by
    simpa only [pow_one] using D.edgeRight x t i 1
  by_cases h2 : L = 2
  · subst L
    have hi : 1/5*R^2*W.A i u*U ≤ W.col8 4 i := by
      have hy := D.payOne 3 1 le_rfl (by decide) i u D.eu.symm
      rw [pow_one,he] at hy
      have hh := mul_le_mul_of_nonneg_left (D.high hu1) (W.ha i u)
      change W.A i u*((1/5*R^2+W.A i t*W.A t i)*U) ≤ _ at hh
      linarith only [hy,hh,mul_le_mul_of_nonneg_left h3 (W.ha i t)]
    have hy := (D.returnBad hn i D.xi.symm).trans_le hc
    change (W.A^2) x i*W.col8 4 i < _ at hy
    linarith only [hy,mul_le_mul_of_nonneg_left hi (powers_nn W.ha 2 x i),
      mul_le_mul_of_nonneg_right hxi (mul_nonneg (sq_nonneg R) (mul_nonneg (W.ha i u) hup.le)),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg R),mul_pos (pow_pos hr 2) hx]
  have hxu : W.A x t*W.A t i*W.A i u ≤ (W.A^3) x u :=
    (mul_le_mul_of_nonneg_right hxi (W.ha i u)).trans (D.edgeRight x i u 2)
  have hu : 69/100*R*(1/5*R^2*U) ≤ W.col8 4 u :=
    (mul_le_mul_of_nonneg_left (D.big hu1) (by positivity)).trans
      (D.pushHigh le_rfl (by decide) (D.up hu1))
  have hy := (D.returnBad hn u (fun h => D.hu (h.symm ▸ D.xs))).trans_le hc
  change (W.A^L) x u*W.col8 4 u < _ at hy
  rcases (show L=3 ∨ L=4 by omega) with rfl|rfl
  · linarith only [hy,mul_le_mul_of_nonneg_left hu (powers_nn W.ha 3 x u),
      mul_le_mul_of_nonneg_right hxu (mul_pos (pow_pos hr 3) hup).le,
      mul_le_mul_of_nonneg_left h4 (pow_pos hr 3).le,mul_pos (pow_pos hr 3) hx]
  have hh := (mul_le_mul_of_nonneg_left (D.small.high D.hu) (powers_nn W.ha 3 x u)).trans
    (D.edgeRight x u u 3)
  linarith only [hy,mul_le_mul_of_nonneg_left hu (powers_nn W.ha 4 x u),
    mul_le_mul_of_nonneg_right hh (mul_pos (pow_pos hr 3) hup).le,
    mul_le_mul_of_nonneg_right hxu (mul_pos (pow_pos hr 4) hup).le,
    mul_le_mul_of_nonneg_left h4 (pow_pos hr 4).le,mul_pos (pow_pos hr 4) hx]

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma bad (hu : u ∈ W.N 1) {L : ℕ} (hn : W.v 3 ∈ W.N (3+L)) :
    let e := W.v 3
    (W.A^L) e u*W.col8 3 u+(W.A^L) e v*W.col8 3 v+(W.A^L) e t*W.col8 3 t <
      (W.A^L) e e*W.X 3 := by
  intro e
  have heu : e ≠ u := D.eu
  have hev : e ≠ v := D.ev
  have het : e ≠ t := D.et hu
  have hneg : (∑ i, (W.A^L) e i * W.col8 3 i) < 0 := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 3+1+L=3+L+1 by omega]
    exact W.inN.mp hn
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun i => (W.A^L) e i * W.col8 3 i)
    (subset_univ ({e,u,v,t} : Finset _)) (fun i _ hi =>
      mul_nonneg (powers_nn W.ha _ _ _) (D.nn i (fun eq => hi (mem_insert.mpr (Or.inl eq)))))
  rw [sum_insert (by simp [heu,hev,het] : e ∉ ({u,v,t} : Finset _)),
    sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
  change _ < _*(-W.col8 3 e)
  linarith only [hh,hneg]

lemma path (k : ℕ) :
    let d := 89/100*R
    let e := W.v 3
    d^k*((W.A^2) e t*W.A t u+(W.A^2) e u*d) ≤ (W.A^(3+k)) e u := by
  intro d e
  have hr := D.spec.pos
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : d ≤ W.A u u := D.small.high D.hu
  induction k with
  | zero =>
    rw [pow_zero,one_mul,add_zero,pow_succ W.A 2,Matrix.mul_apply]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ha (powers_nn W.ha 2 e u)) _).trans
      (pair_lower (fun r => (W.A^2) e r * W.A r u) t u D.hut.symm
        (fun _ _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)))
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (3+k),Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(3+k)) e r*W.A r u)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u))
    rw [mul_comm ((W.A^(3+k)) e u) (W.A u u)]
    exact (mul_le_mul_of_nonneg_left ih hd).trans
      (mul_le_mul_of_nonneg_right ha (powers_nn W.ha _ _ _))

lemma paths (hu : u ∈ W.N 1) (k : ℕ) :
    let d := 89/100*R
    let e := W.v 3
    172/1000*R^2*d^(3+k-2)*W.X 3 ≤
      (W.A^(3+k)) e u*W.col8 3 u+(W.A^(3+k)) e v*W.col8 3 v := by
  intro d e
  have hr := D.spec.pos
  have hd : 0 ≤ d := by unfold d; positivity
  have hs := W.hs
  have hp : 172/1000*R^2*d*W.X 3 ≤
      ((W.A^2) e t*W.A t u+(W.A^2) e u*d)*W.col8 3 u+
      ((W.A^2) e t*W.A t v+(W.A^2) e v*d)*W.col8 3 v := by
    unfold d at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left (D.cap hu) (by positivity : 0 ≤ 172/1000*R^2*(89/100*R)),
      mul_le_mul_of_nonneg_left (D.power hu) (powers_nn W.ha 2 e t),
      mul_le_mul_of_nonneg_left (D.big hu) (mul_nonneg (powers_nn W.ha 2 e u) hd),
      mul_nonneg (mul_nonneg (powers_nn W.ha 2 e u) hd)
        (mul_nonneg (sq_nonneg R) (show 0 ≤ -W.col8 1 u from (neg_pos.mpr (W.inN.mp hu)).le)),
      mul_nonneg (mul_nonneg (powers_nn W.ha 2 e v) hd) D.swap.nnU]
  rw [show 3+k-2=1+k by omega,pow_add,pow_one]
  have h1 := mul_le_mul_of_nonneg_left hp (pow_nonneg hd k)
  rw [mul_add (d^k)] at h1
  refine le_trans (le_trans (le_of_eq ?_) h1) ?_
  · ring
  rw [← mul_assoc (d^k), ← mul_assoc (d^k)]
  exact add_le_add (mul_le_mul_of_nonneg_right (D.path k) D.nnU)
    (mul_le_mul_of_nonneg_right (D.swap.path k) D.swap.nnU)

lemma returnFive (hu : u ∈ W.N 1) : W.v 3 ∈ W.N 5 := by
  obtain ⟨r,hr,hm,hn⟩ := D.repeated D.es (D.et hu) (W.v_in 3 (by decide))
  have h4 : r ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hn
  let L := r-3
  have hL : 2 ≤ L := by unfold L; omega
  have hL' : L ≤ 5 := by unfold L; omega
  have hneg : W.v 3 ∈ W.N (3+L) := by rwa [show 3+L=r by unfold L; omega]
  have hc := mul_le_mul_of_nonneg_right (D.cost _ L hL hL' (W.v_in 3 (by decide)) hneg)
    (W.xp 3 (by decide)).le
  have hh := (D.bad hu hneg).trans_le hc
  by_cases he : L = 2
  · rwa [he] at hneg
  have hlow := D.paths hu (L-3)
  rw [show 3+(L-3)=L by omega] at hlow
  have ht := D.nn t (D.et hu).symm
  exact (hh.not_ge (hlow.trans (le_add_of_nonneg_right
    (mul_nonneg (powers_nn W.ha _ _ _) ht)))).elim
end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma squareFive (hu : u ∈ W.N 1) :
    (W.A^2) (W.v 3) (W.v 3) ≤ R^2/30 := by
  obtain ⟨hy,he⟩ := W.shortEntryAny D.spec le_rfl (by decide : 2 < 3)
    (W.v_in 3 (by decide)) (by decide : 3 < 5) (D.returnFive hu)
  apply le_of_mul_le_mul_right _ hy
  have hh := (D.pathMul (W.v 3) (W.v 3) W.j 2 (3-2)).trans he
  have hr := D.spec.pos
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hy.le)
  rw [show 2-2=0 from rfl,pow_zero]
  linarith only [mul_le_mul_of_nonneg_right D.hs hr.le]

lemma fifthLoss (hu : u ∈ W.N 1) :
    W.X 5 ≤ R^2/30*W.X 3 := by
  have he := D.small.inside (by decide) D.es (D.returnFive hu)
  have hh := D.loss 3 2 le_rfl (by decide) (W.v 3)
  change -W.col8 5 (W.v 5) ≤ _
  rw [← he]
  linarith only [hh,mul_le_mul_of_nonneg_right (D.squareFive hu) (W.xp 3 (by decide)).le]

lemma weight (hu : u ∈ W.N 1) :
    5/6*W.X 3 ≤ (W.A^2) (W.v 3) t*(-W.col8 1 t) := by
  have hr := D.spec.pos
  have hh := (D.payOne 3 2 le_rfl (by decide) (W.v 3) u D.eu.symm).trans_lt
    (show W.col8 (3+2) (W.v 3) < 0 from W.inN.mp (D.returnFive hu))
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  linarith only [hh,mul_le_mul_of_nonneg_right (D.squareFive hu) (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left (D.big hu) (powers_nn W.ha 2 (W.v 3) u),
    mul_le_mul_of_nonneg_left (D.cap hu) (sq_nonneg R)]

lemma payBoth (k L : ℕ) (hk : 3 ≤ k) (hm : k ≤ 8) (i) :
    (W.A^L) i u*W.col8 k u+(W.A^L) i v*W.col8 k v-(W.A^L) i (W.v k)*W.X k ≤ W.col8 (k+L) i := by
  have hs : W.v k ∈ W.suffix 2 := mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,hm⟩ : k ∈ Icc 2 8)
  have hu : u ≠ W.v k := fun e => D.hu (e.symm ▸ hs)
  have hv : v ≠ W.v k := fun e => D.hv (e.symm ▸ hs)
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun r => (W.A^L) i r*W.col8 k r)
    (subset_univ ({u,v,W.v k} : Finset _)) (fun r _ hr => mul_nonneg (powers_nn W.ha _ _ _)
      (D.only k hk hm r (fun e => hr (by simp [e]))))
  rw [sum_insert (by simp [D.huv,hu] : u ∉ ({v,W.v k} : Finset _)),sum_pair hv] at h
  change _-_*(-W.col8 k (W.v k)) ≤ _
  unfold col8 at h ⊢
  rw [← Matrix.mul_apply,← W.lev_long,show k+1+L=k+L+1 by omega] at h
  linarith only [h]

lemma fourthT (hu : u ∈ W.N 1) :
    65/1000*R^3*W.X 3 ≤ (W.A^2) (W.v 3) t*W.col8 4 t := by
  have hr := D.spec.pos
  have hx := W.xp 3 (by decide)
  have hh := D.payBoth 3 1 le_rfl (by decide) t
  rw [pow_one] at hh
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := D.spec.quart
  have hc := cube_cost W.ha W.hd W.hl W.hs _ _ le_rfl (by decide : 3 < 5)
    (W.neg 3 (by decide)) (W.inN.mp (D.returnFive hu)) a b c d hab hac had hbc hbd hcd
  rw [← he] at hc
  have ht := powers_nn W.ha 2 (W.v 3) t
  linarith only [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_left (D.power hu) ht,
    mul_le_mul_of_nonneg_left (D.weight hu) (pow_pos hr 3).le,
    mul_le_mul_of_nonneg_right (D.edgeRight (W.v 3) t (W.v 3) 2) hx.le,
    mul_le_mul_of_nonneg_right hc hx.le,mul_pos (pow_pos hr 3) hx]

lemma xt (hu : u ∈ W.N 1) : W.v 4 ≠ t := by
  intro he
  have hr := D.spec.pos
  have hx := W.xp 3 (by decide)
  have ht : W.col8 4 t < 0 := he ▸ W.neg 4 (by decide)
  exact (mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha 2 (W.v 3) t) ht.le).not_gt
    (lt_of_lt_of_le (by positivity) (D.fourthT hu))

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma returnSix (hu : u ∈ W.N 1) : W.v 4 ∈ W.N 6 := by
  have hr := D.spec.pos
  have hx := W.xp 4 (by decide)
  have ht := D.xt hu
  obtain ⟨L,hL,hL',hn⟩ := D.repeatFour ht
  have hxe := W.ha (W.v 4) (W.v 3)
  have hxt := D.edgeLeft (W.v 4) (W.v 3) t 2
  rcases (show L=2 ∨ L=3 ∨ L=4 by omega) with rfl|rfl|rfl
  · exact hn
  · have hc := (D.costFour hL hL' hn).2.1 le_rfl
    have hh := (D.returnBad hn t ht.symm).trans_le (mul_le_mul_of_nonneg_right hc hx.le)
    have ht' := D.only 4 (by decide) (by decide) t ht.symm
    exfalso
    linarith only [hh,mul_le_mul_of_nonneg_left (D.fourthT hu) hxe,
      mul_le_mul_of_nonneg_right hxt ht',
      mul_le_mul_of_nonneg_left D.fourthLoss (pow_pos hr 3).le,mul_pos (pow_pos hr 3) hx]
  have hc := (D.costFour hL hL' hn).2.2 rfl
  have hh := (D.payBoth 4 4 (by decide) (by decide) (W.v 4)).trans_lt
    (show W.col8 (4+4) (W.v 4) < 0 from W.inN.mp hn)
  have hxu := (mul_le_mul_of_nonneg_right hxt (W.ha t u)).trans
    (D.edgeRight (W.v 4) t u 3)
  have hxv := (mul_le_mul_of_nonneg_right hxt (W.ha t v)).trans
    (D.edgeRight (W.v 4) t v 3)
  exfalso
  linarith only [hh,mul_le_mul_of_nonneg_right hc hx.le,
    mul_le_mul_of_nonneg_left (D.gains hu 1 (by decide)) (mul_nonneg hxe (powers_nn W.ha 2 (W.v 3) t)),
    mul_le_mul_of_nonneg_right hxu (D.outsideK (by decide : 3 ≤ 4) (by decide)),
    mul_le_mul_of_nonneg_right hxv (D.swap.outsideK (by decide : 3 ≤ 4) (by decide)),
    mul_le_mul_of_nonneg_left (D.weight hu) (mul_nonneg hxe (pow_pos hr 4).le),
    mul_le_mul_of_nonneg_left D.fourthLoss (pow_pos hr 4).le,mul_pos (pow_pos hr 4) hx]

lemma tEnd (hu : u ∈ W.N 1) : t ∈ W.N 7 ∨ t ∈ W.N 8 := by
  have he := D.small.inside (by decide) D.es (D.returnFive hu)
  have hx := D.small.inside (by decide) D.xs (D.returnSix hu)
  obtain ⟨m,hm,hm'⟩ := mem_image.mp D.ht
  obtain ⟨ha,hb⟩ := mem_Icc.mp hm
  have h2 : m ≠ 2 := by rintro rfl; exact D.hit hm'
  have h3 : m ≠ 3 := by rintro rfl; exact D.et hu hm'
  have h4 : m ≠ 4 := by rintro rfl; exact D.xt hu hm'
  have h5 : m ≠ 5 := by rintro rfl; exact D.et hu (he.trans hm')
  have h6 : m ≠ 6 := by rintro rfl; exact D.xt hu (hx.trans hm')
  have hn : t ∈ W.N m := hm' ▸ W.v_in m hb
  rcases (show m=7 ∨ m=8 by omega) with rfl|rfl
  · exact Or.inl hn
  exact Or.inr hn

lemma lossStep {n : ℕ} (hn : 3 ≤ n) (hm : n+1 ≤ 8) :
    W.X (n+1) ≤ W.A (W.v (n+1)) (W.v n)*W.X n := by
  have hh := D.loss n 1 hn (by omega) (W.v (n+1))
  rw [pow_one] at hh
  change -W.col8 (n+1) (W.v (n+1)) ≤ _
  linarith only [hh]

lemma afterSix (hu : u ∈ W.N 1) :
    W.X 6 ≤ W.A (W.v 4) (W.v 3)*(R^2/30*W.X 3) := by
  have he := D.small.inside (by decide) D.es (D.returnFive hu)
  have hx := D.small.inside (by decide) D.xs (D.returnSix hu)
  have hh := D.lossStep (by decide : 3 ≤ 5) (by decide)
  rw [show 5+1=6 from rfl,← he,← hx] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (D.fifthLoss hu) (W.ha _ _))

end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Twin
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Twin R ρ q t u v)
include D

lemma need (hu : u ∈ W.N 1) (k : ℕ) (hk : k ≤ 4) (hn : t ∈ W.N (3+k+1)) :
    (69/100*R)^k*(89/100*R*(172/1000*R^2)*(5/6*W.X 3)) <
    (W.A^2) (W.v 3) t*W.A t (W.v (3+k))*W.X (3+k) := by
  have hr := D.spec.pos
  have hx := W.xp 3 (by decide)
  have hh := D.payBoth (3+k) 1 (by omega) (by omega) t
  rw [pow_one] at hh
  have hg := (D.gains hu k (by omega)).trans_lt
    (sub_neg.mp (hh.trans_lt (show W.col8 (3+k+1) t < 0 from W.inN.mp hn)))
  have ht : 0 < (W.A^2) (W.v 3) t :=
    pos_of_mul_pos_left ((by positivity : 0 < 5/6*W.X 3).trans_le (D.weight hu)) D.vp.le
  linarith only [mul_lt_mul_of_pos_left hg ht,
    mul_le_mul_of_nonneg_left (D.weight hu) (by positivity : 0 ≤ (69/100*R)^k*R^3)]

lemma impossible (hu : u ∈ W.N 1) : False := by
  have ht := D.returnSix hu
  have he := D.small.inside (by decide) D.xs ht
  obtain ⟨h4,h5⟩ := D.cycles _ _ (W.v_in 4 (by decide)) ht (by decide) (by decide)
  have hr := D.spec.pos
  have hx := W.xp 3 (by decide)
  let e := W.v 3
  let x := W.v 4
  let r := W.v 7
  have het := powers_nn W.ha 2 e t
  have hxe := W.ha x e
  have hb := D.afterSix hu
  change W.X 6 ≤ W.A x e*(R^2/30*W.X 3) at hb
  rcases D.tEnd hu with hn|hn
  · have hh := D.need hu 3 (by decide) hn
    rw [show 3+3=6 from rfl,← he] at hh
    have hl := D.edgeRight e t x 2
    have hc := D.edgeLeft x e x 3
    change (W.A^4) x x ≤ _ at h4
    change _ < (W.A^2) e t*W.A t x*W.X 6 at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hb (mul_nonneg het (W.ha t x)),
      mul_le_mul_of_nonneg_right hl (mul_nonneg hxe (mul_nonneg (sq_nonneg R) hx.le)),
      mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg R) hx.le),
      mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg R) hx.le),mul_pos (pow_pos hr 6) hx]
  have hh := D.need hu 4 (by decide) hn
  have hy := D.lossStep (by decide : 3 ≤ 6) (by decide)
  rw [show 6+1=7 from rfl,← he] at hy
  have hl := D.edgeRight e t r 2
  have hl' := D.edgeRight e r x 3
  have hc := D.edgeLeft x e x 4
  change (W.A^5) x x ≤ _ at h5
  change _ < (W.A^2) e t*W.A t r*W.X 7 at hh
  have hy' : W.X 7 ≤ W.A r x*(W.A x e*(R^2/30*W.X 3)) :=
    hy.trans (mul_le_mul_of_nonneg_left hb (W.ha _ _))
  linarith only [hh,mul_le_mul_of_nonneg_left hy' (mul_nonneg het (W.ha t r)),
    mul_le_mul_of_nonneg_right hl (mul_nonneg (W.ha r x) (mul_nonneg hxe (mul_nonneg (sq_nonneg R) hx.le))),
    mul_le_mul_of_nonneg_right hl' (mul_nonneg hxe (mul_nonneg (sq_nonneg R) hx.le)),
    mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg R) hx.le),
    mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg R) hx.le),mul_pos (pow_pos hr 7) hx]
end Twin
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma twinEnd {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {q : ℕ} (hq : 5 ≤ q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    False := by
  have h1 := W.monoEnd hz hu hu' hq hm he
  have hq2 : 2 < q := by omega
  obtain ⟨h,-,hj,hsq,-,-,-,-,hdet⟩ := W.duoAt hz hu hu'
  have hs := W.loopBelow hz hu hu' hq2 hm he
  obtain ⟨w,hw1,hws⟩ := W.mustMeet hq2 hm he
  let t := (univ.erase z).erase u
  have hc : t.card = 4 := by unfold t; rw [card_erase_of_mem hu]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (i) (hi : i ∈ t) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hd := hn d (by rw [ht]; simp)
  let R := W.l a+W.l b+W.l c+W.l d
  have hEq : ∑ i ∈ t, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]

  unfold t at hEq

  rw [hEq] at h hj hsq hs
  have D : W.Small R (W.l z) q := ⟨h,hq2,hm,he,by linarith only [hs,h.pos]⟩
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have hbound := W.wideDet hz hu hu' hq hm he hws hw1 hxy (mem_compl.mp hx) (mem_compl.mp hy)
  dsimp only at hbound
  rw [hEq] at hbound
  have hcy : ∀ r j, r ∈ W.N 4 → r ∈ W.N j → 4 < j → j ≤ 8 →
      (W.A^4) r r ≤ R^4/32 ∧ (W.A^5) r r ≤ R^5/20 := by
    intro r j hr hr' h4 h8
    rw [← hEq]
    exact W.fourthCycles hz hu hu' hr hr' h4 h8 (by rw [hEq];linarith only [hs])
  suffices H : W.Twin R (W.l z) q w x y by
    apply h1.not_ge
    refine card_le_one.mpr fun r hr m hm => ?_
    have only (i) (hi : i ∈ W.N 1) : i = w := by
      have hp := W.innerEarly H.card hws hw1 le_rfl hi
      rw [H.inner,mem_insert,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|e
      · exact (H.impossible hi).elim
      · exact (H.swap.impossible hi).elim
      exact e
    exact (only _ hr).trans (only _ hm).symm
  refine ⟨h,hj,D,hs.le,hbound,?_,hsq,hcy,hq,hq2,hm,he,hws,hw1,hxy,mem_compl.mp hx,mem_compl.mp hy⟩
  intro e L hL hL' he3 her
  have hr := h.pos
  rcases (show L=2 ∨ L=3 ∨ 4 ≤ L by omega) with rfl|rfl|hL4
  · have hh := hsq e 3 (3+2) le_rfl (by decide) he3 her
    rw [show 2-2=0 from rfl,pow_zero,mul_one]
    linarith only [hh,sq_nonneg R]
  · have hh := cube_cost W.ha W.hd W.hl W.hs _ _ le_rfl (by decide : 3 < 3+3) (W.inN.mp he3)
      (W.inN.mp her) a b c d hab hac had hbc hbd hcd
    change 16*(W.A^3) e e ≤ R^3 at hh
    rw [show 3-2=1 from rfl,pow_one]
    linarith only [hh,pow_pos hr 3]
  have hh := monoLoop W.ha W.hd W.hl W.hs _ _ le_rfl (by omega : 3 < 3+L) (by omega)
    (W.inN.mp he3) (W.inN.mp her) a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz
    (show W.s ≤ R/5 from by linarith only [hs])
  rw [show 3+L-3=L by omega] at hh
  refine hh.trans ?_
  change 12/100*R^L ≤ _
  rcases (show L=4 ∨ L=5 by omega) with rfl|rfl
  · rw [show 4-2=2 from rfl]
    linarith only [pow_pos hr 4]
  rw [show 5-2=3 from rfl]
  linarith only [pow_pos hr 5]

theorem returnBelowFive {q : ℕ} (hm : q ≤ 8) (he : W.v q = W.v 2) : q < 5 := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨x,hx,hx'⟩ := exists_max_image (univ.erase z) W.l (by
    rw [← card_pos]; simp)
  exact lt_of_not_ge (fun hq => W.twinEnd (fun i => hz i (mem_univ _)) hx hx' hq hm he)
end NLA.Statements.MF15.Eight
