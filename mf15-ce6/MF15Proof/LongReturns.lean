import MF15Proof.RestoredTerms

/-! Pay for a long returning path by a retained outside gain. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure Arc (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  det : W.InnerBound R ρ
  small : W.Small R ρ q
  hw : (W.A^(q-1)) (W.v 2) (W.v 2) ≤ 132/1000*R^(q-1)
  hb : W.col8 1 (W.v 2) ≤ 22/100*R*W.col8 0 (W.v 2)
  hs : W.s ≤ 65/100*R
  hl : 1/5*R ≤ W.s
  cost : ∀ e L, 2 ≤ L → L ≤ 5 → e ∈ W.N 3 → e ∈ W.N (3+L) →
    (W.A^L) e e ≤ W.s*(89/100*R)^(L-1)
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
include D

lemma card : (W.suffix 2).card = 4 := (W.twoShape (W.suffix_card D.spec le_rfl D.hq D.hm D.he)).1

lemma hut : u ≠ t := fun e => D.hu (e.symm ▸ D.ht)
lemma hvt : v ≠ t := fun e => D.hv (e.symm ▸ D.ht)
lemma hi : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
lemma hui : u ≠ W.v 2 := fun e => D.hu (e.symm ▸ D.hi)
lemma hvi : v ≠ W.v 2 := fun e => D.hv (e.symm ▸ D.hi)
lemma hit : W.v 2 ≠ t := fun e => W.near D.hn (e ▸ W.v_in 2 (by decide))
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

lemma positive : 0 < W.detOut u v t :=
  W.loopDet D.spec D.det D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv D.hw

lemma swap : W.Arc R ρ q t v u :=
  ⟨D.spec,D.square,D.det,D.small,D.hw,D.hb,D.hs,D.hl,D.cost,D.hq,D.hm,D.he,D.ht,D.hn,D.huv.symm,D.hv,D.hu⟩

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

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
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

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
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

lemma restoredT :
    W.s*(89/100*R)*(-W.col8 1 t) ≤ W.col8 3 t := by
  let i := W.v 2
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hr := D.spec.pos
  have hs := D.hs
  have hb := D.hb
  have he : (ρ+W.s)*(22/100*R) ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
    linarith only [D.pairHigh,mul_le_mul_of_nonneg_right hs hr.le,
      mul_le_mul_of_nonneg_right ((D.small.high D.hu).trans (D.spec.diag u)) hr.le,sq_nonneg R]
  have hc : (ρ+W.s)*W.A t i*W.X 2 ≤
      (W.A u u*W.A v v-W.A u v*W.A v u)*(W.s*W.A t i*W.col8 0 i) := by
    linarith only [mul_le_mul_of_nonneg_left D.iCap (mul_nonneg (add_pos hp W.hs).le (W.ha t i)),
      mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg (add_pos hp W.hs).le (W.ha t i)) W.hs.le),
      mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg W.hs.le (W.ha t i)) (D.earlyI 0 (by decide)))]
  have hh : W.A t u*W.col8 2 u+W.A t v*W.col8 2 v-W.A t i*W.X 2 ≤ W.col8 3 t := by
    have hk := D.keep t (fun r => W.A t r*W.col8 2 r) (fun _ => rfl)
    change _ - W.A t i*(-W.col8 2 i) ≤ _
    unfold col8 at hk ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hk
    linarith only [hk]
  apply le_of_mul_le_mul_left _ (add_pos hp W.hs)
  linarith only [D.improved,hc,mul_le_mul_of_nonneg_left hh (add_pos hp W.hs).le,
    mul_nonneg (add_pos hp W.hs).le (mul_nonneg (W.ha t u) (mul_nonneg (W.ha u i) (D.earlyI 1 le_rfl))),
    mul_pos D.positive D.vp,
    mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hp W.hs) (mul_pos W.hs D.vp)).le]

lemma credit :
    let i := W.v 2
    W.s*(89/100*R)*(-W.col8 1 t) ≤
      W.A t u*(W.col8 2 u-W.A u i*W.col8 1 i)+W.A t v*(W.col8 2 v-W.A v i*W.col8 1 i) := by
  intro i
  have hr : 0 < ρ := by linarith only [D.spec.rho]
  have hp := D.spec.pos
  apply le_of_mul_le_mul_left _ (add_pos hr W.hs)
  linarith only [D.restored,mul_pos D.positive D.vp,
    mul_nonneg ((by positivity : 0 ≤ ρ*(89/100*R)).trans D.pairHigh)
      (mul_nonneg (mul_nonneg W.hs.le (W.ha t i)) (D.earlyI 0 (by decide))),
    mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hr W.hs) (mul_pos W.hs D.vp)).le]

lemma gain : W.s*(89/100*R)*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
  linarith only [D.credit,
    mul_nonneg (W.ha t u) (mul_nonneg (W.ha u (W.v 2)) (D.earlyI 1 le_rfl)),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v (W.v 2)) (D.earlyI 1 le_rfl))]

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
include D

lemma restoredPay (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    let d := W.A u u+W.A v v-ρ
    W.s*d^2*(-W.col8 1 t)+W.s*d*(W.A t u*(-W.col8 1 u)) ≤
    W.A t u*(W.A u u*(W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2))+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  intro d
  obtain ⟨hh,hh',hD,hK,-,hz,-⟩ := D.eff hu1 hv2
  have hr := D.spec.pos
  have hg := D.restoreGain
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  refine spareFee (W.ha u u) (W.ha v u) (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs D.vp (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) (D.small.under.trans D.diag)
    (by linarith only [D.spec.diag v]) D.positive hg ?_ (D.small.second t)
    hh hh' hD ?_ (W.ha v t) hz
  · have hnn : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
      have hρ : 0 < ρ := by linarith only [D.spec.rho]
      linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag hρ.le,mul_pos hρ hr,
        mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
    unfold detOut
    linarith only [mul_nonneg hnn (W.ha t t)]
  have hp := (lt_of_lt_of_le (by positivity : 0 < 89/100*R) (D.diag.trans hh))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (add_nonneg W.hs.le (W.ha _ _)) D.vp.le)) hp.le).trans hK

lemma restoredU (hu1 : u ∈ W.N 1) :
    W.s*(89/100*R)*(-W.col8 1 u) ≤ W.col8 3 u := by
  have hup : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu1)
  by_cases hv2 : v ∈ W.N 2
  · have hr := D.spec.pos
    have hVp := D.vp
    have hs := W.hs
    have hX := D.small.second u
    have hgp : 0 < W.A t u := by
      refine pos_of_mul_pos_left ?_ ((mul_pos W.hs hup).le.trans hX)
      linarith only [D.gain,mul_nonpos_of_nonneg_of_nonpos (W.ha t v) (show W.col8 2 v < 0 from W.inN.mp hv2).le,
        show 0 < W.s*(89/100*R)*(-W.col8 1 t) by positivity]
    have hc : W.X 2 ≤ W.A u u*W.col8 1 (W.v 2) :=
      D.iCap.trans (mul_le_mul_of_nonneg_right (D.small.under.trans (D.small.high D.hu))
        (D.earlyI 1 le_rfl))
    apply le_of_mul_le_mul_left _ hgp
    linarith only [D.restoredPay hu1 hv2,mul_le_mul_of_nonneg_left D.keepU hgp.le,
      mul_le_mul_of_nonneg_left hc (mul_nonneg hgp.le (W.ha u (W.v 2))),
      mul_nonneg (mul_nonneg hs.le (sq_nonneg (W.A u u+W.A v v-ρ))) hVp.le,
      mul_le_mul_of_nonneg_right D.diag (mul_pos W.hs (mul_pos hgp hup)).le]
  have h2 : (W.N 2).card ≤ 1 := by
    have hi (r) (hr : r ∈ W.N 2) : r = W.v 2 := by
      by_cases h : r ∈ W.suffix 2
      · exact D.small.inside (by decide) h hr
      have he := mem_compl.mpr h
      rw [D.outside,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact (W.near hu1 hr).elim
      contradiction
    exact card_le_one.mpr fun x hx y hy => (hi _ hx).trans (hi _ hy).symm
  linarith only [D.small.loneGain h2 D.hu hu1,
    mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_pos W.hs hup).le,
    mul_nonneg (mul_nonneg (W.ha (W.v 2) u) (W.ha u (W.v 2))) hup.le]

lemma thirdU : W.s*(89/100*R)*W.debitOne u ≤ W.col8 3 u := by
  by_cases hn : u ∈ W.N 1
  · have hp : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hn)
    rw [debitOne,max_eq_right hp.le]
    exact D.restoredU hn
  have hu : 0 ≤ W.col8 1 u := le_of_not_gt fun hh => hn (W.inN.mpr hh)
  rw [debitOne,max_eq_left (neg_nonpos.mpr hu),mul_zero]
  exact le_of_not_gt fun hh => hn (D.small.back (k:=1) D.hu (W.inN.mpr hh))

lemma nnU : 0 ≤ W.col8 3 u := by
  have hr := D.spec.pos
  exact (mul_nonneg (mul_nonneg W.hs.le (by positivity)) (le_max_left _ _)).trans D.thirdU

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
include D

lemma viaNegative (hv2 : v ∈ W.N 2) :
    let d := W.A u u+W.A v v-ρ
    W.s*d^2*(-W.col8 1 t) ≤
      W.A t u*(W.A u u*(W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2))+
        W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  intro d
  have hr := D.spec.pos
  have hdp : 0 ≤ d := (by positivity : 0 ≤ 89/100*R).trans D.diag
  by_cases hu1 : u ∈ W.N 1
  · have hp : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu1)
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg W.hs.le hdp)
      (mul_nonneg (W.ha _ _) hp.le))).trans (D.restoredPay hu1 hv2)
  have hz : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp hv2)
  have hu : 0 ≤ W.col8 1 u := le_of_not_gt fun hn => hu1 (W.inN.mpr hn)
  have hg := D.restoreGain
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  have hD : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
    have hρ : 0 < ρ := by linarith only [D.spec.rho]
    exact (mul_nonneg hρ.le (by positivity)).trans D.pairHigh
  rw [← add_zero (W.s*d^2*(-W.col8 1 t)),← mul_zero (W.s*d),← mul_zero (W.A t u)]
  refine spareFee (w:=0) (W.ha u u) le_rfl (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs D.vp hz (D.small.under.trans D.diag) (by linarith only [D.spec.diag v])
    D.positive hg ?_ (D.small.second t) ?_ ?_ ?_ ?_ (W.ha v t) ?_
  · unfold detOut
    linarith only [mul_nonneg hD (W.ha t t),mul_nonneg (mul_nonneg (W.ha t v) (W.ha v u)) (W.ha u t)]
  · simp only [mul_zero,zero_div,sub_zero]
    linarith only [D.spec.diag u]
  · simpa using D.spec.diag v
  · simp only [mul_zero,zero_div,sub_zero]
    linarith only [D.pair,mul_nonneg (W.ha u v) (W.ha v u),mul_nonneg (W.ha t u) (W.ha u t)]
  · simpa only [mul_zero] using mul_nonneg (mul_nonneg (W.ha t v) (W.ha v t)) D.vp.le
  simp only [zero_mul,mul_zero,zero_div,sub_zero]
  have hh := (W.innerStep D.card D.ht D.hn v).2
  rw [D.inner,sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
  linarith only [mul_le_mul_of_nonneg_left hh W.hs.le,
    mul_le_mul_of_nonneg_left (D.small.second v) (W.ha v v),
    mul_nonneg W.hs.le (mul_nonneg (W.ha v u) hu)]

lemma powerNegative (hv2 : v ∈ W.N 2) :
    W.s*(89/100*R)^2*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u := by
  have hr := D.spec.pos
  have hc : W.X 2 ≤ W.A u u*W.col8 1 (W.v 2) :=
    D.iCap.trans (mul_le_mul_of_nonneg_right (D.small.under.trans (D.small.high D.hu))
      (D.earlyI 1 le_rfl))
  have hdiag := pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) D.diag 2
  linarith only [D.viaNegative hv2,mul_le_mul_of_nonneg_left D.keepU (W.ha t u),
    mul_le_mul_of_nonneg_left hc (mul_nonneg (W.ha t u) (W.ha u (W.v 2))),
    mul_le_mul_of_nonneg_right hdiag (mul_pos W.hs D.vp).le]

lemma powerSimple (hu : 0 ≤ W.col8 2 u) (hv : 0 ≤ W.col8 2 v) :
    89/100*R*(W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2)) ≤ W.col8 3 u := by
  have hc := D.iCap.trans (mul_le_mul_of_nonneg_right D.small.under (D.earlyI 1 le_rfl))
  have ht : 0 ≤ W.col8 2 t := (mul_pos W.hs D.vp).le.trans (D.small.second t)
  linarith only [D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_right (D.small.high D.hu) hu,
    mul_nonneg (W.ha u v) hv,mul_nonneg (W.ha u t) ht]

lemma power :
    W.s*(89/100*R)^2*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u+W.A t v*W.col8 3 v := by
  by_cases hv : v ∈ W.N 2
  · exact (D.powerNegative hv).trans (le_add_of_nonneg_right (mul_nonneg (W.ha _ _) D.swap.nnU))
  by_cases hu : u ∈ W.N 2
  · exact (D.swap.powerNegative hu).trans (le_add_of_nonneg_left (mul_nonneg (W.ha _ _) D.nnU))
  have hv' : 0 ≤ W.col8 2 v := le_of_not_gt fun hn => hv (W.inN.mpr hn)
  have hu' : 0 ≤ W.col8 2 u := le_of_not_gt fun hn => hu (W.inN.mpr hn)
  have hr := D.spec.pos
  linarith only [mul_le_mul_of_nonneg_left D.credit (by positivity : 0 ≤ 89/100*R),
    mul_le_mul_of_nonneg_left (D.powerSimple hu' hv') (W.ha t u),
    mul_le_mul_of_nonneg_left (D.swap.powerSimple hv' hu') (W.ha t v)]

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
include D

lemma nnT : 0 < W.col8 3 t :=
  lt_of_lt_of_le (mul_pos (mul_pos W.hs (by have := D.spec.pos; positivity)) D.vp) D.restoredT

lemma et : W.v 3 ≠ t := by
  intro e
  exact D.nnT.le.not_gt (W.inN.mp (e ▸ W.v_in 3 (by decide)))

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
lemma again : ∃ r, 3 < r ∧ r ≤ 8 ∧ W.v 3 ∈ W.N r :=
  D.repeated D.es D.et (W.v_in 3 (by decide))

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

lemma cap :
    let e := W.v 3
    W.X 3 ≤ (W.A^2) e u*W.debitOne u+(W.A^2) e v*W.debitOne v+(W.A^2) e t*(-W.col8 1 t) := by
  intro e
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => (W.A^2) e r * W.col8 1 r)
    (subset_univ (W.innerSet t)ᶜ) (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hn =>
        hr (W.innerEarly D.card D.ht D.hn le_rfl (W.inN.mpr hn))))
  rw [D.inner,sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
  have hs : (∑ r, (W.A^2) e r*W.col8 1 r) = W.col8 3 e := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
  change -W.col8 3 e ≤ _
  have hu : -W.col8 1 u ≤ W.debitOne u := le_max_right _ _
  have hv : -W.col8 1 v ≤ W.debitOne v := le_max_right _ _
  linarith only [hh,hs,mul_le_mul_of_nonneg_left hu (powers_nn W.ha 2 e u),
    mul_le_mul_of_nonneg_left hv (powers_nn W.ha 2 e v)]

lemma bad {L : ℕ} (hn : W.v 3 ∈ W.N (3+L)) :
    let e := W.v 3
    (W.A^L) e u*W.col8 3 u+(W.A^L) e v*W.col8 3 v+(W.A^L) e t*W.col8 3 t <
      (W.A^L) e e*W.X 3 := by
  intro e
  have heu : e ≠ u := D.eu
  have hev : e ≠ v := D.ev
  have het : e ≠ t := D.et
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

end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Arc
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Arc R ρ q t u v)
include D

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

lemma paths (k : ℕ) :
    let d := 89/100*R
    let e := W.v 3
    W.s*d^(3+k-1)*W.X 3 ≤
      (W.A^(3+k)) e u*W.col8 3 u+(W.A^(3+k)) e v*W.col8 3 v := by
  intro d e
  have hr := D.spec.pos
  have hd : 0 ≤ d := by unfold d; positivity
  have hs := W.hs
  have hp : W.s*d^2*W.X 3 ≤
      ((W.A^2) e t*W.A t u+(W.A^2) e u*d)*W.col8 3 u+
      ((W.A^2) e t*W.A t v+(W.A^2) e v*d)*W.col8 3 v := by
    unfold d at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left D.cap (mul_nonneg hs.le (sq_nonneg (89/100*R))),
      mul_le_mul_of_nonneg_left D.power (powers_nn W.ha 2 e t),
      mul_le_mul_of_nonneg_left D.thirdU (mul_nonneg (powers_nn W.ha 2 e u) hd),
      mul_le_mul_of_nonneg_left D.swap.thirdU (mul_nonneg (powers_nn W.ha 2 e v) hd)]
  rw [show 3+k-1=2+k by omega,pow_add]
  have h1 := mul_le_mul_of_nonneg_left hp (pow_nonneg hd k)
  rw [mul_add (d^k)] at h1
  refine le_trans (le_trans (le_of_eq ?_) h1) ?_
  · ring
  rw [← mul_assoc (d^k), ← mul_assoc (d^k)]
  exact add_le_add (mul_le_mul_of_nonneg_right (D.path k) D.nnU)
    (mul_le_mul_of_nonneg_right (D.swap.path k) D.swap.nnU)

lemma impossible : False := by
  obtain ⟨r,hr,hm,hn⟩ := D.again
  have h4 : r ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hn
  let L := r-3
  have hL : 2 ≤ L := by unfold L; omega
  have hL' : L ≤ 5 := by unfold L; omega
  have hneg : W.v 3 ∈ W.N (3+L) := by rwa [show 3+L=r by unfold L; omega]
  have hc := mul_le_mul_of_nonneg_right (D.cost _ L hL hL' (W.v_in 3 (by decide)) hneg)
    (W.xp 3 (by decide)).le
  have hh := (D.bad hneg).trans_le hc
  by_cases he : L = 2
  · rw [he,show 2-1=1 from rfl,pow_one] at hh
    have hr := D.spec.pos
    have hs := W.hs
    linarith only [hh,mul_le_mul_of_nonneg_left D.cap (by positivity : 0 ≤ W.s*(89/100*R)),
      mul_le_mul_of_nonneg_left D.thirdU (powers_nn W.ha 2 (W.v 3) u),
      mul_le_mul_of_nonneg_left D.swap.thirdU (powers_nn W.ha 2 (W.v 3) v),
      mul_le_mul_of_nonneg_left D.restoredT (powers_nn W.ha 2 (W.v 3) t)]
  have hlow := D.paths (L-3)
  rw [show 3+(L-3)=L by omega] at hlow
  exact hh.not_ge (hlow.trans (le_add_of_nonneg_right
    (mul_nonneg (powers_nn W.ha _ _ _) D.nnT.le)))
end Arc
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma loopBelow {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    W.s < 1/5 * ∑ i ∈ (univ.erase z).erase u, W.l i := by
  by_contra! hs
  obtain ⟨h,-,hj,hsq,-,-,-,-,hdet⟩ := W.duoAt hz hu hu'
  have hsmall := W.below hz hu hu' hq hm he
  have h3 : q ≠ 3 := by
    rintro rfl
    exact W.near (W.v_in 2 (by decide)) (show W.v 2 ∈ W.N 3 from he ▸ W.v_in 3 (by decide))
  have h4 : q ≠ 4 := by
    rintro rfl
    linarith only [W.fourBelow hz hu hu' he,hs,h.pos]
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
  rw [hEq] at h hj hsq hdet hsmall hs
  have hneg := W.neg q hm
  rw [he] at hneg

  have hw : (W.A^(q-1)) (W.v 2) (W.v 2) ≤ 132/1000*R^(q-1) :=
    loopCost W.ha W.hd W.hl W.hs _ _ le_rfl hq (by omega) (W.neg 2 (by decide))
      hneg a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  have hi : W.col8 1 (W.v 2) ≤ 22/100*R*W.col8 0 (W.v 2) := by
    have hh := (loopLocal W.ha W.hd W.hl W.hs _ _ le_rfl hq (W.neg 2 (by decide))
      hneg a b c d hab hac had hbc hbd hcd hs).1
    change 6*W.col8 1 (W.v 2) ≤ R*(132/100*W.col8 0 (W.v 2)) at hh
    linarith only [hh]
  have D : W.Small R (W.l z) q := ⟨h,hq,hm,he,by linarith only [hsmall,h.pos]⟩
  obtain ⟨w,hw1,hws⟩ := W.mustMeet hq hm he
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  refine Arc.impossible (show W.Arc R (W.l z) q w x y from
    ⟨h,hj,hdet,D,hw,hi,hsmall.le,hs,?_,hq,hm,he,hws,hw1,hxy,mem_compl.mp hx,mem_compl.mp hy⟩)
  intro e L hL hL' he3 her
  have hr := h.pos
  have hsp := W.hs
  rcases (show L=2 ∨ L=3 ∨ 4 ≤ L by omega) with rfl|rfl|hL4
  · have hh := hsq e 3 (3+2) le_rfl (by decide) he3 her
    norm_num
    linarith only [hh,mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]
  · have hh := cube_cost W.ha W.hd W.hl W.hs _ _ le_rfl (by decide : 3 < 3+3) (W.inN.mp he3)
      (W.inN.mp her) a b c d hab hac had hbc hbd hcd
    change 16*(W.A^3) e e ≤ R^3 at hh
    change _ ≤ W.s*(89/100*R)^2
    linarith only [hh,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  have hh := lastLoop W.ha W.hd W.hl W.hs _ _ le_rfl (by omega : 3 < 3+L) (by omega)
    (W.inN.mp he3) (W.inN.mp her) a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  rw [show 3+L-3=L by omega] at hh
  refine hh.trans ?_
  rw [mul_pow]
  have hconst : (6/10:ℝ) ≤ (89/100:ℝ)^(L-1) := by interval_cases L <;> norm_num
  linarith only [mul_le_mul_of_nonneg_right hconst (mul_nonneg hsp.le (pow_nonneg hr.le (L-1)))]
end NLA.Statements.MF15.Eight
