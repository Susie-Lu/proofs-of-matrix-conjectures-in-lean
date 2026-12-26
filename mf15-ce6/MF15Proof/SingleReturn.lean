import MF15Proof.ShiftedRecovery

/-! Restrict a single early return with the determinant and column estimates. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure Mono (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  small : W.Small R ρ q
  single : ∀ j ∈ W.N 1, j = t
  hs : W.s ≤ 1/5*R
  bound : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t
  cost : ∀ e L, 2 ≤ L → L ≤ 5 → e ∈ W.N 3 → e ∈ W.N (3+L) →
    (W.A^L) e e ≤ 172/1000*R^2*(89/100*R)^(L-2)
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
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

lemma fee : 0 ≤ monoFee R ρ W.s :=
  monoPos D.spec.pos ((D.small.high D.hu).trans (D.spec.diag u)) D.hs

lemma positive : 0 < W.detOut u v t := by
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  exact lt_of_le_of_lt (add_nonneg (mul_nonneg (add_pos hp W.hs).le
    (mul_nonneg (W.ha _ _) (W.ha _ _))) D.fee) D.bound

lemma swap : W.Mono R ρ q t v u := by
  refine ⟨D.spec,D.square,D.small,D.single,D.hs,?_,D.cost,D.hq,D.hm,D.he,D.ht,D.hn,D.huv.symm,D.hv,D.hu⟩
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

end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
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

end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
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

end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

set_option maxHeartbeats 700000 in
lemma monoNegative {a c p f g k l d r s D M V Z X U B : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hd : 0 < d) (hs : 0 < s) (hds : s ≤ d) (hr : c ≤ r) (hda : d ≤ a)
    (hV : 0 < V) (hZ : 0 < Z) (hD : 0 < D) (hm : M ≤ D)
    (hpay : d*(r+s)*(B-s*d) ≤ (d-s)*M)
    (hpair : d*(r+s) ≤ a*(c+s))
    (hex : (g*p-a*l)*k ≤ D+c*g*f)
    (hin : (D+(r+s)*(s*d))*V ≤ (r+s)*(g*X-l*Z))
    (hz : (c+s)*Z ≤ s*k*V)
    (hu : a*X-p*Z+f*s*V ≤ U) :
    d*B*V ≤ g*U := by
  have hcs := add_pos_of_nonneg_of_pos hc hs
  have hrs := add_pos_of_nonneg_of_pos (hc.trans hr) hs
  have h1 : (c+s)*(g*p-a*l)*Z ≤ s*(D+c*g*f)*V := by
    rcases le_total (g*p-a*l) 0 with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcs.le h) hZ.le) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hz h,
      mul_le_mul_of_nonneg_right hex (mul_pos hs hV).le]
  have h2 : d*D*V ≤ (c+s)*a*(g*X-l*Z-s*d*V) := by
    apply le_of_mul_le_mul_left _ hrs
    linarith only [mul_le_mul_of_nonneg_left hin (mul_nonneg hcs.le ha),
      mul_le_mul_of_nonneg_right hpair (mul_pos hD hV).le]
  have h3 : (d-s)*D*V ≤ (c+s)*(g*U-d*d*s*V) := by
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hu (mul_nonneg hcs.le hg),
      mul_nonneg (mul_nonneg hg hf) (mul_nonneg (sq_nonneg s) hV.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hda) hcs.le)
        (mul_nonneg (mul_pos hs hd).le hV.le)]
  have h4 := nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_nonneg (sub_nonneg.mpr hds) hD.le) hV.le).trans h3) hcs
  apply le_of_mul_le_mul_left _ hrs
  linarith only [h3,mul_le_mul_of_nonneg_right (add_le_add_left hr s) h4,
    mul_le_mul_of_nonneg_right hpay hV.le,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (sub_nonneg.mpr hds) hV.le)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
include D

lemma nnOne (j) (hj : j ≠ t) : 0 ≤ W.col8 1 j :=
  le_of_not_gt fun h => hj (D.single j (W.inN.mpr h))

lemma nnU : 0 ≤ W.col8 3 u :=
  le_of_not_gt fun h => D.hut (D.single _ (D.small.back (k:=1) D.hu (W.inN.mpr h)))

lemma capI : W.X 2 ≤ W.A (W.v 2) t*(-W.col8 1 t) := by
  let i := W.v 2
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A i r*W.col8 1 r)
    (subset_univ ({t} : Finset _)) (fun r _ hr => mul_nonneg (W.ha _ _)
      (D.nnOne _ (fun eq => hr (mem_singleton.mpr eq))))
  rw [sum_singleton] at hh
  change -W.col8 2 i ≤ W.A i t*(-W.col8 1 t)
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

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

lemma restoredT : 172/1000*R^2*(-W.col8 1 t) ≤ W.col8 3 t := by
  let i := W.v 2
  have hk := D.keep t (fun r => W.A t r*W.col8 2 r) (fun _ => rfl)
  have he : W.X 2 = -W.col8 2 (W.v 2) := rfl
  have hc := D.capI
  rw [he] at hc
  have hh : (∑ r, W.A t r * W.col8 2 r) = W.col8 3 t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  linarith only [hk,hh,D.creditI,mul_le_mul_of_nonneg_left hc (W.ha t (W.v 2)),
    mul_nonneg (W.ha t u) (mul_nonneg (W.ha u (W.v 2)) (D.earlyI 1 le_rfl)),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v (W.v 2)) (D.earlyI 1 le_rfl))]
end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
include D

lemma powerNegative (hv2 : v ∈ W.N 2) :
    89/100*R*(172/1000*R^2)*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u := by
  have hr := D.spec.pos
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hc : W.X 2 ≤ W.A u u*W.col8 1 (W.v 2) :=
    D.iCap.trans (mul_le_mul_of_nonneg_right (D.small.under.trans (D.small.high D.hu))
      (D.earlyI 1 le_rfl))
  have hz : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp hv2)
  have hD : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u :=
    (mul_nonneg hp.le (by positivity)).trans D.pairHigh
  refine monoNegative (p:=W.A u v) (k:=W.A v t) (l:=W.A t v)
    (X:=W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2))
    (W.ha u u) (W.ha v v) (W.ha t u) (W.ha u t) (by positivity)
    W.hs D.small.under (D.spec.diag v) (D.small.high D.hu) D.vp hz D.positive D.margin D.pay ?_ ?_ ?_ ?_ ?_
  · linarith only [D.pairHigh,mul_nonneg (W.ha u v) (W.ha v u),
      mul_le_mul_of_nonneg_right (D.small.high D.hu) W.hs.le]
  · unfold detOut
    linarith only [mul_nonneg hD (W.ha t t),mul_nonneg (mul_nonneg (W.ha t v) (W.ha v u)) (W.ha u t)]
  · linarith only [D.restoreGain,
      mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hp W.hs) (mul_pos W.hs D.vp)).le]
  · have hh := (W.innerStep D.card D.ht D.hn v).2
    rw [D.inner,sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
    linarith only [mul_le_mul_of_nonneg_left hh W.hs.le,
      mul_le_mul_of_nonneg_left (D.small.second v) (W.ha v v),
      mul_nonneg W.hs.le (mul_nonneg (W.ha v u) (D.nnOne u D.hut))]
  linarith only [D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_left (D.small.second t) (W.ha u t)]

lemma powerSimple (hu : 0 ≤ W.col8 2 u) (hv : 0 ≤ W.col8 2 v) :
    89/100*R*(W.col8 2 u-W.A u (W.v 2)*W.col8 1 (W.v 2)) ≤ W.col8 3 u := by
  have hc := D.iCap.trans (mul_le_mul_of_nonneg_right D.small.under (D.earlyI 1 le_rfl))
  have ht : 0 ≤ W.col8 2 t := (mul_pos W.hs D.vp).le.trans (D.small.second t)
  linarith only [D.keepU,mul_le_mul_of_nonneg_left hc (W.ha u (W.v 2)),
    mul_le_mul_of_nonneg_right (D.small.high D.hu) hu,
    mul_nonneg (W.ha u v) hv,mul_nonneg (W.ha u t) ht]

lemma power :
    89/100*R*(172/1000*R^2)*(-W.col8 1 t) ≤ W.A t u*W.col8 3 u+W.A t v*W.col8 3 v := by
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

end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
include D

lemma nnT : 0 < W.col8 3 t :=
  lt_of_lt_of_le (mul_pos (show 0 < 172/1000*R^2 by have := D.spec.pos; positivity) D.vp) D.restoredT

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

lemma cap : W.X 3 ≤ (W.A^2) (W.v 3) t*(-W.col8 1 t) := by
  let e := W.v 3
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => (W.A^2) e r * W.col8 1 r)
    (subset_univ ({t} : Finset _)) (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (D.nnOne _ (fun eq => hr (mem_singleton.mpr eq))))
  rw [sum_singleton] at hh
  have hs : (∑ r, (W.A^2) e r*W.col8 1 r) = W.col8 3 e := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
  change -W.col8 3 e ≤ (W.A^2) e t*(-W.col8 1 t)
  linarith only [hh,hs]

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

end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Mono
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Mono R ρ q t u v)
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
    linarith only [mul_le_mul_of_nonneg_left D.cap (by positivity : 0 ≤ 172/1000*R^2*(89/100*R)),
      mul_le_mul_of_nonneg_left D.power (powers_nn W.ha 2 e t),
      mul_nonneg (mul_nonneg (powers_nn W.ha 2 e u) hd) D.nnU,
      mul_nonneg (mul_nonneg (powers_nn W.ha 2 e v) hd) D.swap.nnU]
  rw [show 3+k-2=1+k by omega,pow_add,pow_one]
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
  · rw [he,show 2-2=0 from rfl,pow_zero,mul_one] at hh
    have hr := D.spec.pos
    linarith only [hh,mul_le_mul_of_nonneg_left D.cap (by positivity : 0 ≤ 172/1000*R^2),
      mul_nonneg (powers_nn W.ha 2 (W.v 3) u) D.nnU,
      mul_nonneg (powers_nn W.ha 2 (W.v 3) v) D.swap.nnU,
      mul_le_mul_of_nonneg_left D.restoredT (powers_nn W.ha 2 (W.v 3) t)]
  have hlow := D.paths (L-3)
  rw [show 3+(L-3)=L by omega] at hlow
  exact hh.not_ge (hlow.trans (le_add_of_nonneg_right
    (mul_nonneg (powers_nn W.ha _ _ _) D.nnT.le)))
end Mono
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset

set_option maxHeartbeats 900000 in
lemma fiveDiagonal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i : Fin 6}
    (h2 : lev S l s (2+1) i i < 0) (h5 : lev S l s (5+1) i i < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    let R := l a+l b+l c+l d
    (A^4) i i ≤ R^4/12 := by
  intro R
  let f := fun n => lev S l s n i i
  have hp (n) : f (n+1)+s*f n = (A^n) i i := lev_pair hd hs _ _ _
  have h1 := hp 1
  have h0 := hp 0
  rw [pow_one] at h1
  rw [pow_zero,Matrix.one_apply_eq] at h0
  have hn := no_third ha hd hl hs h2 h5 (by decide) 0 (by decide) (by decide)
  have hdip := (fresh_endpoints ha hd hs (m:=0) h2 hn).1
  have hn4 := no_third ha hd hl hs h2 h5 (by decide) 3 (by decide) (by decide)
  have hn5 : 0 < f 5 := pos_of_mul_pos_right
    (by unfold f at *; linarith only [hp 5,h5,powers_nn ha 5 i i] : 0 < s*f 5) hs.le
  have hn2 : 0 < f 2 := pos_of_mul_pos_right
    (by unfold f at *; linarith only [hp 2,h2,powers_nn ha 2 i i] : 0 < s*f 2) hs.le
  have hf1 : f 1 < 1 := lt_of_mul_lt_mul_left (by linarith only [h1,hdip,hn2]) hs.le
  have hf0 : 0 ≤ f 0 := le_of_mul_le_mul_left (by linarith only [h0,hf1]) hs
  obtain ⟨ha',hx',hy',hj⟩ := fiveLocal ha hd hl hs i i le_rfl (by decide : 2 < 5) h2 h5
    a b c d hab hac had hbc hbd hcd 0 le_rfl (Or.inl hf0)
  simp only [add_zero,one_mul] at ha' hx' hy' hj
  let E := pairSum (l a) (l b) (l c) (l d)
  let F := cubicSum (l a) (l b) (l c) (l d)
  let G := l a*l b*l c*l d
  have hla := hl a
  have hlb := hl b
  have hlc := hl c
  have hld := hl d
  have hr : 0 < R := by unfold R; positivity
  have he := (powerCubeCoeff hla hlb hlc hld).1
  obtain ⟨hf,hg⟩ := sym_bounds _ _ _ _ hla hlb hlc hld
  have hE : 2*E ≤ R^2 := by unfold R E; linarith only [he,sq_nonneg (l a+l b+l c+l d)]
  change 6*f 2 ≤ R*f 1 at ha'
  have hy : 0 < f 1 := pos_of_mul_pos_right
    ((by linarith only [hn2] : 0 < 6*f 2).trans_le ha') hr.le
  have hi (m) := diff4_step ha hd hl hs i i a b c d u hab hac had hbc hbd hcd hua hub huc hud hu m
  simp only [diff4_apply] at hi
  have hG : 0 ≤ G*f 1 := by unfold G; positivity
  have hz := highGap R E F G (f 1) (f 2) (-f 3) (f 4) (f 5) (f 6) (f 7) hr
    (by unfold E pairSum; positivity) (by unfold F cubicSum; positivity) (by unfold G; positivity)
    hE hf hg hy.le hn2.le (neg_pos.mpr h2).le hn4 hn5.le ha' hj hx' hy'
    (by
      intro h
      unfold R E F G f at *
      linarith only [hi 1 (by linarith only [h,hG])])
    (by
      intro h
      unfold R E F G f at *
      linarith only [hi 2 (by linarith only [h])]) (Or.inl h5)
  have push := single_le_sum (f:=fun r => (A^4) i r*A r i)
    (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (ha _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_succ] at push
  apply le_of_mul_le_mul_right _ (mul_pos hs hy)
  change f (5+1) < 0 at h5
  linarith only [push,hp 5,h5,mul_le_mul_of_nonneg_left hz.1 hs.le,
    mul_le_mul_of_nonneg_left (show s*f 1 ≤ A i i by linarith only [h1,hn2]) (powers_nn ha 4 i i)]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight) {R ρ : ℝ}

lemma fiveTrace {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    (∑ r ∈ W.suffix 2, W.A r r) ≤ 3/2*W.s := by
  let i := W.v 2
  let T := futureD W.A W.v 2 8
  let H := futureH W.A W.v 2 8
  have hiq : W.v 2 ∈ W.N q := he ▸ W.v_in q hm
  have hbase := no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
    (W.inN.mp hiq) hq.ne 0 (by decide) (by omega)
  have hT := future_nn W.ha W.v 2 8
  have hH := future_sq W.A W.v 2 8
  have hheavy := heavy_fresh W.ha W.hd W.hs hT hH
    (W.heavy 2 (by decide) (by decide)) hbase
  have hTlt : T < 3/2*W.s := by
    change T^2 + H + 2*T*W.A i i < 2*W.s^2 at hheavy
    by_contra! hb
    have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) W.hs.le) hb 2
    linarith only [hp,hheavy,hH,mul_nonneg
      (show 0 ≤ 2*T by exact mul_nonneg (by norm_num) hT) (W.ha i i),sq_nonneg W.s]
  have hTsum : T = ∑ k ∈ Icc 3 8, W.D k := by
    unfold T futureD D
    congr 1
  rw [hTsum] at hTlt
  refine le_trans ?_ ((W.suffix_cost 3).trans hTlt.le)
  apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => W.ha r r)
  intro r hr
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  rw [mem_Icc] at hk
  by_cases h : k = 2
  · rw [h,← he]
    exact mem_image_of_mem W.v (mem_Icc.mpr ⟨hq,hm⟩)
  exact mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,hk.2⟩)

lemma fiveRest (h : W.Spectral R ρ) (hsq : W.SquareLow R)
    (hc : (W.suffix 2).card = 4) {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {r : Fin 6} (hr : r ∈ (W.innerSet t).erase (W.v 2)) :
    (W.A^2) r r ≤ R^2/9 ∧ (W.A^3) r r ≤ R^3/16 ∧
    (r ≠ W.v 3 → (W.A^3) r r ≤ W.s*(R^2/12)) := by
  obtain ⟨hne,hi⟩ := mem_erase.mp hr
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hc ht hn hi
  have ha' : a ≠ 2 := by rintro rfl; exact hne ea.symm
  have h3 : 3 ≤ a := by omega
  have hp : r ∈ W.N a := ea ▸ W.v_in a (by omega)
  have hq : r ∈ W.N b := eb ▸ W.v_in b hb
  refine ⟨by linarith only [hsq r a b h3 hab hp hq],?_,?_⟩
  · obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hR⟩ := h.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs r W.j h3 hab (W.inN.mp hp) (W.inN.mp hq)
      x y z w hxy hxz hxw hyz hyw hzw
    rw [← hR] at hh
    linarith only [hh]
  intro hne'
  have h4 : a ≠ 3 := by rintro rfl; exact hne' ea.symm
  rw [← Nat.sub_add_cancel h3] at hp
  exact (W.mixLoop h (by omega : 1 ≤ a-3) hp (by omega) hq).2

lemma fivePair (hc : (W.suffix 2).card = 4) {t : Fin 6} (ht : t ∈ W.suffix 2)
    (hn : t ∈ W.N 1) :
    ∃ e x, e ≠ x ∧ (W.innerSet t).erase (W.v 2) = {e,x} := by
  have hi : W.v 2 ∈ W.innerSet t := mem_erase.mpr
    ⟨fun e => W.near hn (e ▸ W.v_in 2 (by decide)),mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)⟩
  apply card_eq_two.mp
  rw [card_erase_of_mem hi,innerSet,card_erase_of_mem ht,hc]

lemma fiveCubes (h : W.Spectral R ρ) (hsq : W.SquareLow R)
    (hc : (W.suffix 2).card = 4) {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    (∑ r ∈ (W.innerSet t).erase (W.v 2), (W.A^3) r r) ≤ R^3/16+W.s*(R^2/12) := by
  obtain ⟨e,x,hex,hp⟩ := W.fivePair hc ht hn
  obtain ⟨-,he,he'⟩ := W.fiveRest h hsq hc ht hn (r:=e) (by rw [hp]; simp)
  obtain ⟨-,hx,hx'⟩ := W.fiveRest h hsq hc ht hn (r:=x) (by rw [hp]; simp)
  rw [hp,sum_pair hex]
  by_cases h3 : x = W.v 3
  · linarith only [hx,he' (h3 ▸ hex : e ≠ W.v 3)]
  exact add_le_add he (hx' h3)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 900000 in
lemma fiveOff (D : W.Small R ρ 5) (hsq : W.SquareLow R) (hs : W.s ≤ R/5)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) (hne : W.j ≠ W.v 2) :
    (W.A^4) (W.v 2) (W.v 2) ≤ 89/100*R*(W.s+R/16)*R^2 := by
  let i := W.v 2
  let S := W.suffix 2
  have hi : i ∈ S := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hit : i ≠ t := fun e => W.near hn (e ▸ W.v_in 2 (by decide))
  have h5 := W.inN.mp (show W.v 2 ∈ W.N 5 from D.he ▸ W.v_in 5 (by decide))
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.h.quart
  have hm := fiveMoment W.ha W.hd W.hl W.hs (W.neg 2 (by decide)) h5 a b c d hab hac had hbc hbd hcd
  dsimp only at hm
  rw [← hR] at hm
  obtain ⟨h1,h2,h3,h4⟩ := hm
  have hr := D.h.pos
  have hE := mul_nonneg (W.ha i t) (W.ha t i)
  have hz : (W.A^4) i i*W.A i W.j ≤ (W.A^5) i W.j := by
    rw [show 5=4+1 from rfl,pow_succ W.A 4,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^4) i r*W.A r W.j)
      (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ i)
  have he : (W.A i t*W.A t i)^2 ≤ (W.A^4) i i := by
    have h2 : W.A i t*W.A t i ≤ (W.A^2) i i := by
      rw [sq,Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A i r*W.A r i)
        (fun r _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ t)
    refine (pow_le_pow_left₀ hE h2 2).trans ?_
    rw [sq,show 4=2+2 from rfl,pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^2) i r*(W.A^2) r i)
      (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  refine fiveScalar hr W.hs hs h1 hE h2 h3 h4
    ((mul_le_mul_of_nonneg_right he h1.le).trans hz) hz ?_
  refine le_trans ?_ (insertHigh W.ha (S:=S) (fun r hr => D.high hr) i W.j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  obtain ⟨e,x,hex,hp⟩ := W.fivePair D.card ht hn
  have hem : e ∈ (W.innerSet t).erase i := by unfold i; rw [hp]; simp
  have hxm : x ∈ (W.innerSet t).erase i := by unfold i; rw [hp]; simp
  obtain ⟨he2,he3,-⟩ := W.fiveRest D.h hsq D.card ht hn hem
  obtain ⟨hx2,hx3,-⟩ := W.fiveRest D.h hsq D.card ht hn hxm
  obtain ⟨hei,he'⟩ := mem_erase.mp hem
  obtain ⟨hxi,hx'⟩ := mem_erase.mp hxm
  have het := (mem_erase.mp he').1
  have hxt := (mem_erase.mp hx').1
  have hs' : S = {i,t,e,x} := by
    have hi2 : i ∈ W.innerSet t := mem_erase.mpr ⟨hit,hi⟩
    rw [← hp,insert_comm i t,insert_erase hi2,
      innerSet,insert_erase ht]
  have hj : W.j ∈ S := D.column.1
  rw [hs'] at hj
  have hlow := lowFourPoly W.A W.ha i t e x W.j hit hei.symm hxi.symm het.symm hxt.symm hex hj hne
  dsimp only at hlow
  rw [← hs'] at hlow
  refine hlow.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (mul_le_mul_of_nonneg_left (lowThreeBound W.ha S i W.j)
      (sum_nonneg fun _ _ => W.ha _ _)).trans (mul_le_mul_of_nonneg_right (W.fiveTrace D.hq D.hm D.he) (powers_nn W.ha _ _ _))
  · apply mul_le_mul _ (lowTwoBound W.ha S i W.j).2 (lowTwoBound W.ha S i W.j).1 (by positivity)
    linarith only [(lowTwoBound W.ha S e e).2,(lowTwoBound W.ha S x x).2,he2,hx2]
  apply mul_le_mul_of_nonneg_right _ h1.le
  linarith only [lowThreeBound W.ha S e e,lowThreeBound W.ha S x x,he3,hx3]

lemma fiveHigh {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hR : ∑ i ∈ (univ.erase z).erase x, W.l i = R)
    (D : W.Small R ρ 5) (hsq : W.SquareLow R) (hs : W.s ≤ R/5)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    W.highTri (W.v 2) u v t +
      (∑ r ∈ (W.innerSet t).erase (W.v 2), (W.A^3) r r) ≤ (3/16*R+W.s)*R^2 := by
  have hr := D.h.pos
  have hd : 0 < 89/100*R := by positivity
  have hh := W.highTriBound (W.v 2) u v t hd.le (D.high hu) (D.high hv) 1
  rw [pow_one,show 1+3=4 from rfl] at hh
  by_cases he : W.j = W.v 2
  · have hc := W.fiveCubes D.h hsq D.card ht hn
    have h2 := W.neg 2 (by decide)
    have h5 := W.inN.mp (show W.v 2 ∈ W.N 5 from D.he ▸ W.v_in 5 (by decide))
    rw [he] at h2 h5
    let B := (univ.erase z).erase x
    have hb : B.card = 4 := by unfold B; rw [card_erase_of_mem hx]; simp
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hb
    have nh (i) (hi : i ∈ B) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
    have hf := fiveDiagonal W.ha W.hd W.hl W.hs h2 h5 a b c d z hab hac had hbc hbd hcd
      (nh a (by rw [ht]; simp)) (nh b (by rw [ht]; simp)) (nh c (by rw [ht]; simp))
      (nh d (by rw [ht]; simp)) hz
    have heq : W.l a+W.l b+W.l c+W.l d = R := by
      change ∑ i ∈ B, W.l i = R at hR
      rw [ht] at hR
      simpa [hab,hac,had,hbc,hbd,hcd,add_assoc] using hR
    dsimp only at hf
    rw [heq] at hf
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh,hf,mul_le_mul_of_nonneg_left hc hd.le,
      pow_pos hr 4,mul_pos W.hs (pow_pos hr 3)]
  have hc := W.loopCube D.h D.hq D.hm D.he ht hn
  have hf := W.fiveOff D hsq hs ht hn he
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh,hf,mul_le_mul_of_nonneg_left hc hd.le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma fiveDet {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    {q : ℕ} (hq : q = 5) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.l z+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R (W.l z) W.s < W.detOut u v t := by
  intro R
  obtain ⟨h,-,-,hsq,-,-,-,-,hdet⟩ := W.duoAt hz hx hx'
  have hq2 : 2 < q := by omega
  have hs := W.loopBelow hz hx hx' hq2 hm he
  subst q
  have D : W.Small R (W.l z) 5 := ⟨h,hq2,hm,he,by linarith only [h.pos,hs]⟩
  have hi5 : W.v 2 ∈ W.N 5 := he ▸ W.v_in 5 hm
  have h0 : W.v 2 ∉ W.N 0 := fun hh => (W.inN.mp hh).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide)) (W.inN.mp hi5) hq2.ne 0 (by decide) (by decide))
  have hii := W.fresh_lt (m:=0) (W.v_in 2 (by decide)) h0
  have hC := W.fiveHigh hz hx (show ∑ i ∈ (univ.erase z).erase x, W.l i = R from rfl)
    D hsq (by linarith only [hs]) ht hn hu hv
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hti : t ≠ i := fun e => W.near hn (e.symm ▸ W.v_in 2 (by decide))
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq2 hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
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
  have ha := W.highOutside h le_rfl hq2 hm he hb hu
  have hg := W.monoSpectral hx (hz x) hx' (show ∑ i ∈ (univ.erase z).erase x, W.l i = R from rfl)
    (ha.trans (h.diag u)) h.pos hmass
  have hl := W.triCut ((W.innerSet t).erase i)
  rw [he''] at hl
  let T := W.A u u+W.A v v+W.A t t
  have hp : 0 ≤ T := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hx0 := W.triMass h hq2 hm he ht hn
  rw [he'] at hx0
  simp [huv,hut,hvt] at hx0
  have hh : W.l z+W.s+W.A i i+W.A t t ≤ T := by
    unfold T i
    linarith only [hx0,hb',h.small,hii,hs,h.pos]
  have hiT : W.A i i ≤ T := by linarith only [hh,W.ha t t,W.hs,W.hl z]
  have h1 := mul_le_mul_of_nonneg_left (W.loopSquare i u v t huv hut hui hvt hvi hti) hp
  have h2 := mul_le_mul_of_nonneg_right hh (mul_nonneg (W.ha i t) (W.ha t i))
  have h3 := mul_le_mul_of_nonneg_right hiT (sq_nonneg (W.A i i))
  unfold T i at h1 h2 h3
  have ht' := W.loopTrace i u v t huv hut hui hvt hvi hti
  unfold i at hl ht'
  unfold monoFee R at *
  linarith only [hg,hl,hC,W.triFormula u v t huv hut hvt,h1,h2,h3,ht',pow_nonneg (W.ha (W.v 2) (W.v 2)) 3]

lemma wideDet {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    {q : ℕ} (hq : 5 ≤ q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.l z+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R (W.l z) W.s < W.detOut u v t := by
  rcases hq.eq_or_lt with h|h
  · exact W.fiveDet hz hx hx' h.symm hm he ht hn huv hu hv
  exact W.monoDet hz hx hx' h hm he ht hn huv hu hv

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma monoEnd {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {q : ℕ} (hq : 5 ≤ q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    1 < (W.N 1).card := by
  by_contra! h1
  have hq2 : 2 < q := by omega
  obtain ⟨h,-,hj,hsq,-,-,-,-,hdet⟩ := W.duoAt hz hu hu'
  have hs := W.loopBelow hz hu hu' hq2 hm he
  obtain ⟨w,hw1,hws⟩ := W.mustMeet hq2 hm he
  have hsingle : ∀ j ∈ W.N 1, j = w := fun _ hj => card_le_one.mp h1 _ hj _ hw1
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
  refine Mono.impossible (show W.Mono R (W.l z) q w x y from
    ⟨h,hj,D,hsingle,hs.le,hbound,?_,hq2,hm,he,hws,hw1,hxy,mem_compl.mp hx,mem_compl.mp hy⟩)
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
end NLA.Statements.MF15.Eight
