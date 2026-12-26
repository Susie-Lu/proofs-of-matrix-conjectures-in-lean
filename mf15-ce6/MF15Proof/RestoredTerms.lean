import MF15Proof.LowerCosts

/-! Include omitted paths and bound contributions of two-cycles. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma restoredBlock {a c b p q f k g l s U H V R ρ X Z L : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hs : 0 < s) (hv : 0 < V)
    (hr : 0 < R) (hρ : 89/100*R ≤ ρ)
    (ha' : a ≤ ρ) (hc' : c ≤ ρ) (hdiag : 89/100*R ≤ a+c-ρ)
    (hd : ρ*(a+c-ρ) ≤ a*c-p*q-g*f-l*k)
    (_ht : 0 < a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g))
    (h0 : -s*U ≤ a*U+p*H+f*(-V)) (h1 : a*U+p*H+f*(-V) ≤ X)
    (h2 : -s*H ≤ q*U+c*H+k*(-V)) (h3 : q*U+c*H+k*(-V) ≤ Z)
    (hL : 0 ≤ L) (h4 : -s*(-V)+L ≤ g*U+l*H+b*(-V)) :
    (a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g)+(ρ+s)*(s*(a+c-ρ)))*V+(a*c-p*q)*L ≤ (ρ+s)*(g*X+l*Z) := by
  have hr' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd' : 0 ≤ a*c-p*q := by
    linarith only [hd,mul_nonneg hg hf,mul_nonneg hl hk,mul_le_mul_of_nonneg_left hdiag hr'.le,mul_pos hr' hr]
  let T := a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g)
  have h5 : T*V+s*(a*c-p*q-g*f-l*k)*V + s*(g*a*U+l*c*H)+(a*c-p*q)*L ≤ g*(c+s)*X+l*(a+s)*Z := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left h4 hd',
      mul_le_mul_of_nonneg_left h0 (mul_nonneg hl hq),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hg hp),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hg (add_nonneg hc hs.le)),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hl (add_nonneg ha hs.le))]
  have h6 : T*V+s*(a*c-p*q-g*f-l*k)*V + s*(a+c-ρ)*(s*V)+(a*c-p*q)*L ≤ (ρ+s)*(g*X+l*Z) := by
    have hpos : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hdiag
    have hh : s*V ≤ g*U+l*H := by linarith only [h4,hL,mul_nonneg hb hv.le]
    linarith only [h5,mul_le_mul_of_nonneg_left (h0.trans h1) (mul_nonneg hg (sub_nonneg.mpr hc')),
      mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hl (sub_nonneg.mpr ha')),
      mul_le_mul_of_nonneg_left hh (mul_nonneg hs.le hpos)]
  unfold T at h6
  linarith only [h6,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hs.le) hv.le]

namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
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

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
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

lemma restoredT (hs : W.s ≤ 3/10*R)
    (hb : W.col8 1 (W.v 2) ≤ 6/10*R*W.col8 0 (W.v 2)) :
    W.s*(89/100*R)*(-W.col8 1 t) ≤ W.col8 3 t := by
  let i := W.v 2
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have hr := D.spec.pos
  have he : (ρ+W.s)*(6/10*R) ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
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

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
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

lemma restoredNN (hs : W.s ≤ 3/10*R)
    (hb : W.col8 1 (W.v 2) ≤ 6/10*R*W.col8 0 (W.v 2)) (j : Fin 6) :
    0 ≤ W.col8 3 j+W.s*(89/100*R)*W.col8 1 j := by
  have hsp := W.hs
  have hr := D.spec.pos
  by_cases he : j = t
  · subst j
    linarith only [D.restoredT hs hb]
  by_cases hj : j ∈ W.suffix 2
  · have h1 : 0 ≤ W.col8 1 j := by
      apply le_of_not_gt
      intro h
      rcases (W.innerFill D.card D.ht D.hn j hj).1 1 (W.inN.mpr h) with ⟨hh,-⟩|⟨_,e⟩
      · omega
      contradiction
    by_cases hn : j ∈ W.N 3
    · obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨he,hj⟩)
      have ha' : a ≠ 2 := by
        rintro rfl
        exact W.near (show j ∈ W.N 2 from ea ▸ W.v_in 2 (by decide)) hn
      have hr' : 3 < b := by omega
      obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hR⟩ := D.spec.quart
      have hh := (tight_local W.ha W.hd W.hl W.hs j W.j (by decide : 3 ≤ 3) hr'
        (W.inN.mp hn) (W.inN.mp (show j ∈ W.N b from eb ▸ W.v_in b hb))
        x y z w hxy hxz hxw hyz hyw hzw).1
      rw [← hR] at hh
      change 6*W.col8 2 j ≤ R*W.col8 1 j at hh
      have hp : W.col8 3 j+W.s*W.col8 2 j = (W.A^3) j W.j := lev_pair W.hd W.hs 3 j W.j
      linarith only [hp,powers_nn W.ha 3 j W.j,mul_le_mul_of_nonneg_left hh hsp.le,
        mul_nonneg (mul_pos hsp hr).le h1]
    have h3 : 0 ≤ W.col8 3 j := le_of_not_gt fun h => hn (W.inN.mpr h)
    positivity
  by_cases hn : j ∈ W.N 1
  · have hout := mem_compl.mpr hj
    rw [D.outside,mem_insert,mem_singleton] at hout
    rcases hout with rfl|rfl
    · linarith only [D.restoredU hn]
    linarith only [D.swap.restoredU hn]
  have h1 : 0 ≤ W.col8 1 j := le_of_not_gt fun h => hn (W.inN.mpr h)
  have h3 : 0 ≤ W.col8 3 j := le_of_not_gt fun h => hn (D.small.back (k:=1) hj (W.inN.mpr h))
  positivity

lemma restoredFourth (hs : W.s ≤ 3/10*R)
    (hb : W.col8 1 (W.v 2) ≤ 6/10*R*W.col8 0 (W.v 2)) : 0 ≤ W.col8 4 (W.v 2) := by
  let i := W.v 2
  let L := W.s*(89/100*R)
  have hl : 0 ≤ ∑ j, W.A i j*(W.col8 3 j+L*W.col8 1 j) :=
    sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (D.restoredNN hs hb j)
  have hsum (m) : ∑ j, W.A i j*W.col8 m j = W.col8 (m+1) i := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  simp_rw [mul_add,mul_left_comm (W.A i _) L,sum_add_distrib,← mul_sum,hsum] at hl
  have hr := D.spec.pos
  have hp := W.hs
  have hn : W.col8 2 i < 0 := W.neg 2 (by decide)
  linarith only [hl,mul_neg_of_pos_of_neg (show 0 < L by unfold L; positivity) hn]

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem restoreLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    1/40 * R ≤ s →
    6*f p ≤ R*(7/2*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(7/2*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(7/2*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(7/2*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (7/2)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} (D : W.Small R ρ 4)
include D

lemma restoreCost (hs : 1/40*R ≤ W.s) :
    W.col8 1 (W.v 2) ≤ 6/10*R*W.col8 0 (W.v 2) ∧ (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3 := by
  let i := W.v 2
  let f := fun m => lev W.S W.l W.s m i W.j
  have hh : f 5 < 0 := W.inN.mp (show W.v 2 ∈ W.N 4 from D.he ▸ W.v_in 4 (by decide))
  have hn : f 3 < 0 := W.neg 2 (by decide)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.h.quart
  obtain ⟨h1,-,h3,-⟩ := restoreLocal W.ha W.hd W.hl W.hs i W.j (p:=2) (q:=4) le_rfl (by decide)
    hn hh a b c d hab hac had hbc hbd hcd (hR ▸ hs)
  rw [← hR] at h1 h3
  change 6*f 2 ≤ R*(7/2*f 1) at h1
  change 16*f 4 ≤ R^3*(7/2*f 1) at h3
  have pair (m) : f (m+1)+W.s*f m = (W.A^m) i W.j := lev_pair W.hd W.hs m i W.j
  have h2 : 0 < f 2 := pos_of_mul_pos_right
    (by linarith only [hn,pair 2,powers_nn W.ha 2 i W.j] : 0 < W.s*f 2) W.hs.le
  have h0 : 0 < f 1 := pos_of_mul_pos_right
    (by linarith only [h1,h2] : 0 < R*f 1) D.h.pos.le
  have hp := single_le_sum (f:=fun r => (W.A^3) i r*(W.A^1) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add] at hp
  have hx : W.s*f 1 ≤ (W.A^1) i W.j := by linarith only [pair 1,h2]
  constructor
  · change f 2 ≤ 6/10*R*f 1
    linarith only [h1,mul_pos D.h.pos h0]
  change (W.A^3) i i ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos W.hs h0)
  linarith only [hp,mul_pos W.hs (mul_pos (pow_pos D.h.pos 3) h0),mul_le_mul_of_nonneg_left hx (powers_nn W.ha 3 i i),hh,pair 4,
    mul_le_mul_of_nonneg_left h3 W.hs.le]

end Small
lemma fourBelow (W : Eight) {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u) (he : W.v 4 = W.v 2) :
    W.s < 1/40 * ∑ i ∈ (univ.erase z).erase u, W.l i := by
  by_contra! hs
  let R := ∑ i ∈ (univ.erase z).erase u, W.l i
  obtain ⟨h,ha,hj,-,-,-,-,-,hd⟩ := W.duoAt hz hu hu'
  have D : W.Small R (W.l z) 4 :=
    ⟨h,by decide,by decide,he,W.repeatSmall hz hu hu' (by decide : 2 < 4) (by decide) he⟩
  obtain ⟨t,hn,ht⟩ := D.meet ha hj
  obtain ⟨h2,h3⟩ := D.restoreCost hs
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have hc : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3 := by
    linarith only [h3,pow_pos D.h.pos 3]
  have F : W.Spare R (W.l z) 4 t x y :=
    ⟨h,hj,hd,D,hc,D.hq,D.hm,he,ht,hn,hxy,mem_compl.mp hx,mem_compl.mp hy⟩
  exact (W.inN.mp F.hiq).not_ge (F.restoredFourth (W.fourSmall hz hu hu' he).le h2)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem loopLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    1/5 * R ≤ s →
    6*f p ≤ R*(132/100*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(132/100*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(132/100*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(132/100*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (132/100)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 1300000 in
theorem loopUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hshift : 1/5 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^(q-(p-1))) i i ≤ 132/1000 := by
  let f := fun m => lev S l s m i j
  let R := l a+l b+l c+l d
  have hpos (m) (hm : f (m+1) < 0) : 0 < f m := by
    apply pos_of_mul_pos_right _ hs.le
    unfold f at *
    linarith only [hm,powers_nn ha m i j,lev_pair hd hs m i j]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 < f (p+2) := by
    unfold f at *
    linarith only [mul_neg_of_pos_of_neg hs hnp,lev_pair hd hs (p+1) i j,powers_nn ha (p+1) i j]
  have ha' := hl a
  have hb' := hl b
  have hc' := hl c
  have hd' := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨h1,h2,h3,hj0⟩ := loopLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(132/100*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(132/100*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(132/100*f (p-1)) at h3
  have hb0 : 0 < 132/100*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(132/100*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 10*f (p+3) ≤ 132/100*f (p-1) ∧ 10*f (p+4) ≤ 132/100*f (p-1) ∧ 10*f (q-1) ≤ 132/100*f (p-1) ∧ 10*f q ≤ 132/100*f (p-1) := by
    exact recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  have he₄ := pair (q-1)
  rw [show p-1+1=p by omega] at he₂
  rw [show q-1+1=q by omega] at he₄

  have hp0 : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  have push : (A^(q-(p-1))) i i*(A^(p-1)) i j ≤ (A^q) i j := by
    have hh := single_le_sum (f := fun r => (A^(q-(p-1))) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
    rw [← Matrix.mul_apply,← pow_add,Nat.sub_add_cancel (by omega : p-1 ≤ q)] at hh
    exact hh
  apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  have neg : f (q+1) < 0 := hnq
  linarith only [push, mul_le_mul_of_nonneg_left hp0 (powers_nn ha (q-(p-1)) i i),
    pair q,neg,mul_le_mul_of_nonneg_left hw.2.2.2 hs.le]

theorem loopCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    1/5*(l a+l b+l c+l d) ≤ s →
    let R := l a+l b+l c+l d
    (A^(q-(p-1))) i i ≤ 132/1000*R^(q-(p-1)) := by
  intro hshift
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let r := R⁻¹
  have hc : 0 < r := inv_pos.mpr hr
  have hd' : IsNonnegDiagonalization (r • A) S (fun k => r*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => r * l k) = r • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (r • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hn (m : ℕ) (hh : lev S l s (m+1) i j < 0) :
      lev S (fun k => r*l k) (r*s) (m+1) i j < 0 := by
    have heq : lev S (fun k => r*l k) (r*s) (m+1) i j = r^m * lev S l s (m+1) i j := by
      rw [lev,lev,spec_apply,spec_apply,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add,mul_pow,pow_succ r, mul_assoc (r^m), mul_div_assoc (r^m), mul_div_mul_left _ _ hc.ne']
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) hh
  have he : r*l a+r*l b+r*l c+r*l d=1 := by
    rw [← mul_add,← mul_add,← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hsh : 1/5 ≤ r*s := by
    change 1/5*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := loopUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^(q-(p-1))) i i ≤ 132/1000 at hw
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,r,inv_pow,← div_eq_inv_mul] at hw
  exact (div_le_iff₀ (pow_pos hr _)).mp hw

set_option maxHeartbeats 1300000 in
theorem lastLoopUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hshift : 1/5 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^(q-p)) i i ≤ 6/10*s := by
  let f := fun m => lev S l s m i j
  let R := l a+l b+l c+l d
  have hpos (m) (hm : f (m+1) < 0) : 0 < f m := by
    apply pos_of_mul_pos_right _ hs.le
    unfold f at *
    linarith only [hm,powers_nn ha m i j,lev_pair hd hs m i j]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 < f (p+2) := by
    unfold f at *
    linarith only [mul_neg_of_pos_of_neg hs hnp,lev_pair hd hs (p+1) i j,powers_nn ha (p+1) i j]
  have ha' := hl a
  have hb' := hl b
  have hc' := hl c
  have hd' := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨h1,h2,h3,hj0⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  change 6*f p ≤ R*(f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(f (p-1)) at h3
  have hb0 : 0 < f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 10*f (p+3) ≤ f (p-1) ∧ 10*f (p+4) ≤ f (p-1) ∧ 10*f (q-1) ≤ f (p-1) ∧ 10*f q ≤ f (p-1) := by
    exact recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
  have hqm : 10*f (q-2) ≤ f (p-1) := by
    rcases (show q-2=p+2 ∨ q-2=p+3 by omega) with e|e
    · rw [e]; linarith only [hj0,hx,hy]
    rw [e]; exact hw.1
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have pair (m : ℕ) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₁ := pair (p-2)
  have he₃ := pair (q-2)
  rw [show p-2+1=p-1 by omega] at he₁
  rw [show q-2+1=q-1 by omega] at he₃
  change 0 ≤ f (p-2) at hn
  have push : (A^(q-p)) i i * (A^(p-2)) i j ≤ (A^(q-2)) i j := by
    rw [show q-2=(q-p)+(p-2) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^(q-p)) i r*(A^(p-2)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : f (p-1) ≤ (A^(p-2)) i j := by linarith only [he₁,mul_nonneg hs.le hn]
  apply le_of_mul_le_mul_right _ hb0
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push,
    he₃,hw.2.2.1,mul_le_mul_of_nonneg_left hqm hs.le,mul_le_mul_of_nonneg_right hshift hb0.le]

theorem lastLoop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    1/5*(l a+l b+l c+l d) ≤ s →
    let R := l a+l b+l c+l d
    (A^(q-p)) i i ≤ 6/10*s*R^(q-p-1) := by
  intro hshift
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let r := R⁻¹
  have hc : 0 < r := inv_pos.mpr hr
  have hd' : IsNonnegDiagonalization (r • A) S (fun k => r*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => r * l k) = r • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (r • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hn (m : ℕ) (hh : lev S l s (m+1) i j < 0) :
      lev S (fun k => r*l k) (r*s) (m+1) i j < 0 := by
    have heq : lev S (fun k => r*l k) (r*s) (m+1) i j = r^m * lev S l s (m+1) i j := by
      rw [lev,lev,spec_apply,spec_apply,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add,mul_pow,pow_succ r, mul_assoc (r^m), mul_div_assoc (r^m), mul_div_mul_left _ _ hc.ne']
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) hh
  have he : r*l a+r*l b+r*l c+r*l d=1 := by
    rw [← mul_add,← mul_add,← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hsh : 1/5 ≤ r*s := by
    change 1/5*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := lastLoopUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^(q-p)) i i ≤ 6/10*(r*s) at hw
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul] at hw
  unfold r at hw
  rw [inv_pow,← div_eq_inv_mul,
    div_le_iff₀ (pow_pos hr _)] at hw
  refine hw.trans_eq ?_
  calc
    _ = 6/10*(R⁻¹*s)*(R^(q-p-1)*R) := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q-p)]
    _ = _ := by field_simp; rfl

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
lemma loopEdge {x y : Fin 6} {d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ W.A x x ∨ d ≤ W.A y y) (k : ℕ) :
    d^k*W.A x y ≤ (W.A^(k+1)) x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hm := mul_le_mul_of_nonneg_left ih hd
    rcases h with h|h
    · rw [pow_succ' W.A (k+1),Matrix.mul_apply]
      exact (hm.trans (mul_le_mul_of_nonneg_right h (powers_nn W.ha _ _ _))).trans
        (single_le_sum (f:=fun j => W.A x j*(W.A^(k+1)) j y)
          (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ x))
    rw [pow_succ W.A (k+1),Matrix.mul_apply]
    exact (hm.trans ((mul_le_mul_of_nonneg_right h (powers_nn W.ha _ x y)).trans_eq (mul_comm _ _))).trans
      (single_le_sum (f:=fun j => (W.A^(k+1)) x j*W.A j y)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ y))

noncomputable def highTri (i u v t : Fin 6) :=
  ∑ x ∈ ({u,v,t,i} : Finset _), ∑ y ∈ ({u,v,t,i} : Finset _),
    if x=u ∨ x=v ∨ y=u ∨ y=v then W.A i x*W.A x y*W.A y i else 0

lemma highTriBound (i u v t : Fin 6) {d : ℝ} (hd : 0 ≤ d)
    (hu : d ≤ W.A u u) (hv : d ≤ W.A v v) (k : ℕ) :
    d^k*W.highTri i u v t ≤ (W.A^(k+3)) i i := by
  let B : Finset (Fin 6) := {u,v,t,i}
  unfold highTri
  rw [mul_sum,pow_succ' W.A (k+2),Matrix.mul_apply]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun x => W.A i x*(W.A^(k+2)) x i) (subset_univ B)
    (fun _ _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)))
  refine sum_le_sum fun x _ => ?_
  rw [pow_succ W.A (k+1),Matrix.mul_apply,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun y => W.A i x*((W.A^(k+1)) x y*W.A y i)) (subset_univ B)
    (fun _ _ _ => mul_nonneg (W.ha _ _) (mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _))))
  refine sum_le_sum fun y _ => ?_
  split
  next he =>
    have hh : d ≤ W.A x x ∨ d ≤ W.A y y := by
      rcases he with rfl|rfl|rfl|rfl <;> tauto
    linarith only [mul_le_mul_of_nonneg_right (W.loopEdge hd hh k) (mul_nonneg (W.ha i x) (W.ha y i))]
  next =>
    rw [mul_zero]
    exact mul_nonneg (W.ha _ _) (mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _))

lemma highTriCost (i u v t : Fin 6) {R : ℝ} (hr : 0 < R)
    (hu : 89/100*R ≤ W.A u u) (hv : 89/100*R ≤ W.A v v)
    {q : ℕ} (hq : 4 ≤ q) (hm : q ≤ 8) (hw : (W.A^(q-1)) i i ≤ 132/1000*R^(q-1)) :
    W.highTri i u v t ≤ 211/1000*R^3 := by
  let k := q-4
  have hk : k ≤ 4 := by unfold k; omega
  have he : q-1=k+3 := by unfold k; omega
  rw [he] at hw
  have hs : (132/1000:ℝ) ≤ (89/100:ℝ)^k*(211/1000) := by interval_cases k <;> norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (89/100*R)^k)
  refine ((W.highTriBound i u v t (by positivity) hu hv k).trans hw).trans ?_
  rw [mul_pow,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (pow_nonneg hr.le k) (pow_nonneg hr.le 3))]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

set_option maxHeartbeats 1600000 in
lemma loopTrace (i u v t : Fin 6) (huv : u ≠ v) (hut : u ≠ t) (hui : u ≠ i)
    (hvt : v ≠ t) (hvi : v ≠ i) (hti : t ≠ i) :
    let B : Finset (Fin 6) := {u,v,t,i}
    let P : Finset (Fin 6) := {u,v,t}
    W.triSum B B B ≤ W.triSum P P P +
      3*(W.highTri i u v t + (W.A i i+W.A t t)*(W.A i t*W.A t i))+W.A i i^3 := by
  intro B P
  simp [triSum,highTri,B,P,huv,hut,hui,hvt,hvi,hti,huv.symm,hut.symm,hui.symm,
    hvt.symm,hvi.symm]
  linarith only [mul_nonneg (W.ha i i) (mul_nonneg (W.ha i u) (W.ha u i)),
    mul_nonneg (W.ha i i) (mul_nonneg (W.ha i v) (W.ha v i))]

lemma loopSquare (i u v t : Fin 6) (huv : u ≠ v) (hut : u ≠ t) (hui : u ≠ i)
    (hvt : v ≠ t) (hvi : v ≠ i) (hti : t ≠ i) :
    W.A u u^2+W.A v v^2+W.A t t^2+2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u)+
      W.A i i^2+2*(W.A i t*W.A t i) ≤ (W.A^2).trace := by
  let B : Finset (Fin 6) := {u,v,t,i}
  have hh : (∑ r ∈ B, ∑ j ∈ B, W.A r j*W.A j r) ≤ (W.A^2).trace := by
    change _ ≤ ∑ r, (W.A^2) r r
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => powers_nn W.ha _ _ _))
    refine sum_le_sum fun r _ => ?_
    rw [sq,Matrix.mul_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  simp [B,huv,hut,hui,hvt,hvi,hti] at hh
  linarith only [hh,mul_nonneg (W.ha i u) (W.ha u i),mul_nonneg (W.ha i v) (W.ha v i)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma loopCube (h : W.Spectral R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    (∑ i ∈ (W.innerSet t).erase (W.v 2), (W.A^3) i i) ≤ R^3/8 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have h2 := W.v_in 2 (by decide)
  have hi : W.v 2 ∈ W.innerSet t :=
    mem_erase.mpr ⟨fun e => W.near hn (e ▸ h2), mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)⟩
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
  linarith only [hy]

set_option maxHeartbeats 800000 in
lemma loopDet (h : W.Spectral R ρ) (hd : W.InnerBound R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hw : (W.A^(q-1)) (W.v 2) (W.v 2) ≤ 132/1000*R^(q-1)) :
    0 < W.detOut u v t := by
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hti : t ≠ i := fun e => W.near hn (e.symm ▸ W.v_in 2 (by decide))
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  have h4 : 4 ≤ q := by
    have h3 : q ≠ 3 := by
      rintro rfl
      exact W.near (W.v_in 2 (by decide)) (show W.v 2 ∈ W.N 3 from he ▸ W.v_in 3 (by decide))
    omega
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

  have he'' : ((W.innerSet t).erase i)ᶜ = {u,v,t,i} := by
    ext j
    have hh : j ∈ (W.innerSet t)ᶜ ↔ j ∈ ({u,v,t} : Finset _) := by rw [he']
    simp only [mem_compl,mem_insert,mem_singleton,mem_erase] at hh ⊢
    by_cases hji : j = i
    · simp [hji]
    simp only [ne_eq,hji,not_false_eq_true,true_and,or_false]
    exact hh
  have ha := W.highOutside h le_rfl hq hm he hb hu
  have hc := W.highOutside h le_rfl hq hm he hb hv
  have hg := hd (ha.trans (h.diag u)) _ hmass
  have hl := W.triCut ((W.innerSet t).erase i)
  rw [he''] at hl
  have hC := W.highTriCost i u v t h.pos ha hc h4 hm hw
  have hB := W.loopCube h hq hm he ht hn
  let T := W.A u u+W.A v v+W.A t t
  have hp : 0 ≤ T := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hi' : W.A i i ≤ 36/100*R := by
    have ht' := W.suffix_cost 2
    have hh := single_le_sum (f:=fun j => W.A j j) (fun j _ => W.ha j j) hi
    by_contra! hz
    have heq : 36/100*R ≤ ∑ m ∈ Icc 2 8, W.D m := hz.le.trans (hh.trans ht')
    have hr := h.pos
    linarith only [h.thin 2 q le_rfl hq hm he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) heq 2,sq_nonneg R]
  have hh : W.A i i+W.A t t ≤ T := by unfold T; linarith only [hi',ha,W.ha v v,h.pos]
  have hiT : W.A i i ≤ T := by linarith only [hh,W.ha t t]
  have h1 := mul_le_mul_of_nonneg_left (W.loopSquare i u v t huv hut hui hvt hvi hti) hp
  have h2 := mul_le_mul_of_nonneg_right hh (mul_nonneg (W.ha i t) (W.ha t i))
  have h3 := mul_le_mul_of_nonneg_right hiT (sq_nonneg (W.A i i))
  unfold T at h1 h2 h3
  linarith only [hg,hl,hB,hC,W.triFormula u v t huv hut hvt,h1,h2,h3,
    W.loopTrace i u v t huv hut hui hvt hvi hti,pow_pos h.pos 3,pow_nonneg (W.ha i i) 3]
end NLA.Statements.MF15.Eight
