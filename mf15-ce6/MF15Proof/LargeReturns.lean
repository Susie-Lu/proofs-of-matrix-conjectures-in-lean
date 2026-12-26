import MF15Proof.DuoBounds

/-! Compare gains and losses for short and long returns at large shift. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure Duo (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  mid : W.MidCost R
  fine : W.FineCost R
  four : W.FourCost R
  det : W.InnerBound R ρ
  cost : W.AllCost R
  hs : 4/5*R ≤ W.s
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
  hu1 : u ∈ W.N 1
  hv2 : v ∈ W.N 2
  h1 : W.N 1 ⊆ {u,t}
  h2 : W.N 2 ⊆ {v,W.v 2}

namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma card : (W.suffix 2).card = 4 := (W.twoShape (W.suffix_card D.spec le_rfl D.hq D.hm D.he)).1

lemma hut : u ≠ t := fun e => D.hu (e.symm ▸ D.ht)
lemma hvt : v ≠ t := fun e => D.hv (e.symm ▸ D.ht)
lemma hi : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
lemma hui : u ≠ W.v 2 := fun e => D.hu (e.symm ▸ D.hi)
lemma hvi : v ≠ W.v 2 := fun e => D.hv (e.symm ▸ D.hi)
lemma hit : W.v 2 ≠ t := fun e => W.near D.hn (e ▸ W.v_in 2 (by decide))
lemma hiq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
lemma up : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp D.hu1)
lemma vp : 0 < -W.col8 1 t := neg_pos.mpr (W.inN.mp D.hn)
lemma zp : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp D.hv2)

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

lemma eff :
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
    (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs D.up D.vp
    (D.spec.diag u) (D.spec.diag v) (lt_of_lt_of_le (by positivity) D.diag) D.pair ?_ ?_ D.zp ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

lemma gain : W.s*(W.A u u+W.A v v-ρ)*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v :=
  W.triGain D.spec D.square D.mid D.det D.hs D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv

lemma after (j : Fin 6) : W.s*(-W.col8 1 j) ≤ W.col8 2 j := by
  unfold col8
  linarith only [lev_pair W.hd W.hs 2 j W.j,powers_nn W.ha 2 j W.j]

lemma high : 89/100*R+W.s ≤ W.A u u := by
  linarith only [D.diag,D.eff.2.2.2.2.1,W.ha t t]

lemma pay {m : ℝ} (hm : W.duoCase R m t) :
    W.s*m*(-W.col8 1 t)+374/1000*R^2*(W.A t u*(-W.col8 1 u)) ≤
    W.A t u*(W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  obtain ⟨hh,hh',hD,hK,-,hz,-⟩ := D.eff
  have hB := W.duoData D.spec D.mid D.fine D.hs D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv hm
  have hr := D.spec.pos
  have hm0 : 0 ≤ m := by rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> positivity
  have hm' : m ≤ (W.A u u+W.A v v-ρ)^2 := by
    have hh0 := pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) D.diag 2
    rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> linarith only [hh0,sq_nonneg R]
  have hg := D.gain
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  refine reserveFee (W.ha u u) (W.ha v u) (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs D.vp D.up D.zp hr D.hs D.diag (by linarith only [D.spec.diag v])
    hm0 hm' hg hB (D.after t) hh hh' hD ?_ hz
  have hp := (lt_of_lt_of_le (by positivity : 0 < 89/100*R) (D.diag.trans hh))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (add_nonneg W.hs.le (W.ha _ _)) D.vp.le)) hp.le).trans hK

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma diag2 : (W.A^2) (W.v 2) (W.v 2) ≤ 85/1000*R^2 :=
  (D.mid D.hs _ 2 q le_rfl D.hq D.hm (W.v_in 2 (by decide)) D.hiq).1

lemma fourCost (hq : 5 ≤ q) : (W.A^4) (W.v 2) (W.v 2) ≤ 304/1000*R^4 := by
  linarith only [D.four D.hs _ 2 q le_rfl hq D.hm (W.v_in 2 (by decide)) D.hiq]

lemma walk4 (j k l : Fin 6) :
    let i := W.v 2
    W.A i j*W.A j k*W.A k l*W.A l i ≤ (W.A^4) i i := by
  intro i
  have hh := single_le_sum (f:=fun r => (W.A^2) i r*(W.A^2) r i)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ k)
  rw [← Matrix.mul_apply,← pow_add] at hh
  linarith only [hh,mul_le_mul (square_edge W.ha i j k) (square_edge W.ha k l i)
    (mul_nonneg (W.ha _ _) (W.ha _ _)) (powers_nn W.ha _ _ _)]

lemma low (j : Fin 6) (n : ℕ) :
    -(W.A^n) j u*(-W.col8 1 u) - (W.A^n) j t*(-W.col8 1 t) ≤ W.col8 (1+n) j := by
  have hh := pair_lower (fun r => (W.A^n) j r * W.col8 1 r) u t D.hut (fun r hu ht =>
    mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h' => by
      have hi := D.h1 (W.inN.mpr h')
      simp [hu,ht] at hi))
  unfold col8 at *
  rw [← Matrix.mul_apply,← W.lev_long] at hh
  rw [show 1+n+1=1+1+n by omega]
  linarith only [hh]

lemma lossI :
    let i := W.v 2
    W.X 2 ≤ W.A i u*(-W.col8 1 u)+W.A i t*(-W.col8 1 t) := by
  intro i
  have hh := D.low i 1
  rw [pow_one] at hh
  change -W.col8 2 i ≤ _
  change _ ≤ W.col8 2 i at hh
  linarith only [hh]

lemma nearCost (hq : q = 4) : (W.A^3) (W.v 2) (W.v 2) ≤ 675/10000*R^3 := by
  let i := W.v 2
  let f := fun m => lev W.S W.l W.s m i W.j
  have hh : f 5 < 0 := W.inN.mp (show i ∈ W.N 4 from hq ▸ D.hiq)
  have hn : f 3 < 0 := W.neg 2 (by decide)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.spec.quart
  obtain ⟨h1,-,h3,-⟩ := midLocal W.ha W.hd W.hl W.hs i W.j (p:=2) (q:=4) le_rfl (by decide)
    hn hh a b c d hab hac had hbc hbd hcd (hR ▸ D.hs)
  rw [← hR] at h1 h3
  change 6*f 2 ≤ R*(108/100*f 1) at h1
  change 16*f 4 ≤ R^3*(108/100*f 1) at h3
  have pair (m) : f (m+1)+W.s*f m = (W.A^m) i W.j := lev_pair W.hd W.hs m i W.j
  have h2 : 0 < f 2 := pos_of_mul_pos_right
    (by linarith only [hn,pair 2,powers_nn W.ha 2 i W.j] : 0 < W.s*f 2) W.hs.le
  have h0 : 0 < f 1 := pos_of_mul_pos_right
    (by linarith only [h1,h2] : 0 < R*f 1) D.spec.pos.le
  have hp := single_le_sum (f:=fun r => (W.A^3) i r*(W.A^1) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add] at hp
  change (W.A^3) i i ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos W.hs h0)
  have hx : W.s*f 1 ≤ (W.A^1) i W.j := by linarith only [pair 1,h2]
  linarith only [hp,mul_le_mul_of_nonneg_left hx (powers_nn W.ha 3 i i),hh,pair 4,
    mul_le_mul_of_nonneg_left h3 W.hs.le]

lemma fee :
    let i := W.v 2
    W.A t u*W.A u i*W.A i t ≤ 18/100*R^3 := by
  intro i
  have hr := D.spec.pos
  by_cases hq : 5 ≤ q
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 169/100*R)
    have ha : 169/100*R ≤ W.A u u := by linarith only [D.high,D.hs]
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg (W.ha t u)
      (W.ha u i)) (W.ha i t)),D.walk4 t u u,D.fourCost hq,pow_nonneg hr.le 4]
  have hq' : q = 4 := by
    have hn : q ≠ 3 := by rintro rfl; exact W.near (W.v_in 2 (by decide)) D.hiq
    have hh := D.hq
    omega
  have hh := single_le_sum (f:=fun r => W.A i r*(W.A^2) r i)
      (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ t)
  rw [← Matrix.mul_apply,← pow_succ'] at hh
  have hc : (W.A^3) i i ≤ 675/10000*R^3 := D.nearCost hq'
  linarith only [hh,mul_le_mul_of_nonneg_left (square_edge W.ha t u i) (W.ha i t),
    hc,pow_nonneg hr.le 3]

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma duoPay {R V U g Q a X f Y s loss : ℝ} (hr : 0 < R) (hv : 0 < V) (hu : 0 < U)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hy : 0 ≤ Y) (hs : 4/5*R ≤ s)
    (ha : 89/100*R+s ≤ a) (hx : s*U ≤ X)
    (hx' : 71/100*R^2*V ≤ g*X)
    (hl : loss ≤ 18/100*R^3*V+85/1000*R^2*(g*U))
    (hQ : g*(a*X+f*Y)-loss ≤ g*Q) :
    391/1000*R^3*V+1/2*R^2*(g*U) ≤ g*Q := by
  have hs0 : 0 ≤ s := (by positivity : 0 ≤ 4/5*R).trans hs
  have hx0 : 0 ≤ X := (mul_nonneg hs0 hu.le).trans hx
  have hux : 4/5*R*U ≤ X := (mul_le_mul_of_nonneg_right hs hu.le).trans hx
  linarith only [hQ,hl,mul_le_mul_of_nonneg_right ha (mul_nonneg hg hx0),
    mul_le_mul_of_nonneg_left hx' (show 0 ≤ 89/100*R by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul hs hux (by positivity) hs0) hg,
    mul_nonneg hg (mul_nonneg hf hy),mul_nonneg (sq_nonneg R) (mul_nonneg hg hu.le),
    mul_nonneg (pow_nonneg hr.le 3) hv.le]

namespace Duo

variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma outer : 71/100*R^2*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v :=
  W.outerGain D.spec D.square D.mid D.det D.hs D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv

lemma gX : 71/100*R^2*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u := by
  have hh : W.col8 2 v < 0 := W.inN.mp D.hv2
  linarith only [D.outer,mul_nonpos_of_nonneg_of_nonpos (W.ha t v) hh.le]

lemma gp : 0 < W.A t u := by
  have hr := D.spec.pos
  have hv := D.vp
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) D.gX) ((mul_pos W.hs D.up).le.trans (D.after u))

lemma keep :
    let i := W.v 2
    W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t-
      W.A u i*W.X 2 ≤ W.col8 3 u := by
  intro i
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
    (subset_univ ({u,t,v,i} : Finset _)) (fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr
        (mem_insert.mpr (.inr (mem_insert.mpr (.inr (D.h2 (W.inN.mpr h'))))))))
  have hui : u ≠ i := D.hui
  have hit : i ≠ t := D.hit
  rw [sum_insert (by simp [D.hut,D.huv,hui] : u ∉ ({t,v,i} : Finset _)),
    sum_insert (by simp [D.hvt.symm,hit.symm] : t ∉ ({v,i} : Finset _)),sum_pair D.hvi] at hh
  change _ - W.A u i*(-W.col8 2 i) ≤ _
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

lemma loss :
    W.A t u*W.A u (W.v 2)*W.X 2 ≤ 18/100*R^3*(-W.col8 1 t)+85/1000*R^2*(W.A t u*(-W.col8 1 u)) := by
  have hh := (square_edge W.ha (W.v 2) u (W.v 2)).trans D.diag2
  linarith only [mul_le_mul_of_nonneg_left D.lossI (mul_nonneg (W.ha t u) (W.ha u (W.v 2))),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (W.ha t u) D.up.le),mul_le_mul_of_nonneg_right D.fee D.vp.le]

lemma save {m : ℝ} (hm : W.duoCase R m t) :
    (W.s*m-18/100*R^3)*(-W.col8 1 t) ≤
    W.A t u*(W.col8 3 u-1/4*R^2*(-W.col8 1 u)) := by
  linarith only [D.pay hm,D.loss,mul_le_mul_of_nonneg_left D.keep (W.ha t u),
    mul_nonneg (sq_nonneg R) (mul_nonneg (W.ha t u) D.up.le)]

lemma thirdU : 1/4*R^2*(-W.col8 1 u) ≤ W.col8 3 u := by
  have hh := D.save (m:=23/100*R^2) (.inr ⟨D.hs,rfl⟩)
  have h' : 0 ≤ W.s*(23/100*R^2)-18/100*R^3 := by
    linarith only [mul_le_mul_of_nonneg_right D.hs (sq_nonneg R),pow_pos D.spec.pos 3]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((mul_nonneg h' D.vp.le).trans hh) D.gp)

lemma extraU (hb : W.A t t ≤ 15/100*R) :
    64/1000*R^3*(-W.col8 1 t) ≤ W.A t u*(W.col8 3 u-1/4*R^2*(-W.col8 1 u)) := by
  refine le_trans ?_ (D.save (m:=32/100*R^2) (.inl ⟨hb,rfl⟩))
  apply mul_le_mul_of_nonneg_right _ D.vp.le
  linarith only [mul_le_mul_of_nonneg_right D.hs (sq_nonneg R),pow_pos D.spec.pos 3]

lemma longU : 391/1000*R^3*(-W.col8 1 t)+1/2*R^2*(W.A t u*(-W.col8 1 u)) ≤
    W.A t u*(W.col8 3 u+W.A u v*(-W.col8 2 v)) := by
  refine duoPay D.spec.pos D.vp D.up (W.ha t u) (W.ha u t)
    ((mul_pos W.hs D.vp).le.trans (D.after t)) D.hs D.high (D.after u) D.gX D.loss ?_
  linarith only [mul_le_mul_of_nonneg_left D.keep (W.ha t u)]

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma keepT :
    71/100*R^2*(-W.col8 1 t) - W.A t (W.v 2)*W.X 2 ≤ W.col8 3 t := by
  let i := W.v 2
  have hui : u ≠ i := D.hui
  have hvi : v ≠ i := D.hvi
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A t r*W.col8 2 r)
    (subset_univ ({u,v,i} : Finset _)) (fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr
        (mem_insert.mpr (.inr (D.h2 (W.inN.mpr h'))))))
  rw [sum_insert (by simp [D.huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi] at hh
  have hsum : (∑ r, W.A t r*W.col8 2 r) = W.col8 3 t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  change _ - W.A t i*(-W.col8 2 i) ≤ _
  linarith only [hh,hsum,D.outer]

lemma repeated {j : Fin 6} (hj : j ∈ W.suffix 2) (hne : j ≠ t) (hn : j ∈ W.N 3) :
    ∃ r, 3 < r ∧ r ≤ 8 ∧ j ∈ W.N r := by
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨hne,hj⟩)
  have ha' : a ≠ 2 := by
    rintro rfl
    exact W.near (show j ∈ W.N 2 from ea ▸ W.v_in 2 (by decide)) hn
  exact ⟨b,by omega,hb,eb ▸ W.v_in b hb⟩

lemma other (j : Fin 6) (hu : j ≠ u) (ht : j ≠ t) :
    0 ≤ W.col8 3 j + (675/10000*R^2)*W.col8 1 j := by
  have h1 : 0 ≤ W.col8 1 j := le_of_not_gt fun h' => by
    have hn := D.h1 (W.inN.mpr h')
    simp [hu,ht] at hn
  by_cases hn : j ∈ W.N 3
  · have hj : j ∈ W.suffix 2 := by
      by_contra hj
      have he := mem_compl.mpr hj
      rw [D.outside,mem_insert,mem_singleton] at he
      exact W.near (show j ∈ W.N 2 from (he.resolve_left hu).symm ▸ D.hv2) hn
    obtain ⟨r,hr,_,hnr⟩ := D.repeated hj ht hn
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.spec.quart
    have hh := (midLocal W.ha W.hd W.hl W.hs j W.j (by decide : 2 ≤ 3) hr (W.inN.mp hn)
      (W.inN.mp hnr) a b c d hab hac had hbc hbd hcd (hR ▸ D.hs)).2.1
    rw [← hR] at hh
    change 16*(-W.col8 3 j) ≤ R^2*(108/100*W.col8 1 j) at hh
    linarith only [hh]
  have h3 : 0 ≤ W.col8 3 j := le_of_not_gt fun h' => hn (W.inN.mpr h')
  positivity

lemma late : 5 ≤ q := by
  have hn : q ≠ 3 := by rintro rfl; exact W.near (W.v_in 2 (by decide)) D.hiq
  have hq := D.hq
  by_contra! hh
  have he : q = 4 := by omega
  let i := W.v 2
  let b := 675/10000*R^2
  have hbad : W.col8 4 i < 0 := W.inN.mp (show i ∈ W.N 4 from he ▸ D.hiq)
  have hsum (m) : ∑ j, W.A i j*W.col8 m j = W.col8 (m+1) i := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have hl := pair_lower (fun j => W.A i j*(W.col8 3 j+b*W.col8 1 j)) u t D.hut
    (fun j hu ht => mul_nonneg (W.ha i j) (D.other j hu ht))
  have hsum' : ∑ j, W.A i j*(W.col8 3 j+b*W.col8 1 j) =
      W.col8 4 i+b*W.col8 2 i := by
    simp_rw [mul_add, mul_left_comm (W.A i _) b, sum_add_distrib, ← mul_sum,hsum]
  rw [hsum'] at hl
  have hi : W.X 2 = -W.col8 2 i := rfl
  have hc : W.A i t*W.A t i ≤ 85/1000*R^2 := (square_edge W.ha i t i).trans D.diag2
  have hT : 71/100*R^2*(-W.col8 1 t) - W.A t i*W.X 2 ≤ W.col8 3 t := D.keepT
  have hx : W.X 2 ≤ W.A i u*(-W.col8 1 u)+W.A i t*(-W.col8 1 t) := D.lossI
  unfold b at hl
  linarith only [hl,hbad,mul_le_mul_of_nonneg_left D.thirdU (W.ha i u),
    mul_le_mul_of_nonneg_left hT (W.ha i t),mul_le_mul_of_nonneg_right hc (W.xp 2 (by decide)).le,
    mul_le_mul_of_nonneg_left hx (sq_nonneg R),congrArg (fun y => R^2*y) hi,
    mul_nonneg (sq_nonneg R) (mul_nonneg (W.ha i t) D.vp.le),
    mul_nonneg (sq_nonneg R) (W.xp 2 (by decide)).le]

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma ratio :
    (15/10*R^2)*(-W.col8 1 u) ≤ W.A u v*W.A v t*(-W.col8 1 t) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ D.up.le) D.eff.2.2.2.2.2.2
  have hr := D.spec.pos
  have hc : 89/100*R ≤ W.A v v := by linarith only [D.diag,D.spec.diag u]
  have hp := hc.trans (D.spec.diag v)
  linarith only [D.pair,mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t),
    mul_le_mul hp D.diag (by positivity) ((by positivity : 0 ≤ 89/100*R).trans hp),
    mul_le_mul D.hs hc (by positivity) W.hs.le, sq_nonneg R]

lemma thirdT : 42/100*R^2*(-W.col8 1 t) ≤ W.col8 3 t := by
  let i := W.v 2
  have hr := D.spec.pos
  have hh : W.A i u*W.A t i*(-W.col8 1 u) ≤ 205/1000*R^2*(-W.col8 1 t) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 15/10*R^2)
    have hl : W.A i u*W.A u v*W.A v t*W.A t i ≤ 304/1000*R^4 :=
      (D.walk4 u v t).trans (D.fourCost D.late)
    linarith only [mul_le_mul_of_nonneg_left D.ratio (mul_nonneg (W.ha i u) (W.ha t i)),
      mul_le_mul_of_nonneg_right hl D.vp.le,mul_nonneg (pow_nonneg hr.le 4) D.vp.le]
  have hc : W.A i t*W.A t i ≤ 85/1000*R^2 := (square_edge W.ha i t i).trans D.diag2
  have hT : 71/100*R^2*(-W.col8 1 t) - W.A t i*W.X 2 ≤ W.col8 3 t := D.keepT
  have hx : W.X 2 ≤ W.A i u*(-W.col8 1 u)+W.A i t*(-W.col8 1 t) := D.lossI
  linarith only [hh,hT,mul_le_mul_of_nonneg_left hx (W.ha t i),mul_le_mul_of_nonneg_right hc D.vp.le]

lemma et : W.v 3 ≠ t := by
  intro e
  have hn : W.col8 3 t < 0 := W.inN.mp (e ▸ W.v_in 3 (by decide))
  have hv := D.vp
  exact hn.not_ge ((by positivity : 0 ≤ 42/100*R^2*(-W.col8 1 t)).trans D.thirdT)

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
  · have hu := D.up
    exact hneg.not_ge ((by positivity : 0 ≤ 1/4*R^2*(-W.col8 1 j)).trans D.thirdU)
  exact W.near D.hv2 hn

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma cap :
    let e := W.v 3
    W.X 3 ≤ (W.A^2) e u*(-W.col8 1 u)+(W.A^2) e t*(-W.col8 1 t) := by
  intro e
  have hl := D.low e 2
  change _ ≤ W.col8 3 e at hl
  change -W.col8 3 e ≤ _
  linarith only [hl]

lemma bad {L : ℕ} {j : Fin 6} (huj : u ≠ j) (hej : W.v 3 ≠ j) (hn : W.v 3 ∈ W.N (3+L)) :
    let e := W.v 3
    (W.A^L) e u*W.col8 3 u+(W.A^L) e j*W.col8 3 j < (W.A^L) e e*W.X 3 := by
  intro e
  have heu : e ≠ u := D.eu
  have hneg : (∑ i, (W.A^L) e i * W.col8 3 i) < 0 := by
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 3+1+L=3+L+1 by omega]
    exact W.inN.mp hn
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun i => (W.A^L) e i * W.col8 3 i)
    (subset_univ ({e,u,j} : Finset _)) (fun i _ hi =>
      mul_nonneg (powers_nn W.ha _ _ _) (D.nn i (fun eq => hi (mem_insert.mpr (Or.inl eq)))))
  change e ≠ j at hej
  rw [sum_insert (by simp [heu,hej] : e ∉ ({u,j} : Finset _)),sum_pair huj] at hh
  change _ < _*(-W.col8 3 e)
  linarith only [hh,hneg]

lemma noFive (hn : W.v 3 ∈ W.N 5) : False := by
  let e := W.v 3
  have hc : 4*(W.A^2) e e ≤ R^2 :=
    D.cost e 3 5 le_rfl (by decide) (by decide) (W.v_in 3 (by decide)) hn
  have ht : 1/4*R^2*(-W.col8 1 t) ≤ W.col8 3 t := by
    linarith only [D.thirdT,mul_nonneg (sq_nonneg R) D.vp.le]
  linarith only [D.bad (L:=2) D.hut D.et hn,mul_le_mul_of_nonneg_right hc (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left D.cap (sq_nonneg R),
    mul_le_mul_of_nonneg_left ht (powers_nn W.ha 2 (W.v 3) t),
    mul_le_mul_of_nonneg_left D.thirdU (powers_nn W.ha 2 (W.v 3) u)]

omit D in
lemma loop (j k : Fin 6) (L : ℕ) :
    (W.A^L) (W.v 3) j * W.A j k ≤ (W.A^(L+1)) (W.v 3) k := by
  rw [pow_succ,Matrix.mul_apply]
  exact single_le_sum (f:=fun r => (W.A^L) (W.v 3) r*W.A r k)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ j)

lemma noSix (hn : W.v 3 ∈ W.N 6) : False := by
  let e := W.v 3
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.spec.quart
  have hc : 16*(W.A^3) e e ≤ R^3 := by
    rw [hR]
    exact cube_cost W.ha W.hd W.hl W.hs e W.j (p:=3) le_rfl (by decide : 3 < 6)
      (W.neg 3 (by decide)) (W.inN.mp hn) a b c d hab hac had hbc hbd hcd
  have hr := D.spec.pos
  have hh : R/4 ≤ W.A u u := by linarith only [D.high,hr,W.hs]
  have hu : (W.A^2) e u*(R^3/16*(-W.col8 1 u)) ≤
      (W.A^3) e u*(1/4*R^2*(-W.col8 1 u)) := by
    have h' := (mul_le_mul_of_nonneg_left hh (powers_nn W.ha 2 e u)).trans (loop (W:=W) u u 2)
    linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg (sq_nonneg R) D.up.le)]
  have hp : (W.A^2) e t*(R^3/16*(-W.col8 1 t)) ≤
      (W.A^3) e u*(W.col8 3 u-1/4*R^2*(-W.col8 1 u))+(W.A^3) e t*W.col8 3 t := by
    rcases le_total (W.A t t) (15/100*R) with hb|hb
    · have h' := D.extraU hb
      linarith only [mul_le_mul_of_nonneg_left h' (powers_nn W.ha 2 e t),
        mul_le_mul_of_nonneg_right (loop (W:=W) t u 2) (sub_nonneg.mpr D.thirdU),
        mul_nonneg (powers_nn W.ha 3 e t) (D.nn t D.et.symm),
        mul_nonneg (powers_nn W.ha 2 e t) (mul_nonneg (pow_nonneg hr.le 3) D.vp.le)]
    have h' : R^3/16*(-W.col8 1 t) ≤ W.A t t*W.col8 3 t := by
      have hv := D.vp
      linarith only [mul_le_mul hb D.thirdT (by positivity) (W.ha t t),
        mul_nonneg (pow_nonneg hr.le 3) hv.le]
    linarith only [mul_le_mul_of_nonneg_left h' (powers_nn W.ha 2 e t),
      mul_le_mul_of_nonneg_right (loop (W:=W) t t 2) (D.nn t D.et.symm),
      mul_nonneg (powers_nn W.ha 3 e u) (sub_nonneg.mpr D.thirdU)]
  linarith only [D.bad (L:=3) D.hut D.et hn,mul_le_mul_of_nonneg_right hc (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left D.cap (pow_nonneg hr.le 3),hu,hp]

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Duo
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Duo R ρ q t u v)
include D

lemma noLong {r : ℕ} (hr : 7 ≤ r) (hm : r ≤ 8) (hn : W.v 3 ∈ W.N r) : False := by
  let e := W.v 3
  let k := r-7
  let d := 4/5*R
  have hR := D.spec.pos
  have hd : 0 < d := by unfold d; positivity
  have hk : k ≤ 1 := by unfold k; omega
  have hr' : 3+(4+k)=r := by unfold k; omega
  have hbad := D.bad (L:=4+k) D.huv D.ev (hr'.symm ▸ hn)
  have hdu : d ≤ W.A u u := by unfold d; linarith only [D.high,hR,W.hs]
  let P := (W.A^(3+k)) e u
  let Q := W.col8 3 u+W.A u v*(-W.col8 2 v)
  have hP : 0 ≤ P := powers_nn W.ha _ _ _
  have hpu : d^k*((W.A^2) e t*W.A t u) ≤ P := W.laterPath t e u d hd.le hdu k
  have hpp : d^k*((W.A^2) e u*d) ≤ P :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (powers_nn W.ha 2 e u))
      (pow_nonneg hd.le k)).trans (W.laterPath u e u d hd.le hdu k)
  have hv' : d*(-W.col8 2 v) ≤ W.col8 3 v := by
    have hh : W.col8 3 v + W.s*W.col8 2 v = (W.A^3) v W.j := lev_pair W.hd W.hs 3 v W.j
    have hn' : W.col8 2 v < 0 := W.inN.mp D.hv2
    unfold d
    linarith only [hh,powers_nn W.ha 3 v W.j,mul_le_mul_of_nonpos_right D.hs hn'.le]
  have hl : d*P*Q < (W.A^(4+k)) e e*W.X 3 := by
    have hu : P*d ≤ (W.A^(4+k)) e u := by
      rw [show 4+k=3+k+1 by omega]
      exact (mul_le_mul_of_nonneg_left hdu hP).trans (loop (W:=W) u u (3+k))
    have hv : P*W.A u v ≤ (W.A^(4+k)) e v := by
      rw [show 4+k=3+k+1 by omega]
      exact loop (W:=W) u v (3+k)
    change (W.A^(4+k)) e u*W.col8 3 u+(W.A^(4+k)) e v*W.col8 3 v < _ at hbad
    unfold Q
    linarith only [hbad,mul_le_mul_of_nonneg_right hu (D.nn u D.eu.symm),
      mul_le_mul hv hv' (mul_nonneg hd.le D.zp.le) (powers_nn W.ha _ _ _)]
  have hscale : R^(4+k) ≤ 4*d^k*d*(391/1000*R^3) := by
    have hh : (1:ℝ) ≤ 4*(4/5:ℝ)^k*(4/5)*(391/1000) := by
      interval_cases k <;> norm_num
    unfold d
    rw [mul_pow,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hR.le 4) (pow_nonneg hR.le k))]
  have hcost : 4*(W.A^(4+k)) e e ≤ 4*d^k*d*(391/1000*R^3) := by
    have hh := D.cost e 3 r le_rfl (by omega) hm (W.v_in 3 (by decide)) hn
    rw [show r-3=4+k by omega] at hh
    exact hh.trans hscale
  have hlow : d^k*(391/1000*R^3)*W.X 3 ≤ P*Q := by
    have hg := D.gp
    have hx : 391/1000*R^3 ≤ d*(1/2*R^2) := by
      unfold d
      linarith only [pow_pos hR 3]
    have hu : d^k*(391/1000*R^3)*((W.A^2) e u*(-W.col8 1 u)) ≤
        P*(1/2*R^2*(-W.col8 1 u)) := by
      have hp := powers_nn W.ha 2 e u
      have hU := D.up
      linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ d^k*((W.A^2) e u*(-W.col8 1 u))),
        mul_le_mul_of_nonneg_right hpp (by positivity : 0 ≤ 1/2*R^2*(-W.col8 1 u))]
    have ht := mul_le_mul_of_nonneg_right hpu (mul_nonneg
      (by positivity : 0 ≤ 391/1000*R^3) D.vp.le)
    have hh : W.X 3 ≤ (W.A^2) e u*(-W.col8 1 u)+(W.A^2) e t*(-W.col8 1 t) := D.cap
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ d^k*(391/1000*R^3))) ?_
    apply le_of_mul_le_mul_left _ hg
    unfold Q
    linarith only [ht,mul_le_mul_of_nonneg_left hu hg.le,mul_le_mul_of_nonneg_left D.longU hP]
  linarith only [hl,mul_le_mul_of_nonneg_left hlow hd.le,
    mul_le_mul_of_nonneg_right hcost (W.xp 3 (by decide)).le]

lemma impossible : False := by
  obtain ⟨r,hr,hm,hn⟩ := D.again
  have h4 : r ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hn
  have h5 : r ≠ 5 := by rintro rfl; exact D.noFive hn
  have h6 : r ≠ 6 := by rintro rfl; exact D.noSix hn
  exact D.noLong (by omega) hm hn

end Duo
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma noLargeRepeat (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ) (hw : W.AllShiftCost R)
    (ha : W.AllCost R) (hf : W.FineCost R) (h4 : W.FourCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    False := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨t,hn,ht⟩ := W.noHighStart h ha hw hf hs hq hm he
  have h1 := W.triFinish h hj hc hd hw ha hf hs hq hm he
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
  have hout (r) (hr : r ∈ W.N 1) (hne : r ≠ t) : r ∉ W.suffix 2 := by
    intro hrs
    rcases (W.innerFill hb ht hn r hrs).1 1 hr with ⟨e,_⟩|⟨_,e⟩
    · omega
    contradiction
  obtain ⟨u,hu,hut⟩ := exists_mem_ne h1 t
  have hu' := hout u hu hut
  have huv : u ≠ v := fun e => W.near hu (e.symm ▸ hv)
  have hset : (W.suffix 2)ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu')
      (singleton_subset_iff.mpr (mem_compl.mpr hv'))) ?_
    rw [card_compl,hb,card_pair huv]; decide
  have hs1 : W.N 1 ⊆ {u,t} := by
    intro r hr
    by_cases hh : r = t
    · simp [hh]
    have hh' := mem_compl.mpr (hout _ hr hh)
    rw [hset,mem_insert,mem_singleton] at hh'
    exact mem_insert.mpr (.inl (hh'.resolve_right fun e => W.near hr (e.symm ▸ hv)))
  exact Duo.impossible (show W.Duo R ρ q t u v from
    ⟨h,hj,hc,hf,h4,hd,ha,hs,hq,hm,he,ht,hn,huv,hu',hv',hu,hv,hs1,h2⟩)

lemma duoAt {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u) :
    let R := ∑ i ∈ (univ.erase z).erase u, W.l i
    let ρ := W.l z
    W.Spectral R ρ ∧ W.AllCost R ∧ W.SquareBound R ρ ∧ W.SquareLow R ∧ W.AllShiftCost R ∧ W.FineCost R ∧ W.FourCost R ∧ W.MidCost R ∧ W.InnerBound R ρ := by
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
  dsimp only
  rw [show ∑ i ∈ (univ.erase z).erase u, W.l i = R from hEq]
  have hs := W.twoAt hz hu hu'
  dsimp only at hs
  rw [show ∑ i ∈ (univ.erase z).erase u, W.l i = R from hEq] at hs
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_,?_,?_,?_,?_⟩
  · intro hs i p q hp hq hm hn hh
    have hne : q ≠ p+1 := by rintro rfl; exact W.near hn hh
    exact highCost W.ha W.hd W.hl W.hs _ _ hp hq (by omega) (W.inN.mp hn) (W.inN.mp hh)
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  · intro hs i p q hp hq hm hn hh
    have hne : q ≠ p+1 := by rintro rfl; exact W.near hn hh
    exact fineCost W.ha W.hd W.hl W.hs _ _ hp hq (by omega) (W.inN.mp hn) (W.inN.mp hh)
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  · intro hs i p q hp hq hm hn hh
    have hne : q ≠ p+1 := by rintro rfl; exact W.near hn hh
    exact fourCost W.ha W.hd W.hl W.hs _ _ hp (by omega : p < q) (by omega) (W.inN.mp hn) (W.inN.mp hh)
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  · intro hs i p q hp hq hm hn hh
    have hne : q ≠ p+1 := by rintro rfl; exact W.near hn hh
    exact midCost W.ha W.hd W.hl W.hs _ _ hp hq (by omega) (W.inN.mp hn) (W.inN.mp hh)
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  have he : ∑ i ∈ t, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
  intro hr T hT
  exact W.spectralDet hu (hz u) (fun i hi => hu' i hi) he hr
    (add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _)) hT

lemma duoWitness : ∃ R ρ, W.Spectral R ρ ∧ W.AllCost R ∧ W.SquareBound R ρ ∧ W.SquareLow R ∧ W.AllShiftCost R ∧ W.FineCost R ∧ W.FourCost R ∧ W.MidCost R ∧ W.InnerBound R ρ := by
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ i)
  obtain ⟨u,hu,hu'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  exact ⟨_,_,W.duoAt hz hu hu'⟩

lemma shiftWitness : ∃ R ρ, W.Spectral R ρ ∧ W.AllCost R ∧ W.SquareBound R ρ ∧ W.SquareLow R ∧ W.AllShiftCost R := by
  obtain ⟨r,t,h,ha,hb,hc,hd,-⟩ := W.duoWitness
  exact ⟨r,t,h,ha,hb,hc,hd⟩

lemma repeatSmall {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    W.s < 4/5 * ∑ i ∈ (univ.erase z).erase u, W.l i := by
  by_contra! hs
  obtain ⟨h,ha,hj,-,hw,hf,h4,hc,hd⟩ := W.duoAt hz hu hu'
  exact W.noLargeRepeat h hj hc hd hw ha hf h4 hs hq hm he

end NLA.Statements.MF15.Eight
