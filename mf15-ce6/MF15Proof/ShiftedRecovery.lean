import MF15Proof.PairedRecovery

/-! Propagate a return estimate along consecutive singleton layers. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma slidePay {m : ℕ}
    (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) (hb : W.A t t ≤ 15/100*R)
    (hd : (ρ+W.s)*(R^2/6) < W.detOut u v t) :
    R^2/6*(-W.col8 (m+1) t) < W.A t u*W.col8 (m+2) u+W.A t v*W.col8 (m+2) v := by
  have hr := D.spec.pos
  have hρ : 0 ≤ ρ := (W.ha _ _).trans (D.spec.diag t)
  have he := D.coeff.1
  have ht : 0 ≤ W.A u u+W.A v v-ρ := by linarith only [D.mass,D.spec.small,hb,hr]
  have hm : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
    linarith only [he,mul_le_mul_of_nonneg_left (D.spec.diag u) (W.ha t t),
      mul_le_mul_of_nonneg_left (D.spec.diag v) (W.ha t t),
      mul_le_mul_of_nonneg_right hb hρ,mul_nonneg hρ hr.le,
      mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
  refine thirdCoef (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v)
    (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
    (W.ha t t) W.hs hρ (neg_pos.mpr (W.inN.mp hn))
    (f:=W.A u t) (k:=W.A v t) hd ?_ ht hm ?_ ?_ ?_
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hb,hr]) hρ) he
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step (m:=m) hearly u
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step (m:=m) hearly v
  simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using (D.step (m:=m) hearly t).1

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D
set_option maxHeartbeats 800000 in
lemma slideSix {m : ℕ}
    (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (h2 : W.N (m+1) = {t}) (hs : W.s ≤ 6/100*R) {e : Fin 6}
    (he : e ∉ ({u,v,t} : Finset (Fin 6))) (h4 : W.N (m+3) = {e}) (hcost' : (W.A^3) e e ≤ R^3/8)
    (hmargin : 92/100*R ≤ ρ → ∀ T : ℝ, 1-18/100*R ≤ T →
      156/100*R^3+ρ*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace) :
    W.s*(R^2/12)*(-W.col8 (m+1) t) ≤ W.col8 (m+4) t := by
  have hr := D.spec.pos
  have hn : t ∈ W.N (m+1) := by rw [h2]; simp
  have hZ : 0 < -W.col8 (m+1) t := neg_pos.mpr (W.inN.mp hn)
  by_cases hb : 15/100*R ≤ W.A t t
  · have hh := D.keepRise (m:=m) hearly h2
    have hnn : 0 ≤ W.col8 (m+2) t := le_of_not_gt fun hn' => W.near hn (W.inN.mpr hn')
    have hloop := W.loopRetain (k:=m+2) (by positivity) hb hnn
    have hs' : 0 ≤ 15/100*R-W.s := by linarith only [hs,hr]
    have hp : 0 ≤ W.s*R*(-W.col8 (m+1) t) := mul_nonneg (mul_nonneg W.hs.le hr.le) hZ.le
    change W.s*R*(-W.col8 (m+1) t) < W.col8 (m+3) t at hh
    change (15/100*R-W.s)*W.col8 (m+3) t ≤ W.col8 (m+4) t at hloop
    linarith only [hloop,mul_le_mul_of_nonneg_left hh.le hs',
      mul_le_mul_of_nonneg_right hs hp,mul_nonneg hr.le hp]
  have hd : 92/100*R ≤ W.A u u+W.A v v-ρ := by
    linarith only [D.mass,D.spec.small,lt_of_not_ge hb]
  have hu : 92/100*R ≤ W.A u u := by linarith only [hd,D.spec.diag v]
  have hv : 92/100*R ≤ W.A v v := by linarith only [hd,D.spec.diag u]
  have h3 := D.slidePay hearly hn (lt_of_not_ge hb).le
    (D.thirdDet (hmargin (hu.trans (D.spec.diag u))) hs)
  have hn0 (i) (hi : i ≠ t) : 0 ≤ W.col8 (m+1) i := by
    refine le_of_not_gt fun hneg => ?_
    have hh := W.inN.mpr hneg
    rw [h2,mem_singleton] at hh
    exact hi hh
  have hgain : 86/100*R*(R^2/6*(-W.col8 (m+1) t)) ≤
      W.A t u*W.col8 (m+3) u+W.A t v*W.col8 (m+3) v := by
    have ha : 86/100*R ≤ 92/100*R-W.s := by linarith only [hs]
    have lu : (92/100*R-W.s)*W.col8 (m+2) u ≤ W.col8 (m+3) u :=
      W.loopRetain (k:=m+1) (by positivity) hu (hn0 u D.hut)
    have lv : (92/100*R-W.s)*W.col8 (m+2) v ≤ W.col8 (m+3) v :=
      W.loopRetain (k:=m+1) (by positivity) hv (hn0 v D.hvt)
    linarith only [mul_le_mul ha h3.le (by positivity) (by linarith only [ha,hr]),
      mul_le_mul_of_nonneg_left lu (W.ha t u),mul_le_mul_of_nonneg_left lv (W.ha t v)]
  have hcost : (W.A^2) e t*W.A t e ≤ R^3/8 := by
    refine le_trans ?_ hcost'
    rw [show 3=2+1 by decide,pow_succ,Matrix.mul_apply]
    exact single_le_sum (f:=fun k => (W.A^2) e k*W.A k e)
      (fun k _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ t)
  have hl : (W.A^2) e t*W.col8 (m+1) t ≤ W.col8 (m+3) e := by
    have h : (∑ r ∈ ({t} : Finset (Fin 6)), (W.A^2) e r * W.col8 (m+1) r) ≤ W.col8 (m+3) e := by
      rw [show W.col8 (m+3) e = _ from (W.mixSum (m+1) 2 e).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn' =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hn' ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using h
  have hsum : (∑ j ∈ ({u,v,e} : Finset (Fin 6)), W.A t j*W.col8 (m+3) j) ≤ W.col8 (m+4) t := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn' =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hn' ?_)
    have hh : r ∈ W.N (m+3) := W.inN.mpr hneg
    rw [h4,mem_singleton] at hh
    simp [hh]
  have hue : u ≠ e := by rintro rfl; simp at he
  have hve : v ≠ e := by rintro rfl; simp at he
  rw [sum_insert (by simp [D.huv,hue] : u ∉ ({v,e} : Finset _)),sum_pair hve] at hsum
  linarith only [hsum,hgain,mul_le_mul_of_nonneg_left hl (W.ha t e),
    mul_le_mul_of_nonneg_right hcost hZ.le,
    mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg R) hZ.le),show 0 ≤ R^3*(-W.col8 (m+1) t) by positivity]

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 800000 in
lemma slideGap (h : W.Spectral R ρ) {t : Fin 6}
    {k : ℕ} (h2 : W.N k = {t}) {J : ℕ} (hj : J ≤ 3)
    (hp' : 3 < k+J) (hm' : k+J ≤ 5)
    (hgain : W.s*(R^2/12)*(-W.col8 k t) ≤ W.col8 (k+3) t)
    (hret : W.N (k+J) ⊆ W.N (k+J+3)) : False := by
  let p := k+J
  have hp : 3 < p := by unfold p; omega
  have hm : p ≤ 8 := by unfold p; omega
  have hne : (W.N p).Nonempty := ⟨_,W.v_in p hm⟩
  let Y := fun i => (W.A^(p-3)) i W.j
  have hb (i) (hi : i ∈ W.N p) : 0 < Y i ∧ (W.A^p) i W.j ≤ W.s*(R^2/12)*Y i := by
    have hh := W.shortEntry h (L:=3) (by decide) hp hi (hret hi)
    rw [show R*(R/2)^((3:ℕ)-2)/6=R^2/12 by norm_num; ring] at hh
    exact hh
  obtain ⟨r,hr,hmax⟩ := exists_max_image (W.N p) (fun i => -W.col8 p i/Y i) hne
  let M := -W.col8 p r/Y r
  have hM : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hr)) (hb r hr).1
  have heq : M*Y r = -W.col8 p r := div_mul_cancel₀ _ (hb r hr).1.ne'
  have hpos (i) : 0 ≤ W.col8 p i+M*Y i := by
    by_cases hi : i ∈ W.N p
    · have hd : -W.col8 p i/Y i ≤ M := hmax i hi
      linarith only [(div_le_iff₀ (hb i hi).1).mp hd]
    exact add_nonneg (le_of_not_gt fun hn => hi (W.inN.mpr hn))
      (mul_nonneg hM.le (powers_nn W.ha _ _ _))
  have h4 (i) : 0 ≤ W.col8 (k+3) i+M*(W.A^k) i W.j := by
    have hn : 0 ≤ ∑ j, (W.A^(k+3-p)) i j*(W.col8 p j+M*Y j) := sum_nonneg
      fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (hpos j)
    unfold Y at hn
    simp_rw [mul_add,mul_left_comm ((W.A^(k+3-p)) i _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show p+(k+3-p)=k+3 by unfold p; omega,
      show k+3-p+(p-3)=k by unfold p; omega] at hn
    exact hn
  have hl : (W.A^J) r t*W.col8 k t ≤ W.col8 p r := by
    have hh : (∑ j ∈ ({t} : Finset (Fin 6)), (W.A^J) r j*W.col8 k j) ≤ W.col8 p r := by
      rw [show W.col8 p r = _ from (W.mixSum k J r).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hj ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using hh
  let F := fun i => (W.A^J) r i*(W.col8 (k+3) i+M*(W.A^k) i W.j)
  have hsum : F t ≤ ∑ i, F i := single_le_sum (f:=F)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (h4 i)) (mem_univ t)
  have he : ∑ i, F i = W.col8 (p+3) r+M*(W.A^p) r W.j := by
    unfold F
    simp_rw [mul_add,mul_left_comm ((W.A^J) r _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show k+3+J=p+3 by unfold p; omega,
      show J+k=p by unfold p; omega]
  rw [he] at hsum
  have hneg : W.col8 (p+3) r < 0 := W.inN.mp (hret hr)
  have hs := W.hs
  have hR := h.pos
  have hz : 0 ≤ W.s*(R^2/12) := by positivity
  unfold F at hsum
  linarith only [hsum,hneg,mul_le_mul_of_nonneg_left (hb r hr).2 hM.le,
    congrArg (fun x => W.s*(R^2/12)*x) heq,mul_le_mul_of_nonneg_left hl hz,
    mul_le_mul_of_nonneg_left hgain (powers_nn W.ha J r t),
    mul_nonneg (powers_nn W.ha J r t) (mul_nonneg hM.le (powers_nn W.ha k t W.j))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma slideEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hm : m ≤ 2) (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {t : Fin 6} (hn : W.N (m+1) = {t}) {e : Fin 6} (he' : e ∈ U) (h5 : W.N (m+3) = {e}) :
    W.s*((∑ i ∈ (univ.erase z).erase x, W.l i)^2/12)*(-W.col8 (m+1) t) ≤ W.col8 (m+4) t ∧
    ¬ W.N 4 ⊆ W.N 7 := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have ht' := hearly (m+1) (by omega) le_rfl (show t ∈ W.N (m+1) by rw [hn]; simp)
  have hh : (Uᶜ.erase t).card = 2 := by
    rw [card_erase_of_mem ht',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hut : u ≠ t := (mem_erase.mp (show u ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have hvt : v ≠ t := (mem_erase.mp (show v ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have heq : Uᶜ = ({u,v,t} : Finset (Fin 6)) := by
    calc
      _ = insert t (Uᶜ.erase t) := (insert_erase ht').symm
      _ = _ := by rw [hpair]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have D : W.ShiftBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.shiftSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      intro i hi
      exact (W.cutRowBound hz hx hx' hs (he i (by simpa using hi))).1.le.trans hs
    rw [← heq,compl_compl]
    exact hcube
  have hg : W.s*(R^2/12)*(-W.col8 (m+1) t) ≤ W.col8 (m+4) t := by
    refine D.slideSix ?_ hn hs ?_ h5 (W.cutRowBound hz hx hx' hs (he e he')).2 ?_
    · rw [← heq]
      exact hearly
    · rw [← heq]
      simpa using he'
    exact fun hρ _ hT => W.thirdSpectral hx (hz x) hx' rfl hρ h.pos hT
  refine ⟨hg,fun hret => ?_⟩
  have he : m+1+(3-m) = 4 := by omega
  refine W.slideGap h hn (J:=3-m) (by omega) (by omega) (by omega) hg ?_
  rw [he]
  exact hret

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma netScalar {R r x m T : ℝ} (hr : 87/100*R ≤ r) (hR : 0 < R) (hx0 : R ≤ 4*x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    156/100*R^3+r*R^2 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  have hx : 0 ≤ x := by linarith only [hx0,hR]
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 156/100*R^3+r*R^2 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hx0)) hR.le,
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
lemma netSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 87/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    156/100*R^3+W.l z*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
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
  have hx0 : R ≤ 4*W.l u := by
    have h := sum_le_sum (s:=B) (f:=W.l) (g:=fun _ => W.l u)
      (fun i hi => hx i (mem_erase.mp hi).2)
    have hc : B.card = 4 := by
      unfold B
      rw [card_erase_of_mem hu,card_erase_of_mem (mem_univ z)]
      decide
    rw [sum_const,hc,nsmul_eq_mul] at h
    change ∑ i ∈ (univ.erase z).erase u, W.l i ≤ _ at h
    rw [he] at h
    norm_num at h
    exact h
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  linarith only [hs,netScalar hr hR hx0 hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma netPay {m : ℕ}
    (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) (hb : W.A t t ≤ 20/100*R)
    (hd : (ρ+W.s)*(R^2/6) < W.detOut u v t) :
    R^2/6*(-W.col8 (m+1) t) < W.A t u*W.col8 (m+2) u+W.A t v*W.col8 (m+2) v := by
  have hr := D.spec.pos
  have hρ : 0 ≤ ρ := (W.ha _ _).trans (D.spec.diag t)
  have he := D.coeff.1
  have ht : 0 ≤ W.A u u+W.A v v-ρ := by linarith only [D.mass,D.spec.small,hb,hr]
  have hm : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
    linarith only [he,mul_le_mul_of_nonneg_left (D.spec.diag u) (W.ha t t),
      mul_le_mul_of_nonneg_left (D.spec.diag v) (W.ha t t),
      mul_le_mul_of_nonneg_right hb hρ,mul_nonneg hρ hr.le,
      mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
  refine thirdCoef (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v)
    (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
    (W.ha t t) W.hs hρ (neg_pos.mpr (W.inN.mp hn))
    (f:=W.A u t) (k:=W.A v t) hd ?_ ht hm ?_ ?_ ?_
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hb,hr]) hρ) he
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step (m:=m) hearly u
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step (m:=m) hearly v
  simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using (D.step (m:=m) hearly t).1

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

noncomputable def netPos (e i : Fin 6) := W.col8 5 i - W.A i e*W.col8 4 e
noncomputable def netNext (e t : Fin 6) := ∑ i, W.A t i * W.netPos e i

lemma netIdentity (e t : Fin 6) :
    W.netNext e t = W.col8 6 t - (W.A^2) t e*W.col8 4 e := by
  have hv : ∑ i, W.A t i*W.col8 5 i = W.col8 6 t := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
  simp only [netNext,netPos,mul_sub,← mul_assoc (W.A t _) (W.A _ e),sum_sub_distrib,
    ← sum_mul,hv,sq,Matrix.mul_apply]

lemma netFree {e : Fin 6} (h4 : W.N 4 = {e}) (i : Fin 6) : 0 ≤ W.netPos e i :=
  sub_nonneg.mpr (W.chainSingle h4 i)

lemma netHigh {R : ℝ} (hr : 0 < R) (hs : W.s ≤ 6/100*R) {e : Fin 6}
    (h4 : W.N 4 = {e}) (hnet : ∀ i, W.s*R*(-W.col8 3 i) ≤ W.netPos e i)
    (i : Fin 6) (hd : R/2 ≤ W.A i i) : R/5*W.col8 4 i ≤ W.netPos e i := by
  have hp := W.netFree h4 i
  rcases le_total (W.col8 4 i) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hp
  have hh : R/2*(W.A^4) i W.j ≤ (W.A^5) i W.j := by
    refine (mul_le_mul_of_nonneg_right hd (powers_nn W.ha _ _ _)).trans ?_
    conv_rhs => rw [show 5=4+1 by decide,pow_succ',Matrix.mul_apply]
    exact single_le_sum (f:=fun j => W.A i j*(W.A^4) j W.j)
      (fun j _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  have p4 : W.col8 4 i + W.s*W.col8 3 i = (W.A^4) i W.j := lev_pair W.hd W.hs 4 i W.j
  have p5 : W.col8 5 i + W.s*W.col8 4 i = (W.A^5) i W.j := lev_pair W.hd W.hs 5 i W.j
  have hn : W.col8 4 e < 0 := W.inN.mp (show e ∈ W.N 4 by rw [h4]; simp)
  have hv : W.col8 5 i ≤ W.netPos e i := by
    unfold netPos
    linarith only [mul_nonpos_of_nonneg_of_nonpos (W.ha i e) hn.le]
  linarith only [hv,p5,congrArg (fun z => R*z) p4,hh,hnet i,
    mul_le_mul_of_nonneg_right hs h,mul_nonneg hr.le h]

set_option maxHeartbeats 1200000 in
lemma netRow {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    (hearly : ∀ k, 2 ≤ k → k ≤ 3 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (h4 : W.N 4 = {e}) (t : Fin 6) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    14/100*R*(W.s*R*(-W.col8 3 t)) ≤ W.netNext e t - 14/100*R*W.A t e*W.col8 4 e := by
  intro R
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  have hr : 0 < R := h.pos
  have hs' : W.s ≤ 6/100*R := hs
  have hnet (i) : W.s*R*(-W.col8 3 i) ≤ W.netPos e i :=
    W.shiftNet hz hx hx' hs hc he hcube (m:=2) hearly h4 i
  have hpos : 0 ≤ W.netNext e t :=
    sum_nonneg fun i _ => mul_nonneg (W.ha _ _) (W.netFree h4 i)
  have he4 : W.col8 4 e < 0 := W.inN.mp (show e ∈ W.N 4 by rw [h4]; simp)
  have h14 : 0 ≤ 14/100*R := by positivity
  have hcost := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h14 (W.ha t e)) he4.le
  by_cases hn : t ∈ W.N 3
  case neg =>
    have ht : 0 ≤ W.col8 3 t := le_of_not_gt fun hneg => hn (W.inN.mpr hneg)
    exact (mul_nonpos_of_nonneg_of_nonpos h14 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg W.hs.le hr.le) (neg_nonpos.mpr ht))).trans (sub_nonneg.mpr (hcost.trans hpos))
  have hX : 0 < -W.col8 3 t := neg_pos.mpr (W.inN.mp hn)
  by_cases hb : 20/100*R ≤ W.A t t
  · have hn4 : 0 ≤ W.col8 4 t := le_of_not_gt fun hneg => W.near hn (W.inN.mpr hneg)
    have hstep : 14/100*R*W.col8 5 t ≤ W.netNext e t := by
      rcases le_total (W.col8 5 t) 0 with h5|h5
      · exact (mul_nonpos_of_nonneg_of_nonpos h14 h5).trans hpos
      rw [W.netIdentity]
      have hh : (20/100*R-W.s)*W.col8 5 t ≤ W.col8 6 t :=
        W.loopRetain (k:=4) (by positivity) hb hn4
      linarith only [hh,mul_le_mul_of_nonneg_right hs' h5,
        mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha 2 t e) he4.le]
    have h5 := hnet t
    unfold netPos at h5
    linarith only [hstep,mul_le_mul_of_nonneg_left h5 h14]
  have ht' := hearly 3 (by decide) le_rfl hn
  have hh : (Uᶜ.erase t).card = 2 := by
    rw [card_erase_of_mem ht',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hut : u ≠ t := (mem_erase.mp (show u ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have hvt : v ≠ t := (mem_erase.mp (show v ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have heq : Uᶜ = ({u,v,t} : Finset (Fin 6)) := by
    calc
      _ = insert t (Uᶜ.erase t) := (insert_erase ht').symm
      _ = _ := by rw [hpair]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have D : W.ShiftBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.shiftSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      intro i hi
      exact (W.cutRowBound hz hx hx' hs (he i (by simpa using hi))).1.le.trans hs
    rw [← heq,compl_compl]
    exact hcube
  have hd : 87/100*R ≤ W.A u u+W.A v v-W.l z := by
    linarith only [D.mass,h.small,lt_of_not_ge hb]
  have hu : 87/100*R ≤ W.A u u := by linarith only [hd,h.diag v]
  have hv : 87/100*R ≤ W.A v v := by linarith only [hd,h.diag u]
  have hd' := D.thirdDet (fun _ hT =>
    W.netSpectral hx (hz x) hx' rfl (hu.trans (h.diag u)) hr hT) hs'
  have hpay : R^2/6*(-W.col8 3 t) < W.A t u*W.col8 4 u+W.A t v*W.col8 4 v := by
    refine D.netPay (m:=2) ?_ hn (lt_of_not_ge hb).le hd'
    rw [← heq]
    exact hearly
  have hsum : (∑ i ∈ ({u,v} : Finset (Fin 6)), W.A t i*W.netPos e i) ≤ W.netNext e t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (W.ha _ _) (W.netFree h4 i))
  rw [sum_pair huv] at hsum
  have hgu := W.netHigh hr hs' h4 hnet u (by linarith only [hu,hr])
  have hgv := W.netHigh hr hs' h4 hnet v (by linarith only [hv,hr])
  linarith only [hsum,hcost,mul_le_mul_of_nonneg_left hpay.le hr.le,
    mul_le_mul_of_nonneg_left hgu (W.ha t u),mul_le_mul_of_nonneg_left hgv (W.ha t v),
    mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg R) hX.le),
    mul_nonneg (pow_nonneg hr.le 3) hX.le]

lemma netEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    (hearly : ∀ k, 2 ≤ k → k ≤ 3 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (h4 : W.N 4 = {e}) (h7 : e ∈ W.N 7) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have he4 : e ∈ W.N 4 := by rw [h4]; simp
  have hZ : 0 < -W.col8 4 e := neg_pos.mpr (W.inN.mp he4)
  have hneg : W.col8 7 e < 0 := W.inN.mp h7
  obtain ⟨h2,h3⟩ := W.mixLoop h (m:=1) le_rfl he4 (by decide : 1+3 < 7) h7
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (W.netRow hz hx hx' hs hc he hcube hearly h4 i) (W.ha e i))
  have hv (k : ℕ) : ∑ i, W.A e i*W.col8 k i = W.col8 (k+1) e := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
  have ha : ∑ i, W.A e i*W.A i e = (W.A^2) e e := by rw [sq,Matrix.mul_apply]
  have hb : ∑ i, W.A e i*(W.A^2) i e = (W.A^3) e e := by
    conv_rhs => rw [show 3=2+1 by decide,pow_succ',Matrix.mul_apply]
  have hterm (i : Fin 6) : W.A e i*(W.netNext e i - 14/100*R*W.A i e*W.col8 4 e) =
      W.A e i*W.col8 6 i - W.A e i*(W.A^2) i e*W.col8 4 e -
      14/100*R*(W.A e i*W.A i e)*W.col8 4 e := by rw [W.netIdentity]; ring
  change (∑ i, W.A e i*(14/100*R*(W.s*R*(-W.col8 3 i)))) ≤
    ∑ i, W.A e i*(W.netNext e i - 14/100*R*W.A i e*W.col8 4 e) at hsum
  simp only [hterm,sum_sub_distrib,mul_left_comm (W.A e _) (14/100*R),
    mul_left_comm (W.A e _) (W.s*R),← sum_mul,← mul_sum,mul_neg,sum_neg_distrib,hv,ha,hb] at hsum
  linarith only [hsum,hneg,mul_le_mul_of_nonneg_right h2 (mul_nonneg hr.le hZ.le),
    mul_le_mul_of_nonneg_right h3 hZ.le,mul_pos (mul_pos W.hs (pow_pos hr 2)) hZ]

end NLA.Statements.MF15.Eight
