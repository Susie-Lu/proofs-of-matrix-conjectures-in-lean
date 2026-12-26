import MF15Proof.TripleWindow

/-! Charge terminal returns to individual predecessors. -/

namespace NLA.Statements.MF15
open Finset Matrix

private lemma chargeDiagTrans {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}
    (hd : IsNonnegDiagonalization A S l) :
    IsNonnegDiagonalization Aᵀ (S⁻¹)ᵀ l := by
  refine ⟨(isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr hd.1), hd.2.1, ?_⟩
  rw [hd.2.2, transpose_mul, transpose_mul, diagonal_transpose, ← transpose_nonsing_inv,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hd.1), Matrix.mul_assoc]

private lemma chargeLevTrans {S : Matrix (Fin 6) (Fin 6) ℝ} (h : IsUnit S)
    (l : Fin 6 → ℝ) (s : ℝ) (m : ℕ) :
    lev (S⁻¹)ᵀ l s m = (lev S l s m)ᵀ := by
  rw [lev, lev, transpose_mul, transpose_mul, diagonal_transpose, ← transpose_nonsing_inv,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp h), Matrix.mul_assoc]

namespace Eight

lemma chargedLate (W : Eight) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ q ≤ 8 ∧ W.v p = W.v q := by
  by_contra! hn
  have hi : Set.InjOn W.v (↑(Icc 3 8) : Set ℕ) := by
    intro a ha b hb he
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim (hn a b ha'.1 h hb'.2 he)
    · exact h
    exact False.elim (hn b a hb'.1 h ha'.2 he.symm)

  have hc : (W.suffix 3).card = 6 := by
    unfold suffix
    rw [card_image_of_injOn hi]
    decide
  have he : W.suffix 3 = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hc]; decide)
  obtain ⟨q,hq,hv⟩ := mem_image.mp (show W.v 2 ∈ W.suffix 3 by rw [he]; simp)
  obtain ⟨R,ρ,h,_⟩ := W.twoWitness
  have hb := W.suffix_card h (p:=2) le_rfl (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hv
  have hi : W.suffix 3 ⊆ W.suffix 2 := image_mono W.v (Icc_subset_Icc (by decide : (2:ℕ) ≤ 3) le_rfl)
  have := card_le_card hi
  omega

def ChargedAt (W : Eight) (R : ℝ) (i : Fin 6) : Prop :=
  16*(W.A^3) i i+6*R^2*W.A i i ≤ R^3 ∧ W.A i i < 16/100*R

lemma chargeColumn (W : Eight) (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    W.ChargedAt (W.l a+W.l b+W.l c+W.l d) W.j := by
  obtain ⟨p,q,hp,hq,hm,hv⟩ := W.chargedLate
  have ht (k : ℕ) (hk : k ≤ 8) (he : W.v p = W.v k) :
      lev (W.S⁻¹)ᵀ W.l W.s (k+1) W.j (W.v p) < 0 := by
    rw [chargeLevTrans W.hd.1,he]
    exact W.neg k hk
  have hh := chargedCube (A:=W.Aᵀ) (fun i j => W.ha j i) (chargeDiagTrans W.hd)
    W.hl W.hs W.j (W.v p) hp hq (ht p (by omega) rfl) (ht q hm hv)
    a b c d hab hac had hbc hbd hcd
  rw [← Matrix.transpose_pow] at hh
  exact hh

lemma chargeTerminal (W : Eight) {R ρ : ℝ} (h : W.Spectral R ρ) :
    W.ChargedAt R W.j ∧ W.ChargedAt R (W.v 8) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  rw [hR]
  refine ⟨W.chargeColumn a b c d hab hac had hbc hbd hcd,?_⟩
  have hn : lev (W.S⁻¹)ᵀ W.l W.s (8+1) W.j (W.v 8) < 0 := by
    rw [chargeLevTrans W.hd.1]
    exact W.neg 8 le_rfl
  obtain ⟨V,hA,_,hl,_,hj,_⟩ := make_eight (A:=W.Aᵀ) (fun i j => W.ha j i)
    (chargeDiagTrans W.hd) W.hl W.hs W.norm hn
  have hh := V.chargeColumn a b c d hab hac had hbc hbd hcd
  unfold ChargedAt at hh
  rw [hl,hA,hj,← Matrix.transpose_pow] at hh
  exact hh

lemma chargeAnyTerminal (W : Eight) {R ρ : ℝ} (h : W.Spectral R ρ) {i : Fin 6} (hi : i ∈ W.N 8) :
    W.ChargedAt R i := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  rw [hR]
  have hn : lev (W.S⁻¹)ᵀ W.l W.s (8+1) W.j i < 0 := by
    rw [chargeLevTrans W.hd.1]
    exact W.inN.mp hi
  obtain ⟨V,hA,_,hl,_,hj,_⟩ := make_eight (A:=W.Aᵀ) (fun i j => W.ha j i)
    (chargeDiagTrans W.hd) W.hl W.hs W.norm hn
  have hh := V.chargeColumn a b c d hab hac had hbc hbd hcd
  unfold ChargedAt at hh
  rw [hl,hA,hj,← Matrix.transpose_pow] at hh
  exact hh

end Eight
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 800000 in
lemma chargedReverse {a p f w c k g l b s H J T X Y Z L M B : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hf : 0 ≤ f) (hk : 0 ≤ k) (hb : 0 ≤ b) (hs : 0 < s)
    (hT : 0 ≤ T) (hZ : 0 < Z) (hB : 0 ≤ B) (hd : B ≤ a*c-p*w-g*f-l*k)
    (hu : -s*H ≤ a*H+p*J+f*T ∧ a*H+p*J+f*T ≤ X)
    (hv : -s*J ≤ w*H+c*J+k*T ∧ w*H+c*J+k*T ≤ Y)
    (ht : g*H+l*J+b*T ≤ -Z)
    (hu' : a*X+p*Y-f*Z ≤ L) (hv' : w*X+c*Y-k*Z ≤ M) :
    (a*(c*b-k*l)-p*(w*b-k*g)+f*(w*l-c*g))*T+(B+(a+c)*s)*Z ≤ g*L+l*M := by
  have hD : 0 ≤ a*c-p*w := by linarith only [hB,hd,mul_nonneg hg hf,mul_nonneg hl hk]
  have h1 : 0 ≤ -(g*H+l*J) := by linarith only [ht,hZ,mul_nonneg hb hT]
  have h2 : 0 ≤ (a+c)*s*(-(g*H+l*J)) := mul_nonneg (mul_nonneg (add_nonneg ha hc) hs.le) h1
  have h3 : (a+c)*s*Z ≤ (a+c)*s*(-(g*H+l*J)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (add_nonneg ha hc) hs.le)
    linarith only [ht,mul_nonneg hb hT]
  linarith only [mul_le_mul_of_nonneg_left ht hD,h3,
    mul_le_mul_of_nonneg_left hu.1 (mul_nonneg hg hc),
    mul_le_mul_of_nonneg_left hv.1 (mul_nonneg hl ha),
    mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hl hw),
    mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hg hp),
    mul_le_mul_of_nonneg_left (hu.1.trans hu.2) (mul_nonneg hg ha),
    mul_le_mul_of_nonneg_left (hv.1.trans hv.2) (mul_nonneg hl hc),
    mul_le_mul_of_nonneg_left hu' hg,mul_le_mul_of_nonneg_left hv' hl,
    mul_le_mul_of_nonneg_right hd hZ.le]

namespace ChargedBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} {m : ℕ} (D : W.ChargedBlock R ρ u v t m)
include D

lemma step (i : Fin 6) :
    -W.s*W.col8 (m+1) i ≤ W.A i u*W.col8 (m+1) u+(W.A i v*W.col8 (m+1) v+W.A i t*W.col8 (m+1) t) ∧
    W.A i u*W.col8 (m+1) u+(W.A i v*W.col8 (m+1) v+W.A i t*W.col8 (m+1) t) ≤ W.col8 (m+2) i := by
  rw [← sum_pair (f:=fun j => W.A i j*W.col8 (m+1) j) D.hvt,
    ← sum_insert (f:=fun j => W.A i j*W.col8 (m+1) j) (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _))]
  have hsum (k : ℕ) (hk : k ≤ 1) :
      (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A i j*W.col8 (m+k) j) ≤ W.col8 (m+k+1) i := by
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    exact D.early _ hk (W.inN.mpr hneg)
  refine ⟨?_,hsum 1 le_rfl⟩
  refine le_trans (mul_le_mul_of_nonpos_left (hsum 0 (by decide)) (neg_nonpos.mpr W.hs.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp : -W.s*W.col8 (m+0) j ≤ W.col8 (m+1) j := by
    unfold col8
    linarith only [lev_pair W.hd W.hs (m+1) j W.j,powers_nn W.ha (m+1) j W.j]
  linarith only [mul_le_mul_of_nonneg_left hp (W.ha i j)]

lemma pair :
    let E := ∑ j ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t j * W.A j t
    17/100*R^2 + E ≤ W.A u u*W.A v v-W.A u v*W.A v u-W.A t u*W.A u t-W.A t v*W.A v t := by
  let x := 1-ρ-R
  have hx : R/4 ≤ x := by unfold x; linarith only [D.spec.small]
  have hr := D.spec.pos
  have hd : x+22/100*R ≤ W.A u u+W.A v v-ρ := D.diag
  have hl : x+22/100*R ≤ ρ := by linarith only [hd,D.spec.diag u,D.spec.diag v]
  have hp : 0 ≤ x+22/100*R := by linarith only [hr,hx]
  have hb : (W.A^2).trace ≤ ρ^2+x*(x+R) := by
    unfold x
    have h := D.square
    unfold SquareBound at h
    linarith only [h]
  have hh : (W.A^2).trace + 34/100*R^2 ≤ (W.A u u + W.A v v)^2 := by
    linarith only [hb,pow_le_pow_left₀ hp hd 2,mul_le_mul_of_nonneg_left hd (hp.trans hl),
      mul_le_mul_of_nonneg_right hl hp,pow_le_pow_left₀ (by positivity : 0 ≤ R/4) hx 2,
      mul_le_mul_of_nonneg_right hx hr.le,sq_nonneg R]
  have hs := W.chargedSquare u v t D.huv D.hut D.hvt
  dsimp only at hs
  have hn : 0 ≤ ∑ i ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A i i^2 :=
    sum_nonneg fun i _ => sq_nonneg _
  intro E
  unfold E
  linarith only [hs,hh,hn,sq_nonneg (W.A t t)]

lemma reverseThird (h2 : W.N (m+2) = {t}) :
    W.detOut u v t*W.col8 (m+1) t+(17/100*R^2+(∑ j ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t j * W.A j t)+
      (W.A u u+W.A v v)*W.s)*(-W.col8 (m+2) t) ≤
      W.A t u*W.col8 (m+3) u+W.A t v*W.col8 (m+3) v := by
  have hr := D.spec.pos
  have hn : t ∈ W.N (m+2) := by rw [h2]; simp
  have ht : 0 ≤ W.col8 (m+1) t := le_of_not_gt fun h => W.near (W.inN.mpr h) hn
  have hZ : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp hn)
  have hd := D.pair
  dsimp only at hd
  have hE : 0 ≤ ∑ j ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t j * W.A j t :=
    sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have h3 (r) : W.A r u*W.col8 (m+2) u+W.A r v*W.col8 (m+2) v-W.A r t*(-W.col8 (m+2) t) ≤ W.col8 (m+3) r := by
    have hh : (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A r j*W.col8 (m+2) j) ≤ W.col8 (m+3) r := by
      unfold col8
      conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
      have hj' : j ∈ W.N (m+2) := W.inN.mpr hneg
      rw [h2,mem_singleton] at hj'
      simp [hj']
    rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
    linarith only [hh]
  refine chargedReverse (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v) (W.ha u u) (W.ha v v)
    (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v) (W.ha u t) (W.ha v t) (W.ha t t)
    W.hs ht hZ (add_nonneg (by positivity) hE) hd ?_ ?_ ?_ (h3 u) (h3 v)
  · simpa only [add_assoc] using D.step u
  · simpa only [add_assoc] using D.step v
  simpa only [neg_neg,add_assoc] using (D.step t).2

lemma reverseFourth (h2 : W.N (m+2) = {t}) :
    (17/100*R^2+94/100*R*W.s)*(-W.col8 (m+2) t) ≤ W.col8 (m+4) t := by
  have hr := D.spec.pos
  have hn : t ∈ W.N (m+2) := by rw [h2]; simp
  have ht : 0 ≤ W.col8 (m+1) t := le_of_not_gt fun h => W.near (W.inN.mpr h) hn
  have hZ : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp hn)
  have hh : 0 ≤ ρ := (W.ha u u).trans (D.spec.diag u)
  let P := ({u,v,t} : Finset (Fin 6))
  let E := ∑ j ∈ Pᶜ, W.A t j * W.A j t
  have hE : 0 ≤ E := sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hD : 94/100*R ≤ W.A u u+W.A v v := by
    linarith only [D.spec.small,D.diag,D.spec.diag u,D.spec.diag v]
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD W.hs.le) hZ.le
  have h3 : 0 ≤ W.col8 (m+3) t := le_of_not_gt fun h => W.near hn (W.inN.mpr h)
  have he : -(E*(-W.col8 (m+2) t)) ≤ ∑ j ∈ Pᶜ, W.A t j * W.col8 (m+3) j := by
    rw [← mul_neg,neg_neg]
    unfold E
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (W.ha _ _)
    have h : (∑ r ∈ ({t} : Finset (Fin 6)), W.A j r * W.col8 (m+2) r) ≤ W.col8 (m+3) j := by
      unfold col8
      conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn' =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hn' ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using h
  have hs : W.col8 (m+4) t = (∑ j ∈ P, W.A t j*W.col8 (m+3) j)+(∑ j ∈ Pᶜ, W.A t j*W.col8 (m+3) j) := by
    rw [sum_add_sum_compl]
    unfold col8
    rw [lev_next W.hd,Matrix.mul_apply]
  rw [hs]
  have hP : (∑ j ∈ P, W.A t j*W.col8 (m+3) j) = W.A t u*W.col8 (m+3) u+
      (W.A t v*W.col8 (m+3) v+W.A t t*W.col8 (m+3) t) := by
    unfold P
    rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt]
  rw [hP]
  unfold E P at he
  linarith only [D.reverseThird h2,cost,he,mul_nonneg D.positive.le ht,mul_nonneg (W.ha t t) h3]

end ChargedBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 800000 in
lemma chargedSquarePush (h : W.Spectral R ρ) {m : ℕ} {t : Fin 6}
    (h2 : W.N (m+2) = {t}) {J : ℕ} (hj : J = 1 ∨ J = 2)
    (h8 : m+2+J+2 ≤ 8)
    (hgain : W.s*(R/6)*(-W.col8 (m+2) t) ≤ W.col8 (m+4) t)
    (hret : W.N (m+2+J) ⊆ W.N (m+2+J+2)) : False := by
  let p := m+2+J
  have hp : 2 < p := by unfold p; omega
  have hm : p ≤ 8 := by unfold p; omega
  have hne : (W.N p).Nonempty := ⟨_,W.v_in p hm⟩
  let Y := fun i => (W.A^(p-2)) i W.j
  have hb (i) (hi : i ∈ W.N p) : 0 < Y i ∧ (W.A^p) i W.j ≤ W.s*(R/6)*Y i := by
    simpa only [Nat.sub_self,pow_zero,mul_one] using W.shortEntry h (L:=2) le_rfl hp hi (hret hi)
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
  have h4 (i) : 0 ≤ W.col8 (m+4) i+M*(W.A^(m+2)) i W.j := by
    have hn : 0 ≤ ∑ j, (W.A^(m+4-p)) i j*(W.col8 p j+M*Y j) := sum_nonneg
      fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (hpos j)
    unfold Y at hn
    simp_rw [mul_add,mul_left_comm ((W.A^(m+4-p)) i _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show p+(m+4-p)=m+4 by unfold p; omega,
      show m+4-p+(p-2)=m+2 by unfold p; omega] at hn
    exact hn
  have hl : (W.A^J) r t*W.col8 (m+2) t ≤ W.col8 p r := by
    have hh : (∑ j ∈ ({t} : Finset (Fin 6)), (W.A^J) r j*W.col8 (m+2) j) ≤ W.col8 p r := by
      rw [show W.col8 p r = _ from (W.mixSum (m+2) J r).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hj ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using hh
  let F := fun i => (W.A^J) r i*(W.col8 (m+4) i+M*(W.A^(m+2)) i W.j)
  have hsum : F t ≤ ∑ i, F i := single_le_sum (f:=F)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (h4 i)) (mem_univ t)
  have he : ∑ i, F i = W.col8 (p+2) r+M*(W.A^p) r W.j := by
    unfold F
    simp_rw [mul_add,mul_left_comm ((W.A^J) r _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show m+4+J=p+2 by unfold p; omega,
      show J+(m+2)=p by unfold p; omega]
  rw [he] at hsum
  have hneg : W.col8 (p+2) r < 0 := W.inN.mp (hret hr)
  have hs := W.hs
  have hR := h.pos
  have hz : 0 ≤ W.s*(R/6) := by positivity
  unfold F at hsum
  linarith only [hsum,hneg,mul_le_mul_of_nonneg_left (hb r hr).2 hM.le,
    congrArg (fun x => W.s*(R/6)*x) heq,mul_le_mul_of_nonneg_left hl hz,
    mul_le_mul_of_nonneg_left hgain (powers_nn W.ha J r t),
    mul_nonneg (powers_nn W.ha J r t) (mul_nonneg hM.le (powers_nn W.ha (m+2) t W.j))]

lemma chargedMix (h : W.Spectral R ρ) {m : ℕ} {v : Fin 6} (hv : v ∈ W.N (m+1))
    (hd : 3/10*R ≤ W.A v v)
    (hr : ∀ i ∈ W.N (m+2), ∃ q, m+2 < q ∧ i ∈ W.N q) :
    3/10*R*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+3) v := by
  let b := W.A v v
  have hb : 0 ≤ b := W.ha _ _
  have hh : 0 < -W.col8 (m+1) v := neg_pos.mpr (W.inN.mp hv)
  let F := fun r => W.A v r*(W.col8 (m+2) r+b*(W.A^(m+1)) r W.j)
  have hsum : F v ≤ ∑ r, F r := by
    refine single_le_sum (f:=F) (fun r _ => mul_nonneg (W.ha _ _) ?_) (mem_univ v)
    by_cases hn : r ∈ W.N (m+2)
    · obtain ⟨q,hq,hq'⟩ := hr r hn
      have hr0 : r ∉ W.N m := fun hh => (W.inN.mp hh).not_ge (no_third W.ha W.hd W.hl W.hs
        (W.inN.mp hn) (W.inN.mp hq') hq.ne m (by omega) (by omega))
      exact W.highBackLoss h hb hn hr0 (.inr ⟨by unfold b; linarith only [hd,h.pos],q,hq,hq'⟩)
    exact add_nonneg (le_of_not_gt fun ht => hn (W.inN.mpr ht))
      (mul_nonneg hb (powers_nn W.ha _ _ _))
  have he : ∑ r, F r = W.col8 (m+3) v+b*(W.A^(m+2)) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) b,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  have hp : W.col8 (m+2) v + W.s*W.col8 (m+1) v = (W.A^(m+2)) v W.j :=
    lev_pair W.hd W.hs (m+2) v W.j
  unfold F b at hsum
  linarith only [hsum,congrArg (fun z => W.A v v*z) hp,
    mul_nonneg (sq_nonneg (W.A v v)) (powers_nn W.ha (m+1) v W.j),
    mul_le_mul_of_nonneg_right hd (mul_pos W.hs hh).le]

lemma chargedBlockAny {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {m : ℕ} {u v t : Fin 6} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hd : W.A t t ≤ 3/10*(∑ i ∈ (univ.erase z).erase y,W.l i))
    (hdup : ∀ i ∉ ({u,v,t} : Finset (Fin 6)), i=W.j ∨ i ∈ W.N 8 ∨ ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q)
    (he : ∀ k, k ≤ 1 → W.N (m+k) ⊆ ({u,v,t} : Finset (Fin 6))) :
    W.ChargedBlock (∑ i ∈ (univ.erase z).erase y,W.l i) (W.l z) u v t m := by
  obtain ⟨h,_,hs,_⟩ := W.duoAt hz hy hy'
  refine ⟨h,hs,fun hr T M ht hM => W.chargedSpectral hy (hz _) hy' rfl hr h.pos ht hM,
    huv,hut,hvt,hd,?_,he⟩
  intro i hi
  rcases hdup i hi with rfl | ht | ⟨p,q,hp,hq,hn,hj⟩
  · exact (W.chargeTerminal h).1
  · exact W.chargeAnyTerminal h ht
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  rw [hR]
  exact chargedCube W.ha W.hd W.hl W.hs i W.j hp hq (W.inN.mp hn) (W.inN.mp hj)
    a b c d hab hac had hbc hbd hcd

lemma chargedEndAny {m : ℕ} {u v t : Fin 6} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hdup : ∀ i ∉ ({u,v,t} : Finset (Fin 6)), i=W.j ∨ i ∈ W.N 8 ∨ ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q)
    (he : ∀ k, k ≤ 1 → W.N (m+k) ⊆ ({u,v,t} : Finset (Fin 6)))
    (h2 : W.N (m+2) = {t}) {J : ℕ}
    (hJ : J=1 ∨ (J=2 ∧ ∀ i ∈ W.N (m+3), ∃ q, m+3 < q ∧ i ∈ W.N q))
    (h8 : m+2+J+2 ≤ 8)
    (hret : W.N (m+2+J) ⊆ W.N (m+2+J+2)) : False := by
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ i)
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  have h := (W.duoAt hz hy hy').1
  let R := ∑ i ∈ (univ.erase z).erase y,W.l i
  have hr : 0 < R := h.pos
  have hn : t ∈ W.N (m+2) := by rw [h2]; simp
  have xp : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp hn)
  have hs := W.hs
  have hj : J=1 ∨ J=2 := hJ.imp_right And.left
  rcases le_total (W.A t t) (3/10*R) with hd|hd
  · have D := W.chargedBlockAny hz hy hy' huv hut hvt hd hdup he
    apply W.chargedSquarePush h h2 hj h8 _ hret
    have hg : (17/100*R^2+94/100*R*W.s)*(-W.col8 (m+2) t) ≤ W.col8 (m+4) t := D.reverseFourth h2
    linarith only [hg,mul_nonneg (sq_nonneg R) xp.le,mul_pos (mul_pos hr hs) xp]
  rcases hJ with rfl|⟨_,hall⟩
  · refine W.shortCommon h (d:=R/6) (L:=2) le_rfl (by omega) h8 (by positivity) ?_ ?_ hret
    · simp [R]
    intro x hx
    rw [show m+2+1-1=m+2 by omega,h2,mem_singleton] at hx
    subst x
    linarith only [hd,hr]
  apply W.chargedSquarePush h h2 hj h8 _ hret
  have hh : 3/10*R*(W.s*(-W.col8 (m+2) t)) ≤ W.col8 (m+4) t :=
    W.chargedMix h (m:=m+1) hn hd hall
  linarith only [hh,mul_pos (mul_pos hr hs) xp]

set_option maxHeartbeats 800000 in
lemma chargedLoop (h : W.Spectral R ρ) {a : ℕ} (ha : 2 ≤ a)
    (hr : ∀ x ∈ W.N (a+1), ∃ q, a+1 < q ∧ x ∈ W.N q)
    {v : Fin 6} {d : ℝ} (hd : 47/100*R ≤ d) (hv : d ≤ W.A v v)
    (hn : 0 ≤ W.col8 a v) (hp : 0 ≤ W.col8 (a+1) v) :
    (d-39/100*R)*W.col8 (a+1) v ≤ W.col8 (a+2) v := by
  have hR := h.pos
  have hs := W.hs
  have hpair (i : ℕ) : W.col8 (i+1) v + W.s*W.col8 i v = (W.A^(i+1)) v W.j :=
    lev_pair W.hd W.hs (i+1) v W.j
  have hloop : d*(W.A^(a+1)) v W.j ≤ (W.A^(a+2)) v W.j := by
    refine le_trans (mul_le_mul_of_nonneg_right hv (powers_nn W.ha _ _ _)) ?_
    rw [pow_succ' W.A (a+1), Matrix.mul_apply]
    exact single_le_sum (f:=fun r => W.A v r * (W.A^(a+1)) r W.j)
      (fun r _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
  have step : (d-W.s)*W.col8 (a+1) v + W.s*d*W.col8 a v ≤ W.col8 (a+2) v := by
    linarith only [hloop,hpair (a+1),congrArg (d*·) (hpair a)]
  rcases le_total W.s (R/4) with hl|hl
  · linarith only [step,mul_nonneg (mul_nonneg hs.le (show 0 ≤ d by linarith only [hd,hR])) hn,
      mul_le_mul_of_nonneg_right hl hp,mul_nonneg hR.le hp]
  rcases le_total (W.col8 (a+1) v) (d*W.col8 a v) with he|he
  · linarith only [step,mul_le_mul_of_nonneg_left he hs.le,mul_nonneg hR.le hp]
  let F := fun r => W.A v r*(16*W.s*W.col8 (a+1) r+R^2*(W.A^a) r W.j)
  have hsum : F v ≤ ∑ r, F r := by
    refine single_le_sum (f:=F) (fun r _ => mul_nonneg (W.ha v r) ?_) (mem_univ v)
    by_cases hx : r ∈ W.N (a+1)
    · obtain ⟨q,hq,hx'⟩ := hr r hx
      obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,hR'⟩ := h.quart
      have hh := small_loss W.ha W.hd W.hl W.hs r W.j (by omega : 2 ≤ a+1) hq
        (W.inN.mp hx) (W.inN.mp hx') i j k l hij hik hil hjk hjl hkl
      rw [← hR',Nat.add_sub_cancel] at hh
      unfold col8
      linarith only [hh]
    exact add_nonneg (mul_nonneg (by positivity) (le_of_not_gt fun z => hx (W.inN.mpr z)))
      (mul_nonneg (sq_nonneg _) (powers_nn W.ha _ _ _))
  have hfull : ∑ r, F r = 16*W.s*W.col8 (a+2) v+R^2*(W.A^(a+1)) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) (16*W.s),mul_left_comm (W.A v _) (R^2),
      sum_add_distrib,← mul_sum,← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  have h₁ : R^2*W.col8 (a+1) v ≤ 4*W.s*R*W.col8 (a+1) v := by
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hR.le hp)]
  have h₂ : R^2*W.col8 a v ≤ 22/10*R*W.col8 (a+1) v := by
    linarith only [mul_le_mul_of_nonneg_left he hR.le,
      mul_le_mul_of_nonneg_right hd (mul_nonneg hR.le hn),mul_nonneg (sq_nonneg R) hn]
  rw [hfull] at hsum
  unfold F at hsum
  apply le_of_mul_le_mul_left _ hs
  linarith only [hsum,h₁,mul_le_mul_of_nonneg_left h₂ hs.le,congrArg (R^2*·) (hpair a),
    mul_le_mul_of_nonneg_right hv (mul_nonneg hs.le hp),
    mul_nonneg (W.ha v v) (mul_nonneg (sq_nonneg R) (powers_nn W.ha a v W.j)),
    mul_nonneg (mul_nonneg hs.le hR.le) hp]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

namespace ChargedBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} {m : ℕ} (D : W.ChargedBlock R ρ u v t m)
include D

lemma highStep (h2 : W.N (m+2) = {t})
    (h3 : ∀ x ∈ W.N (m+3), ∃ q, m+3 < q ∧ x ∈ W.N q)
    {r : Fin 6} (hne : r ≠ t) (hd : 77/100*R-W.A t t ≤ W.A r r) :
    (38/100*R-W.A t t)*W.col8 (m+3) r ≤ W.col8 (m+4) r := by
  have h₂ : 0 ≤ W.col8 (m+2) r := by
    refine le_of_not_gt fun h => hne ?_
    have hh := W.inN.mpr h
    rwa [h2,mem_singleton] at hh
  have h₃ : 0 ≤ W.col8 (m+3) r := by
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := h3 r (W.inN.mpr hn)
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.spec.quart
    have hh := (chargedCube W.ha W.hd W.hl W.hs r W.j (by omega : 3 ≤ m+3) hq hn
      (W.inN.mp hq') a b c d hab hac had hbc hbd hcd).2
    linarith only [hh,hd,D.low,D.spec.pos,hR]
  have hh := W.chargedLoop D.spec (a:=m+2) (by omega) h3
    (by linarith only [D.low] : 47/100*R ≤ 77/100*R-W.A t t) hd h₂ h₃
  linarith only [hh]

lemma fifthLoss (h2 : W.N (m+2) = {t})
    (h4 : ∀ x ∈ W.N (m+4), ∃ q, m+4 < q ∧ x ∈ W.N q) (r : Fin 6) :
    -(W.s*(R^2/12)*(-W.col8 (m+2) t)) ≤ W.A t r*W.col8 (m+4) r := by
  have ht : t ∈ W.N (m+2) := by rw [h2]; simp
  have hp : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp ht)
  by_cases hn : r ∈ W.N (m+4)
  case neg =>
    exact le_trans (neg_nonpos.mpr (by positivity [W.hs.le]))
      (mul_nonneg (W.ha _ _) (le_of_not_gt fun h => hn (W.inN.mpr h)))
  obtain ⟨q,hq,hq'⟩ := h4 r hn
  have hc := (W.mixLoop D.spec (m:=m+1) (by omega) hn hq hq').2
  have he : (W.A^2) r t*W.A t r ≤ (W.A^3) r r := by
    rw [pow_succ W.A 2,Matrix.mul_apply]
    exact single_le_sum (f:=fun j => (W.A^2) r j*W.A j r)
      (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ t)
  have hl : (W.A^2) r t*W.col8 (m+2) t ≤ W.col8 (m+4) r := by
    have hh : (∑ j ∈ ({t} : Finset (Fin 6)), (W.A^2) r j*W.col8 (m+2) j) ≤ W.col8 (m+4) r := by
      rw [show W.col8 (m+4) r = _ from (W.mixSum (m+2) 2 r).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hj ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using hh
  linarith only [mul_le_mul_of_nonneg_right (he.trans hc) hp.le,mul_le_mul_of_nonneg_left hl (W.ha t r)]

set_option maxHeartbeats 1200000 in
lemma fifthStrong (h2 : W.N (m+2) = {t})
    (h3 : ∀ x ∈ W.N (m+3), ∃ q, m+3 < q ∧ x ∈ W.N q)
    (h4 : ∀ x ∈ W.N (m+4), ∃ q, m+4 < q ∧ x ∈ W.N q) :
    W.s*(3/10*R)^2*(-W.col8 (m+2) t) ≤ W.col8 (m+5) t := by
  have hn : t ∈ W.N (m+2) := by rw [h2]; simp
  have ht : 0 ≤ W.col8 (m+1) t := le_of_not_gt fun h => W.near (W.inN.mpr h) hn
  have hZ : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp hn)
  have hs := W.hs
  have hr := D.spec.pos
  let P := ({u,v,t} : Finset (Fin 6))
  let Z := -W.col8 (m+2) t
  let H := 17/100*R^2+94/100*R*W.s
  have hE : 0 ≤ ∑ j ∈ Pᶜ, W.A t j*W.A j t :=
    sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hD : 94/100*R ≤ W.A u u+W.A v v := by
    linarith only [D.spec.small,D.diag,D.spec.diag u,D.spec.diag v]
  have hG : H*Z ≤ W.A t u*W.col8 (m+3) u+W.A t v*W.col8 (m+3) v := by
    unfold H Z
    unfold P at hE
    linarith only [D.reverseThird h2,mul_nonneg D.positive.le ht,mul_nonneg hE hZ.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hs.le) hZ.le]
  have hu := D.highStep h2 h3 D.hut (by linarith only [D.mass.1,D.mass.2,D.spec.diag v,D.spec.small])
  have hv := D.highStep h2 h3 D.hvt (by linarith only [D.mass.1,D.mass.2,D.spec.diag u,D.spec.small])
  have hP : 38/100*R*(H*Z) ≤ ∑ j ∈ P, W.A t j * W.col8 (m+4) j := by
    unfold P
    rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt]
    have hh : H*Z ≤ W.col8 (m+4) t := D.reverseFourth h2
    linarith only [mul_le_mul_of_nonneg_left hu (W.ha t u),mul_le_mul_of_nonneg_left hv (W.ha t v),
      mul_le_mul_of_nonneg_left hh (W.ha t t),
      mul_le_mul_of_nonneg_left hG (by linarith only [D.low,hr] : 0 ≤ 38/100*R-W.A t t)]
  have hB : ∑ _j ∈ Pᶜ, -(W.s*(R^2/12)*Z) ≤ ∑ j ∈ Pᶜ, W.A t j*W.col8 (m+4) j :=
    sum_le_sum fun j _ => D.fifthLoss h2 h4 j
  rw [sum_const,show Pᶜ.card=3 from D.card,nsmul_eq_mul] at hB
  norm_num only [Nat.cast_ofNat] at hB
  have hf := add_le_add hP hB
  rw [sum_add_sum_compl] at hf
  have he : ∑ j, W.A t j*W.col8 (m+4) j = W.col8 (m+5) t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [he] at hf
  unfold H Z at hf
  linarith only [hf,mul_pos (pow_pos hr 3) hZ,mul_pos (mul_pos (pow_pos hr 2) hs) hZ]

end ChargedBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma rotatePushFull {a p r L t : ℕ} (hap : a < p) (hpr : p ≤ r) (hr : r ≤ a+L) (ht : L < t)
    {d M : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ M)
    (hout : r = a+L ∨ ∀ v ∈ W.N a, d ≤ W.A v v)
    (hgain : ∀ v ∈ W.N a, d^(r-a-1)*(W.s*(-W.col8 a v)) ≤ W.col8 r v)
    (hnon : ∀ x, 0 ≤ W.col8 r x+M*(W.A^(t-L)) x W.j)
    (hret : W.N p ⊆ W.N (p+L)) (i : Fin 6) :
    -(W.s*d^(L-1))*W.col8 p i ≤ M*(W.A^(p+t-r)) i W.j := by
  let bnd := W.s*d^(L-1)
  let D := p+L-r
  have hbnd : 0 ≤ bnd := mul_nonneg W.hs.le (pow_nonneg hd _)
  by_cases hi : i ∈ W.N p
  case neg =>
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbnd)
      (le_of_not_gt fun h => hi (W.inN.mpr h))).trans (mul_nonneg hm (powers_nn W.ha _ _ _))
  have hjump (x : Fin 6) (k : ℕ) (hk : k ≤ a+L-r) (hx : x ∈ W.N a) :
      (W.A^(p-a)) i x*d^k ≤ (W.A^(p-a+k)) i x := by
    rcases hout with he|ho
    · rw [show k=0 by omega,pow_zero,mul_one,Nat.add_zero]
    have he : d ≤ W.A x x := ho x hx
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ d,← mul_assoc,← Nat.add_assoc (p-a) k 1,pow_succ W.A (p-a+k),Matrix.mul_apply]
      exact (mul_le_mul (ih (by omega)) he (by positivity) (powers_nn W.ha _ _ _)).trans
        (single_le_sum (f:=fun j => (W.A^(p-a+k)) i j*W.A j x)
          (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
  have term (x : Fin 6) :
      -bnd*((W.A^(p-a)) i x*W.col8 a x) ≤
        (W.A^D) i x*(W.col8 r x+M*(W.A^(t-L)) x W.j) := by
    rcases le_or_gt 0 (W.col8 a x) with hprev|hprev
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbnd)
        (mul_nonneg (powers_nn W.ha _ _ _) hprev)).trans (mul_nonneg (powers_nn W.ha _ _ _) (hnon x))
    have hj := hjump x (a+L-r) le_rfl (W.inN.mpr hprev)
    rw [show p-a+(a+L-r)=D by unfold D; omega] at hj
    have hg := (hgain x (W.inN.mpr hprev)).trans (le_add_of_nonneg_right
      (mul_nonneg hm (powers_nn W.ha (t-L) x W.j)))
    refine (le_of_eq ?_).trans (mul_le_mul hj hg
      (mul_nonneg (pow_nonneg hd _) (mul_nonneg W.hs.le (neg_nonneg.mpr hprev.le)))
      (powers_nn W.ha _ _ _))
    unfold bnd
    rw [show L-1=a+L-r+(r-a-1) by omega,pow_add]
    ring
  have hall := sum_le_sum (s:=univ) (fun x _ => term x)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^D) i _) M,← mul_sum] at hall
  rw [W.mixSum,W.mixSum,← Matrix.mul_apply,← pow_add,show a+(p-a)=p by omega,
    show r+D=p+L by unfold D; omega,show D+(t-L)=p+t-r by unfold D; omega] at hall
  exact hall.trans (add_le_of_nonpos_left (W.inN.mp (hret hi)).le)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma rotateThree (h : W.Spectral R ρ) {a p r L t b : ℕ} (hbr : b ≤ r)
    (hap : a < p) (hpr : p ≤ b) (hr : r ≤ a+L) (ht : L < t)
    (hL : 2 ≤ L) (hL' : L = 3) (hp : p+L ≤ 8)
    (hout : r = a+L ∨ ∀ v ∈ W.N a, 3/10*R ≤ W.A v v)
    (hgain : ∀ v ∈ W.N a, (3/10*R)^(r-a-1)*(W.s*(-W.col8 a v)) ≤ W.col8 r v)
    (hlate : ∀ x ∈ W.N b, x ∈ W.N t ∧ ∃ q, t < q ∧ x ∈ W.N q)
    (hret : W.N p ⊆ W.N (p+L)) : False := by
  let d := 3/10*R
  let c := W.s*d^(L-1)
  have hR := h.pos
  have hd : 0 < d := by unfold d; positivity
  have hc : R*(R/2)^(L-2)/6 < d^(L-1) := by
    unfold d
    subst L
    norm_num

    linarith only [hR,pow_pos hR 2,pow_pos hR 3,pow_pos hR 4]
  let g := fun x => -W.col8 b x / (W.A^(t-L)) x W.j
  have hN : (W.N b).Nonempty := ⟨W.v b, W.v_in b (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N b) g hN
  let M := g i
  have hY (x : Fin 6) (hx : x ∈ W.N b) :
      0 < (W.A^(t-L)) x W.j ∧ (W.A^t) x W.j < c*(W.A^(t-L)) x W.j := by
    obtain ⟨htx,q,hq,hq'⟩ := hlate x hx
    obtain ⟨h1,h2⟩ := W.shortEntryAny h hL ht htx hq hq'
    exact ⟨h1,h2.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc W.hs) h1)⟩
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi).1
  have eqi : W.col8 b i = - M * (W.A^(t-L)) i W.j := by
    dsimp [M,g]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).1.ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 b x + M*(W.A^(t-L)) x W.j := by
    by_cases hx : x ∈ W.N b
    · have hh := (div_le_iff₀ (hY x hx).1).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _
  have hprop (i) : 0 ≤ W.col8 r i + M*(W.A^(t+(r-b)-L)) i W.j := by
    have hn : 0 ≤ ∑ j, (W.A^(r-b)) i j*(W.col8 b j+M*(W.A^(t-L)) j W.j) := sum_nonneg
      fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (hnon j)
    simp_rw [mul_add,mul_left_comm ((W.A^(r-b)) i _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show b+(r-b)=r by omega,
      show r-b+(t-L)=t+(r-b)-L by omega] at hn
    exact hn
  have hc' := W.rotatePushFull hap (hpr.trans hbr) hr (show L < t+(r-b) by omega) hd.le hMpos.le hout hgain hprop hret
  have hh := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hc' x) (powers_nn W.ha (b-p) i x)
  change (∑ x, (W.A^(b-p)) i x*(-c*W.col8 p x)) ≤ _ at hh
  simp only [mul_left_comm ((W.A^(b-p)) i _) (-c),mul_left_comm ((W.A^(b-p)) i _) M,
    ← mul_sum] at hh
  rw [W.mixSum,← Matrix.mul_apply,← pow_add,show p+(b-p)=b by omega,
    show b-p+(p+(t+(r-b))-r)=t by omega,eqi] at hh
  linarith only [hh,mul_lt_mul_of_pos_left (hY i hi).2 hMpos]

set_option maxHeartbeats 800000 in
lemma chargedThreeEnd {m : ℕ} {u v t : Fin 6} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hdup : ∀ i ∉ ({u,v,t} : Finset (Fin 6)), i=W.j ∨ i ∈ W.N 8 ∨ ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q)
    (he : ∀ k, k ≤ 1 → W.N (m+k) ⊆ ({u,v,t} : Finset (Fin 6)))
    (h2 : W.N (m+2) = {t}) {J : ℕ}
    (hJ : J=1 ∨ J=2)
    (h3 : ∀ i ∈ W.N (m+3), ∃ q, m+3 < q ∧ i ∈ W.N q)
    (h4 : ∀ i ∈ W.N (m+4), ∃ q, m+4 < q ∧ i ∈ W.N q)
    (h8 : m+2+J+3 ≤ 8)
    (hret : W.N (m+2+J) ⊆ W.N (m+2+J+3)) : False := by
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ i)
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  have h := (W.duoAt hz hy hy').1
  let R := ∑ i ∈ (univ.erase z).erase y,W.l i
  have hr : 0 < R := h.pos
  have hn : t ∈ W.N (m+2) := by rw [h2]; simp
  rcases le_total (W.A t t) (3/10*R) with hd|hd
  · have D := W.chargedBlockAny hz hy hy' huv hut hvt hd hdup he
    refine W.rotateThree h (b:=m+4) (a:=m+2) (r:=m+5) (t:=m+4) (L:=3) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by decide) rfl h8 (.inl rfl)
      ?_ (fun x hx => ⟨hx,h4 x hx⟩) hret
    intro x hx
    rw [h2,mem_singleton] at hx
    subst x
    rw [show m+5-(m+2)-1=2 by omega,← mul_assoc,mul_comm _ W.s]
    exact D.fifthStrong h2 h3 h4
  have ht (x) (hx : x ∈ W.N (m+2)) : 3/10*R ≤ W.A x x := by
    rw [h2,mem_singleton] at hx
    exact hx.symm ▸ hd
  refine W.rotateThree h (b:=m+4) (a:=m+2) (r:=m+4) (t:=m+4) (L:=3) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by decide) rfl h8 (.inr ht)
    ?_ (fun x hx => ⟨hx,h4 x hx⟩) hret
  intro x hx
  rw [show m+4-(m+2)-1=1 by omega,pow_one]
  exact W.chargedMix h (m:=m+1) hx (ht x hx) h3

end NLA.Statements.MF15.Eight
