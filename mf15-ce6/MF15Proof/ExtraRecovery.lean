import MF15Proof.FiveRowPaths

/-! Restrict the support of a layer containing an extra negative.
Recover past two layers with a common support restriction. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma extraLoss {R ρ : ℝ} (h : W.Spectral R ρ) {r : Fin 6}
    (hr : r ∈ W.N 3) {q : ℕ} (hq : 3 < q) (hn : r ∈ W.N q) :
    0 ≤ W.col8 3 r + (W.s*R/6)*W.A r W.j := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hh := (tight_local W.ha W.hd W.hl W.hs r W.j le_rfl hq
    (W.inN.mp hr) (W.inN.mp hn) a b c d hab hac had hbc hbd hcd).1
  rw [← hR] at hh
  have h0 := no_third W.ha W.hd W.hl W.hs (W.inN.mp hr) (W.inN.mp hn) hq.ne 0 (by decide) (by omega)
  have h1 := lev_pair W.hd W.hs 1 r W.j
  rw [pow_one] at h1
  have h2 : lev W.S W.l W.s 2 r W.j ≤ W.A r W.j :=
    by linarith only [h1,mul_nonneg W.hs.le h0]
  change 6*lev W.S W.l W.s 3 r W.j ≤ R*lev W.S W.l W.s 2 r W.j at hh
  unfold col8
  linarith only [lev_pair W.hd W.hs 3 r W.j,powers_nn W.ha 3 r W.j,
    mul_le_mul_of_nonneg_left hh W.hs.le,mul_le_mul_of_nonneg_left h2 (mul_pos W.hs h.pos).le]

lemma crossPush {R : ℝ} {i u v : Fin 6} (huv : u ≠ v)
    (hu : 2*W.s ≤ W.A u u) (hv : 2*W.s ≤ W.A v v)
    (hc : 2/5*R^3 < W.crossTri i u v) (h0 : W.N 0 ⊆ {u,v}) (hi : i ∉ W.N 0) :
    (R^3/5-W.s^3)*W.A i W.j ≤ W.A i u*W.col8 3 u+W.A i v*W.col8 3 v := by
  have h1 := lev_pair W.hd W.hs 1 i W.j
  rw [pow_one] at h1
  have hh : W.col8 1 i ≤ W.A i W.j := by
    have hn : 0 ≤ lev W.S W.l W.s (0+1) i W.j := le_of_not_gt fun he => hi (W.inN.mpr he)
    unfold col8
    linarith only [h1,mul_nonneg W.hs.le hn]
  unfold crossTri at hc
  linarith only [mul_le_mul_of_nonneg_right hc.le (W.ha i W.j),
    mul_le_mul_of_nonneg_left (W.crossFirst huv h0 i) (sq_nonneg W.s),
    mul_le_mul_of_nonneg_left hh (pow_pos W.hs 3).le,
    mul_le_mul_of_nonneg_left (W.crossStep i u v hu) (W.ha i u),
    mul_le_mul_of_nonneg_left (W.crossStep i v u hv) (W.ha i v)]

lemma crossDebit {R ρ : ℝ} (h : W.Spectral R ρ) {i u v : Fin 6} (huv : u ≠ v)
    (h2 : i ∈ W.N 2) (hi : i ∉ W.N 0)
    (h3 : ∀ r ∈ W.N 3, r ∉ ({u,v} : Finset _) → ∃ q, 3 < q ∧ r ∈ W.N q) :
    W.A i u*W.col8 3 u+W.A i v*W.col8 3 v ≤ W.col8 4 i+(W.s^2*R/6)*W.A i W.j := by
  let F := fun r => W.A i r*(W.col8 3 r+(W.s*R/6)*W.A r W.j)
  have hn (r) (hru : r ≠ u) (hrv : r ≠ v) : 0 ≤ F r := by
    refine mul_nonneg (W.ha _ _) ?_
    by_cases hr : r ∈ W.N 3
    · obtain ⟨q,hq,hq'⟩ := h3 r hr (by simp [hru,hrv])
      exact W.extraLoss h hr hq hq'
    exact add_nonneg (le_of_not_gt fun he => hr (W.inN.mpr he))
      (mul_nonneg (div_nonneg (mul_pos W.hs h.pos).le (by norm_num)) (W.ha _ _))
  have hh := pair_lower F u v huv hn
  have he : ∑ r, F r = W.col8 4 i+(W.s*R/6)*(W.A^2) i W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A i _) (W.s*R/6),sum_add_distrib,← mul_sum,← Matrix.mul_apply,
      ← lev_next W.hd,← sq]
  rw [he] at hh
  have h1 := lev_pair W.hd W.hs 1 i W.j
  rw [pow_one] at h1
  have ht : (W.A^2) i W.j ≤ W.s*W.A i W.j := by
    have hn : 0 ≤ lev W.S W.l W.s (0+1) i W.j := le_of_not_gt fun he => hi (W.inN.mpr he)
    linarith only [lev_pair W.hd W.hs 2 i W.j,W.inN.mp h2,
      congrArg (fun a => W.s*a) h1,mul_nonneg (sq_nonneg W.s) hn]
  have hp := mul_pos W.hs h.pos
  unfold F at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht hp.le,
    mul_nonneg hp.le (mul_nonneg (W.ha i u) (W.ha u W.j)),
    mul_nonneg hp.le (mul_nonneg (W.ha i v) (W.ha v W.j))]

lemma extraUnselected {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.cutRow r)
    (h0 : W.N 0 ⊆ {u,v}) (h4 : i ∈ W.N 4)
    (h3 : W.N 3 ⊆ {u,v} ∨ (i ∈ W.N 2 ∧
      ∀ r ∈ W.N 3, r ∉ ({u,v} : Finset _) → ∃ q, 3 < q ∧ r ∈ W.N q)) : False := by
  have hi : i ∉ W.N 0 := by
    intro hh
    have := h0 hh
    simp [hui.symm,hvi.symm] at this
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have hd : W.A i i ≤ W.s := by
    by_cases hn : i ∈ W.N 2
    · exact (W.fresh_lt (m:=0) hn hi).le
    exact (W.fresh_lt (m:=2) h4 hn).le
  obtain ⟨hu,hv,hc⟩ := W.deepCut hz hx hx' hs huv hui hvi hd hall
  change W.s ≤ 6/100*R at hs
  change R ≤ _ at hu hv
  have hh := W.crossPush huv (by linarith only [hr,hu,hs]) (by linarith only [hr,hv,hs]) hc h0 hi
  have hpay : W.s^2*R/6 ≤ R^3/5-W.s^3 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ W.hs.le hs 2) hr.le,
      pow_le_pow_left₀ W.hs.le hs 3,pow_pos hr 3]
  have hf := (mul_le_mul_of_nonneg_right hpay (W.ha i W.j)).trans hh
  have hneg : W.col8 4 i < 0 := W.inN.mp h4
  rcases h3 with h3 | ⟨h2,h3⟩
  · have hn : W.A i u*W.col8 3 u+W.A i v*W.col8 3 v ≤ W.col8 4 i := by
      unfold col8
      conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
      refine pair_lower (fun r => W.A i r*lev W.S W.l W.s (3+1) r W.j) u v huv ?_
      intro r hru hrv
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun he => ?_)
      have := h3 (W.inN.mpr he)
      simp [hru,hrv] at this
    exact hneg.not_ge ((mul_nonneg (by positivity : 0 ≤ W.s^2*R/6) (W.ha i W.j)).trans (hf.trans hn))
  have hcost := W.crossDebit h huv h2 hi h3
  change _ ≤ W.col8 4 i+(W.s^2*R/6)*W.A i W.j at hcost
  linarith only [hcost,hf,hneg]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma shiftScalar {R r x m T : ℝ} (hr : 53/100*R ≤ r) (hR : 0 < R) (hx0 : R ≤ 4*x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    3/2*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  have hx : 0 ≤ x := by linarith only [hx0,hR]
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 3/2*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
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
lemma shiftSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 53/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    3/2*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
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
  linarith only [hs,shiftScalar hr hR hx0 hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma commonScalar {R r x m T : ℝ} (hr : 77/100*R ≤ r) (hR : 0 < R) (hx0 : R ≤ 4*x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    9/4*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  have hx : 0 ≤ x := by linarith only [hx0,hR]
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 9/4*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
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
lemma commonSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 77/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    9/4*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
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
  linarith only [hs,commonScalar hr hR hx0 hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure CommonBlock (W : Eight) (R ρ : ℝ) (u v t : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  bound : 77/100*R ≤ ρ → ∀ T : ℝ, 1-18/100*R ≤ T →
    9/4*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace
  hs : W.s ≤ R/5
  huv : u ≠ v
  hut : u ≠ t
  hvt : v ≠ t
  low : W.A t t ≤ 3/10*R
  early : ∀ k, k ≤ 1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6))
  budget : ∀ i ∉ ({u,v,t} : Finset (Fin 6)),
    W.A i i ≤ 6/100*R ∧ (W.A^3) i i ≤ R^3/8

namespace CommonBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.CommonBlock R ρ u v t)
include D

lemma card : ({u,v,t} : Finset (Fin 6))ᶜ.card = 3 := by
  rw [card_compl]
  simp [D.huv,D.hut,D.hvt]

lemma mass : 1-18/100*R ≤ W.A u u+W.A v v+W.A t t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, W.A i i ≤ ∑ _i ∈ Bᶜ, 6/100*R := by
    refine sum_le_sum fun i hi => ?_
    exact (D.budget i (mem_compl.mp hi)).1
  have ht := sum_add_sum_compl B (fun i => W.A i i)
  rw [W.tr] at ht
  unfold B at hh ht
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  simp only [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset (Fin 6))),sum_pair D.hvt] at ht
  linarith only [hh,ht,D.spec.pos]

lemma diag : 77/100*R ≤ W.A u u+W.A v v-ρ := by
  linarith only [D.mass,D.low,D.spec.small]

lemma pair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
  let r := 1-ρ
  have hr := D.spec.pos
  have hr0 : 5*R ≤ 4*r := D.spec.small
  have hl : 0 ≤ r-48/100*R := by linarith only [hr0,hr]
  have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
    have ht' : r-48/100*R ≤ W.A u u+W.A v v-ρ := by
      unfold r
      linarith only [D.mass,D.low]
    linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
  have hj := D.square
  unfold SquareBound at hj
  unfold r at hh
  linarith only [W.triSquare u v t D.huv D.hut D.hvt,hj,hh,sq_nonneg (W.A t t)]

lemma positive : 0 < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, (W.A^3) i i ≤ ∑ _i ∈ Bᶜ, R^3/8 := by
    refine sum_le_sum fun i hi => ?_
    exact (D.budget i (mem_compl.mp hi)).2
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hh hl
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hg := D.bound (by linarith only [D.diag,D.spec.diag u,D.spec.diag v]) _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t D.huv D.hut D.hvt) hp]

end CommonBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace CommonBlock
variable {W : Eight} {R ρ : ℝ} {t u v : Fin 6} (D : W.CommonBlock R ρ u v t)
include D

lemma step (i : Fin 6) :
    -W.s*W.col8 1 i ≤ W.A i u*W.col8 1 u+(W.A i v*W.col8 1 v+W.A i t*W.col8 1 t) ∧
    W.A i u*W.col8 1 u+(W.A i v*W.col8 1 v+W.A i t*W.col8 1 t) ≤ W.col8 2 i := by
  rw [← sum_pair (f:=fun j => W.A i j*W.col8 1 j) D.hvt,
    ← sum_insert (f:=fun j => W.A i j*W.col8 1 j) (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _))]
  have hsum (k : ℕ) (hk : k ≤ 1) :
      (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A i j*W.col8 k j) ≤ W.col8 (k+1) i := by
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    exact D.early _ hk (W.inN.mpr hneg)
  refine ⟨?_,hsum 1 le_rfl⟩
  refine le_trans (mul_le_mul_of_nonpos_left (hsum 0 (by decide)) (neg_nonpos.mpr W.hs.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp : -W.s*W.col8 0 j ≤ W.col8 1 j := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 j W.j,powers_nn W.ha 1 j W.j]
  linarith only [mul_le_mul_of_nonneg_left hp (W.ha i j)]

lemma spare (hn : t ∈ W.N 1) : (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) ≤
      (ρ+W.s)*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) := by
  have hr := D.spec.pos
  have hd : 0 < W.A u u+W.A v v-ρ := lt_of_lt_of_le (by positivity) D.diag
  refine spareBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u) (W.ha u t)
    (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (neg_pos.mpr (W.inN.mp hn))
    hd (by linarith only [D.spec.diag u,D.spec.diag v,hd])
    (D.spec.diag u) (D.spec.diag v) (by linarith only [hd]) D.pair D.positive ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (D.step u).1
  · simpa [add_assoc] using (D.step u).2
  · simpa [add_assoc] using (D.step v).1
  · simpa [add_assoc] using (D.step v).2
  simpa [add_assoc] using (D.step t).1

end CommonBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace CommonBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.CommonBlock R ρ u v t)
include D

lemma keepSquare :
    W.A u u^2 + W.A v v^2 + W.A t t^2 +
      2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u) +
      2*(∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t) ≤ (W.A^2).trace := by
  let B : Finset (Fin 6) := {u,v,t}
  let f := fun (i j : Fin 6) => W.A i j*W.A j i
  have hx (i j) : 0 ≤ f i j := mul_nonneg (W.ha _ _) (W.ha _ _)
  have ht : t ∈ B := by simp [B]
  have hi : ∑ r ∈ Bᶜ, f t r ≤ ∑ i ∈ B, ∑ r ∈ Bᶜ, f i r :=
    single_le_sum (f:=fun i => ∑ r ∈ Bᶜ, f i r) (fun _ _ => sum_nonneg fun _ _ => hx _ _) ht
  have ho : ∑ r ∈ Bᶜ, f t r ≤ ∑ r ∈ Bᶜ, ∑ j, f r j := by
    refine sum_le_sum fun r _ => ?_
    rw [show f t r = f r t from mul_comm _ _]
    exact single_le_sum (f:=f r) (fun _ _ => hx _ _) (mem_univ _)
  have htr : (W.A^2).trace =
      (∑ i ∈ B, ∑ j ∈ B, f i j) + (∑ i ∈ B, ∑ j ∈ Bᶜ, f i j) + ∑ i ∈ Bᶜ, ∑ j, f i j := by
    rw [← sum_add_distrib]
    simp_rw [sum_add_sum_compl]
    simp [f,sq,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [htr]
  have hm := add_le_add (add_le_add (le_refl (∑ i ∈ B, ∑ j ∈ B, f i j)) hi) ho
  refine le_trans (le_of_eq ?_) hm
  simp [B,f,D.huv,D.hut,D.hvt]
  ring

lemma keepDet :
    (ρ+W.s)*(∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t) < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, (W.A^3) i i ≤ ∑ _i ∈ Bᶜ, R^3/8 := by
    refine sum_le_sum fun i hi => ?_
    exact (D.budget i (mem_compl.mp hi)).2
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hh hl
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hg := D.bound (by linarith only [D.diag,D.spec.diag u,D.spec.diag v]) _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hx : 0 ≤ W.A u u+W.A v v+W.A t t-(ρ+W.s) := by
    linarith only [D.diag,D.hs,D.spec.pos,W.ha t t]
  have he : 0 ≤ ∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t :=
    sum_nonneg fun r _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left D.keepSquare hp,mul_nonneg hx he]

lemma keepThird (hn : t ∈ W.N 1) (hsub : ∀ r ∈ W.N 1, r = t) :
    0 < W.col8 3 t := by
  let B : Finset (Fin 6) := {u,v,t}
  let V := -W.col8 1 t
  let E := ∑ r ∈ Bᶜ, W.A t r*W.A r t
  have hv : 0 < V := neg_pos.mpr (W.inN.mp hn)
  have hd : 0 < W.A u u+W.A v v-ρ := lt_of_lt_of_le (by have := D.spec.pos; positivity) D.diag
  have hp : 0 < ρ+W.s := add_pos (by linarith only [D.spec.rho]) W.hs
  have hcore : E*V < W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
    apply lt_of_mul_lt_mul_left _ hp.le
    have hh : (ρ+W.s)*E < W.detOut u v t := D.keepDet
    unfold V at *
    linarith only [D.spare hn,mul_lt_mul_of_pos_right hh hv,
      mul_pos (mul_pos hp (mul_pos W.hs hd)) hv]
  have hl (r) : W.A r t*W.col8 1 t ≤ W.col8 2 r := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    rw [← add_sum_erase _ _ (mem_univ t)]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun i hi => mul_nonneg (W.ha _ _)
      (le_of_not_gt fun h => (mem_erase.mp hi).1 (hsub i (W.inN.mpr h)))
  have hout : -(E*V) ≤ ∑ r ∈ Bᶜ, W.A t r*W.col8 2 r := by
    unfold E V
    rw [mul_neg,neg_neg,sum_mul]
    exact sum_le_sum fun r _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl r) (W.ha _ _)
  have ht' : 0 ≤ W.col8 2 t := le_of_not_gt fun h => W.near hn (W.inN.mpr h)
  have he : W.col8 3 t = (∑ r ∈ B, W.A t r*W.col8 2 r) + ∑ r ∈ Bᶜ, W.A t r*W.col8 2 r := by
    rw [sum_add_sum_compl]
    unfold col8
    rw [lev_next W.hd,Matrix.mul_apply]
  unfold B at he hout
  rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at he
  linarith only [he,hcore,hout,mul_nonneg (W.ha t t) ht']

end CommonBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma keepHigh {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3) (he : ∀ i ∈ U, W.cutRow i)
    (hearly : ∀ k, k ≤ 1 → W.N k ⊆ Uᶜ) (hsing : ∀ i ∈ W.N 1, ∀ j ∈ W.N 1, i = j)
    {t : Fin 6} (hn : t ∈ W.N 1) (ht : t ∈ W.N 3) :
    3/10*(∑ i ∈ (univ.erase z).erase x, W.l i) < W.A t t := by
  by_contra! hlow
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have ht' := hearly 1 (by decide) hn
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
  have D : W.CommonBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.commonSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,hlow,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      exact fun k hk => hearly k (by omega)
    rw [← heq]
    intro i hi
    obtain ⟨ha,hb⟩ := W.cutRowBound hz hx hx' hs (he i (by simpa using hi))
    exact ⟨ha.le.trans hs,hb⟩
  exact (W.inN.mp ht).not_ge (D.keepThird hn (fun i hi => hsing i hi t hn)).le

lemma keepFour {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3) (he : ∀ i ∈ U, W.cutRow i)
    (hearly : ∀ k, k ≤ 1 → W.N k ⊆ Uᶜ) (hsing : ∀ i ∈ W.N 1, ∀ j ∈ W.N 1, i = j) (hn : W.N 3 ⊆ W.N 1)
    (hret : W.N 4 ⊆ W.N 6 ∨ W.N 4 ⊆ W.N 7) : False := by
  have h := (W.duoAt hz hx hx').1
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have hd : 0 ≤ 3/10*R := by positivity
  have hout : ∀ t ∈ W.N (4-1), 3/10*R ≤ W.A t t := fun t ht =>
    (W.keepHigh hz hx hx' hs hc he hearly hsing (hn ht) ht).le
  rcases hret with hret|hret
  · apply W.shortCommon h (p:=4) (L:=2) (by decide) (by decide) (by decide) hd _ hout hret
    change R*(R/2)^0/6 ≤ (3/10*R)^1
    linarith only [hr]
  apply W.shortCommon h (p:=4) (L:=3) (by decide) (by decide) (by decide) hd _ hout hret
  change R*(R/2)^1/6 ≤ (3/10*R)^2
  linarith only [sq_nonneg R]

end NLA.Statements.MF15.Eight
