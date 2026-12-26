import MF15Proof.TinyCubes

/-! Bound a repeated dip and its row using the second and third moments. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

noncomputable def crossTri (i u v : Fin 6) : ℝ :=
  W.A i u*W.A u v*W.A v i + W.A i v*W.A v u*W.A u i

lemma crossTrace {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hu : W.A i i ≤ W.A u u) (hv : W.A i i ≤ W.A v v) :
    let T := W.A u u+W.A v v
    let P : Finset (Fin 6) := {u,v,i}
    T^3-3*T*(W.A^2).trace+2*W.triSum P P P ≤ 6*W.crossTri i u v := by
  intro T P
  have h := mul_le_mul_of_nonneg_left (W.triSquare u v i huv hui hvi)
    (add_nonneg (W.ha u u) (W.ha v v))
  have h' : 0 ≤ 3*T-2*W.A i i := by unfold T; linarith only [hu,hv,W.ha i i]
  simp [P,triSum,crossTri,huv,hui,hvi]
  unfold T at h' ⊢
  linarith only [h,mul_nonneg h' (sq_nonneg (W.A i i)),
    mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (W.ha i v) (W.ha v i)),
    mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg (W.ha i u) (W.ha u i))]

lemma crossStep (i u v : Fin 6) (hu : 2*W.s ≤ W.A u u) :
    W.A u v*W.A v i*W.A i W.j/2 + W.s^2*W.col8 1 u ≤ W.col8 3 u := by
  have h (k : ℕ) (a b : Fin 6) : W.A a b*(W.A^k) b W.j ≤ (W.A^(k+1)) a W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f:=fun r => W.A a r*(W.A^k) r W.j)
      (fun r _ => mul_nonneg (W.ha a r) (powers_nn W.ha k r W.j)) (mem_univ b)
  have h1 := h 1 v i
  rw [pow_one] at h1
  unfold col8
  linarith only [lev_pair W.hd W.hs 3 u W.j,congrArg (fun x => W.s*x) (lev_pair W.hd W.hs 2 u W.j),
    mul_le_mul_of_nonneg_right hu (powers_nn W.ha 2 u W.j),h 2 u u,h 2 u v,
    mul_le_mul_of_nonneg_left h1 (W.ha u v)]

lemma crossFirst {u v : Fin 6} (huv : u ≠ v) (h0 : W.N 0 ⊆ {u,v}) (i : Fin 6) :
    -W.s*W.col8 1 i ≤ W.A i u*W.col8 1 u+W.A i v*W.col8 1 v := by
  let F := fun r => W.A i r*(W.A r W.j-W.col8 1 r)
  have hh : F u+F v ≤ ∑ r, F r := by
    apply pair_lower F u v huv
    intro r hru hrv
    have hn : 0 ≤ W.col8 0 r := by
      by_contra! hneg
      have ht := h0 (W.inN.mpr hneg)
      simp [hru,hrv] at ht
    have he := lev_pair W.hd W.hs 1 r W.j
    rw [pow_one] at he
    unfold F col8
    exact mul_nonneg (W.ha _ _) (by unfold col8 at hn; linarith only [he,mul_nonneg W.hs.le hn])
  have he : ∑ r, F r = W.s*W.col8 1 i := by
    unfold F col8
    simp_rw [mul_sub,sum_sub_distrib,← Matrix.mul_apply,← lev_next W.hd,← sq]
    linarith only [lev_pair W.hd W.hs 2 i W.j]
  rw [he] at hh
  unfold F at hh
  linarith only [hh,mul_nonneg (W.ha i u) (W.ha u W.j),mul_nonneg (W.ha i v) (W.ha v W.j)]

lemma crossLoss {R : ℝ} (hR : 0 < R)
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hu : 2*W.s ≤ W.A u u) (hv : 2*W.s ≤ W.A v v)
    (hc : R^3/200 < W.crossTri i u v)
    (h0 : W.N 0 ⊆ {u,v}) (h2 : i ∈ W.N 2) (h4 : i ∈ W.N 4) :
    (∑ r ∈ ({u,v} : Finset (Fin 6))ᶜ, W.A i r*W.col8 3 r) <
      (W.s^3-R^3/400)*W.col8 1 i := by
  have hi0 : 0 ≤ W.col8 0 i := by
    by_contra! hn
    have hh := h0 (W.inN.mpr hn)
    simp [hui.symm,hvi.symm] at hh
  have hj : 0 < W.col8 1 i := by
    unfold col8
    have hh : 0 < W.s*lev W.S W.l W.s 2 i W.j := by
      linarith only [W.inN.mp h2,lev_pair W.hd W.hs 2 i W.j,powers_nn W.ha 2 i W.j]
    exact pos_of_mul_pos_right hh W.hs.le
  have hj' : W.col8 1 i ≤ W.A i W.j := by
    have hh := lev_pair W.hd W.hs 1 i W.j
    rw [pow_one] at hh
    unfold col8 at hi0 ⊢
    linarith only [hh,mul_nonneg W.hs.le hi0]
  have ht : R^3/200*W.col8 1 i < W.crossTri i u v * W.A i W.j :=
    (mul_lt_mul_of_pos_right hc hj).trans_le (mul_le_mul_of_nonneg_left hj' (le_trans (by positivity) hc.le))
  have hs := sum_add_sum_compl ({u,v} : Finset _) fun r => W.A i r*W.col8 3 r
  have he : (∑ r, W.A i r*W.col8 3 r) < 0 := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
    exact W.inN.mp h4
  rw [sum_pair huv] at hs
  unfold crossTri at ht
  linarith only [hs,he,ht,mul_le_mul_of_nonneg_left (W.crossFirst huv h0 i) (sq_nonneg W.s),
    mul_le_mul_of_nonneg_left (W.crossStep i u v hu) (W.ha i u),
    mul_le_mul_of_nonneg_left (W.crossStep i v u hv) (W.ha i v)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma deepScalar {R r x m T : ℝ} (hr : T ≤ 2*r) (hgap : x+186/100*R ≤ r) (hxt : R/4 ≤ x) (hR : 0 < R) (hx : 0 ≤ x)
    (_hxr : x ≤ r) (hm : m = min x R) (ht : r+x+76/100*R ≤ T) :
    465/100*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  let L := r+x+76/100*R
  have hp : 0 < r := by linarith only [ht,hr,hR,hx]
  have hz : 0 ≤ r-x-186/100*R := by linarith only [hgap]
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 465/100*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      have hy := sub_nonneg.mpr hxt
      linarith only [mul_nonneg (sq_nonneg (x-R/4)) hR.le,
        mul_nonneg (mul_nonneg hy hz) hR.le,mul_nonneg hy (sq_nonneg R),
        mul_nonneg hz (sq_nonneg R),pow_pos hR 3]
    · rw [hm,min_eq_right h]
      have hy := sub_nonneg.mpr h
      linarith only [mul_nonneg (sq_nonneg (x-R)) hR.le,
        mul_nonneg (mul_nonneg hy hz) hR.le,mul_nonneg hy (sq_nonneg R),
        mul_nonneg hz (sq_nonneg R),pow_pos hR 3]
  have hT : L ≤ T := ht
  have hq : 0 ≤ T^2+T*L+L^2-3*(r^2+x^2+m*R) := by
    linarith only [he,pow_le_pow_left₀ hL hT 2,mul_le_mul_of_nonneg_right hT hL]
  linarith only [hlow,mul_nonneg (sub_nonneg.mpr hT) hq]

variable (W : Eight)
lemma deepSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : T ≤ 2*W.l z) (hsq : T^2 ≤ 2*(W.A^2).trace) (hbound : W.SquareBound R (W.l z)) (hR : 0 < R)
    (ht : 1-24/100*R ≤ T) :
    465/100*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+76/100*R ≤ T := by linarith only [ht,hn]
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
  have hgap : W.l u+186/100*R ≤ W.l z := by
    unfold SquareBound at hbound
    rw [hn] at hbound
    by_contra! hl
    have h0 : 0 ≤ W.l z-W.l u-76/100*R := by linarith only [ht',hr]
    have h1 : W.l z-W.l u-76/100*R ≤ 11/10*R := by linarith only [hl]
    have h2 : 0 ≤ W.l z+W.l u+76/100*R := by have := W.hl u; linarith only [hz,hR,this]
    have hxt : R/4 ≤ W.l u := by
      have hh : ∑ i ∈ B, W.l i ≤ ∑ _i ∈ B, W.l u :=
        sum_le_sum fun i hi => hx i (mem_erase.mp hi).2
      unfold B at hh
      rw [he,sum_const,card_erase_of_mem hu,card_erase_of_mem (mem_univ z),nsmul_eq_mul] at hh
      norm_num at hh
      linarith only [hh]
    linarith only [pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ h2 ht' 2,hsq,hbound,
      mul_le_mul_of_nonneg_right hxt hR.le,pow_pos hR 2]
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  have hxt : R/4 ≤ W.l u := by
    have hh : ∑ i ∈ B, W.l i ≤ ∑ _i ∈ B, W.l u :=
      sum_le_sum fun i hi => hx i (mem_erase.mp hi).2
    unfold B at hh
    rw [he,sum_const,card_erase_of_mem hu,card_erase_of_mem (mem_univ z),nsmul_eq_mul] at hh
    norm_num at hh
    linarith only [hh]
  linarith only [hs,deepScalar hr hgap hxt hR (W.hl u).le hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma deepCut {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hi : W.A i i ≤ W.s)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.cutRow r) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    R ≤ W.A u u ∧ R ≤ W.A v v ∧ 2/5*R^3 < W.crossTri i u v := by
  intro R
  let P : Finset (Fin 6) := {u,v,i}
  have hc : Pᶜ.card = 3 := by rw [card_compl]; simp [P,huv,hui,hvi]
  have h := (W.duoAt hz hx hx').1
  have hR : 0 < R := h.pos
  have hb (r) (hr : r ∈ Pᶜ) : W.A r r < W.s ∧ (W.A^3) r r ≤ R^3/8 :=
    W.cutRowBound hz hx hx' hs (hall r (mem_compl.mp hr))
  have h1 : ∑ r ∈ Pᶜ, W.A r r ≤ ∑ _r ∈ Pᶜ, W.s := sum_le_sum fun r hr => (hb r hr).1.le
  have h2 : ∑ r ∈ Pᶜ, (W.A^3) r r ≤ ∑ _r ∈ Pᶜ, R^3/8 := sum_le_sum fun r hr => (hb r hr).2
  rw [sum_const,hc,nsmul_eq_mul] at h1 h2
  norm_num at h1 h2
  have h3 := sum_add_sum_compl P fun r => W.A r r
  rw [W.tr] at h3
  simp only [P,sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi] at h3
  change W.s ≤ 6/100*R at hs
  have ht : 1-24/100*R ≤ W.A u u+W.A v v := by
    unfold P at h1
    linarith only [h1,h3,hi,hs]
  have hm : 5*R ≤ 4*(1-W.l z) := h.small
  have hu : R ≤ W.A u u := by linarith only [hm,h.diag v,ht,hR]
  have hv : R ≤ W.A v v := by linarith only [hm,h.diag u,ht,hR]
  refine ⟨hu,hv,?_⟩
  have hj : (W.A u u+W.A v v)^2 ≤ 2*(W.A^2).trace := by
    linarith only [W.triSquare u v i huv hui hvi,sq_nonneg (W.A u u-W.A v v),sq_nonneg (W.A i i),
      mul_nonneg (W.ha u v) (W.ha v u),mul_nonneg (W.ha v i) (W.ha i v),
      mul_nonneg (W.ha u i) (W.ha i u)]
  have h4 := W.deepSpectral hx (hz x) hx' (rfl : ∑ i ∈ (univ.erase z).erase x, W.l i = R)
    (add_le_add (h.diag u) (h.diag v) |>.trans (le_of_eq (two_mul _).symm)) hj (W.duoAt hz hx hx').2.2.1 hR ht
  have h5 := W.triCut Pᶜ
  rw [compl_compl] at h5
  have h6 := W.crossTrace huv hui hvi (by linarith only [hu,hR,hi,hs]) (by linarith only [hv,hR,hi,hs])
  dsimp only [P] at h5 h2
  linarith only [h2,h4,h5,h6]

lemma crossFourth {R : ℝ} (_hr : 0 ≤ R) {u v : Fin 6} (huv : u ≠ v)
    (hu : R ≤ W.A u u) (hv : R ≤ W.A v v) (i : Fin 6) :
    R * W.crossTri i u v ≤ (W.A^4) i i := by
  have step (a b : Fin 6) (ha : R ≤ W.A a a) :
      R*(W.A i a * W.A a b * W.A b i) ≤ W.A i a*(W.A^3) a i := by
    have h2 : W.A a b * W.A b i ≤ (W.A^2) a i := by
      rw [sq,Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A a r*W.A r i)
        (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ b)
    have h3 : W.A a a * (W.A^2) a i ≤ (W.A^3) a i := by
      rw [show 3=2+1 from rfl,pow_succ' W.A 2,Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A a r*(W.A^2) r i)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ a)
    have hh := (mul_le_mul ha h2 (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)).trans h3
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha i a)]
  rw [crossTri,mul_add,show 4=3+1 from rfl,pow_succ' W.A 3,Matrix.mul_apply]
  exact (add_le_add (step u v hu) (step v u hv)).trans (pair_lower
    (fun r => W.A i r*(W.A^3) r i) u v huv
    (fun _ _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)))

end NLA.Statements.MF15.Eight
