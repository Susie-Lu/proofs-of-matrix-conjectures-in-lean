import MF15Proof.SpareDiagonal

/-! Lower the shift threshold for the complementary-pair estimates. -/

namespace NLA.Statements.MF15
open Finset Matrix
theorem lowerLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    65/100 * R ≤ s →
    6*f p ≤ R*(110/100*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(110/100*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(110/100*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(110/100*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (110/100)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 1300000 in
theorem lowerUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hshift : 65/100 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^2) i i ≤ 11/100 ∧ (A^3) i i ≤ 24/100 ∧ (A^4) i i ≤ 28/100 ∧
    (A^(q-p)) i i ≤ 28/100 := by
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
  obtain ⟨h1,h2,h3,hj0⟩ := lowerLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(110/100*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(110/100*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(110/100*f (p-1)) at h3
  have hb0 : 0 < 110/100*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(110/100*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 10*f (p+3) ≤ 110/100*f (p-1) ∧ 10*f (p+4) ≤ 110/100*f (p-1) ∧ 10*f (q-1) ≤ 110/100*f (p-1) ∧ 10*f q ≤ 110/100*f (p-1) := by
    exact recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  have he₄ := pair (q-1)
  rw [show p-1+1=p by omega] at he₂
  rw [show q-1+1=q by omega] at he₄
  have push : (A^(q-p)) i i * (A^(p-1)) i j ≤ (A^(q-1)) i j := by
    rw [show q-1=(q-p)+(p-1) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^(q-p)) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  have step (n : ℕ) : (A^n) i i * (s*f (p-1)) ≤ (A^(n+(p-1))) i j := by
    refine le_trans (mul_le_mul_of_nonneg_left hy' (powers_nn ha _ _ _)) ?_
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^n) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  obtain ⟨hA,hB,hC,hD⟩ := hw
  have hys : 16*f (p+2) ≤ 110/100*f (p-1) := by linarith only [hj0,hx]
  have sh := mul_le_mul_of_nonneg_right hshift h0.le
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  · have hh := step 2
    rw [show 2+(p-1)=p+1 by omega] at hh
    linarith only [hh,pair (p+1),hys,mul_neg_of_pos_of_neg hs (show f (p+1)<0 from hnp),sh,h0]
  · have hh := step 3
    rw [show 3+(p-1)=p+2 by omega] at hh
    linarith only [hh,pair (p+2),hA,mul_le_mul_of_nonneg_left hys hs.le,sh,h0]
  · have hh := step 4
    rw [show 4+(p-1)=p+3 by omega] at hh
    linarith only [hh,pair (p+3),hB,mul_le_mul_of_nonneg_left hA hs.le,sh,h0]
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push,
    he₄,hD,mul_le_mul_of_nonneg_left hC hs.le,sh,h0]

theorem lowerCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    65/100*(l a+l b+l c+l d) ≤ s →
    let R := l a+l b+l c+l d
    (A^2) i i ≤ 11/100*R^2 ∧ (A^3) i i ≤ 24/100*R^3 ∧ (A^4) i i ≤ 28/100*R^4 ∧
    (A^(q-p)) i i ≤ 28/100*R^(q-p) := by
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
  have hsh : 65/100 ≤ r*s := by
    change 65/100*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := lowerUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^2) i i ≤ 11/100 ∧ ((r • A)^3) i i ≤ 24/100 ∧ ((r • A)^4) i i ≤ 28/100 ∧
    ((r • A)^(q-p)) i i ≤ 28/100 at hw
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,r,inv_pow,← div_eq_inv_mul] at hw
  exact ⟨(div_le_iff₀ (pow_pos hr _)).mp hw.1,(div_le_iff₀ (pow_pos hr _)).mp hw.2.1,
    (div_le_iff₀ (pow_pos hr _)).mp hw.2.2.1,(div_le_iff₀ (pow_pos hr _)).mp hw.2.2.2⟩
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma lowerShare (hr : 0 < R) (hs : 65/100*R ≤ W.s) (u : Fin 6)
    (ha : 89/100*R ≤ W.A u u) (hx : 0 ≤ W.col8 2 u) :
    57/100*R^2*(-W.col8 1 u) ≤ W.A u u*W.col8 2 u := by
  have hh : -W.s*W.col8 1 u ≤ W.col8 2 u := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 2 u W.j,powers_nn W.ha 2 u W.j]
  rcases le_total (-W.col8 1 u) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans (mul_nonneg (W.ha _ _) hx)
  have hmin : 57/100*R^2 ≤ W.A u u*W.s := by
    linarith only [mul_le_mul ha hs (by positivity) (W.ha u u), sq_nonneg R]
  linarith only [mul_le_mul_of_nonneg_right hmin e,mul_le_mul_of_nonneg_left hh (W.ha u u)]

lemma lowerPay (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3) (hd : W.InnerBound R ρ)
    (hs : 65/100*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hsmall : W.s < 4/5*R) (hu2 : 0 ≤ W.col8 2 u) (hv2 : 0 ≤ W.col8 2 v) (k : ℕ) :
    (89/100*R)^k*(57/100*R^2)*W.X 2 ≤
      (W.A^(2+k)) (W.v 2) u * W.col8 2 u + (W.A^(2+k)) (W.v 2) v * W.col8 2 v := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  let i := W.v 2
  have hh := (W.innerStep hb ht hn i).2
  rw [he',sum_insert (show u ∉ ({v,t} : Finset _) by simp [huv,hut]),sum_pair hvt] at hh
  have ha := W.highOutside h le_rfl hq hm he hb hu
  have hb' := W.highOutside h le_rfl hq hm he hb hv
  have hr := h.pos
  have D : W.Spare R ρ q t u v :=
    ⟨h,hj,hd,⟨h,hq,hm,he,hsmall⟩,hx,hq,hm,he,ht,hn,huv,hu,hv⟩
  have hg : 57/100*R^2*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ D.vp.le) D.gain
    linarith only [mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]
  have hu' := W.lowerShare hr hs u ha hu2
  have hv' := W.lowerShare hr hs v hb' hv2
  let d := 89/100*R
  have hp : 0 ≤ d := by unfold d; positivity
  have hpay : 57/100*R^2*(-W.col8 2 i) ≤
      (W.A i t*W.A t u+W.A i u*W.A u u)*W.col8 2 u+
      (W.A i t*W.A t v+W.A i v*W.A v v)*W.col8 2 v := by
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 57/100*R^2),
      mul_le_mul_of_nonneg_left hg (W.ha i t),mul_le_mul_of_nonneg_left hu' (W.ha i u),
      mul_le_mul_of_nonneg_left hv' (W.ha i v)]
  change d^k*_* (-W.col8 2 i) ≤ (W.A^(2+k)) i u * _ + (W.A^(2+k)) i v * _
  linarith only [mul_le_mul_of_nonneg_left hpay (pow_nonneg hp k),
    mul_le_mul_of_nonneg_right (W.outerPush u t i hut d hp ha k) hu2,
    mul_le_mul_of_nonneg_right (W.outerPush v t i hvt d hp hb' k) hv2]

lemma lowerEnd (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3) (hd : W.InnerBound R ρ)
    (hs : 65/100*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    (hsmall : W.s < 4/5*R) (hw : (W.A^(q-2)) (W.v 2) (W.v 2) ≤ 28/100*R^(q-2))
    (h2 : (W.N 2).card ≤ 1) : False := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,hb]; decide
  obtain ⟨u,v,huv,hout⟩ := card_eq_two.mp hcard
  have hu : u ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  have hv : v ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hiu : i ≠ u := fun e => hu (e ▸ hi)
  have hiv : i ≠ v := fun e => hv (e ▸ hi)
  have hi2 : i ∈ W.N 2 := W.v_in 2 (by decide)
  have hiq : i ∈ W.N q := by unfold i; rw [← he]; exact W.v_in q hm
  have hq' : q ≠ 3 := by rintro rfl; exact W.near hi2 hiq
  let k := q-4
  have hk : k ≤ 4 := by unfold k; omega
  have hL : q-2 = 2+k := by unfold k; omega
  have hy (j) (hj : j ≠ i) : 0 ≤ W.col8 2 j :=
    le_of_not_gt fun hh => hj (card_le_one.mp h2 j (W.inN.mpr hh) _ hi2)
  have hbad : (W.A^(2+k)) i i * (-W.X 2) +
      ((W.A^(2+k)) i u * W.col8 2 u + (W.A^(2+k)) i v * W.col8 2 v) < 0 := by
    have hneg : (∑ j, (W.A^(2+k)) i j * W.col8 2 j) < 0 := by
      unfold col8
      rw [← Matrix.mul_apply,← W.lev_long,show 2+1+(2+k)=q+1 by omega]
      exact W.inN.mp hiq
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (W.A^(2+k)) i j * W.col8 2 j)
      (subset_univ ({i,u,v} : Finset _)) (fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (hy j (fun e => hj (mem_insert.mpr (Or.inl e)))))
    rw [sum_insert (by simp [hiu,hiv] : i ∉ ({u,v} : Finset _)),sum_pair huv] at hh
    rw [show -W.X 2 = W.col8 2 i from neg_neg _]
    exact hh.trans_lt hneg
  have hr := h.pos
  have pay := W.lowerPay h hj hx hd hs hq hm he ht hn huv hu hv hsmall (hy u hiu.symm) (hy v hiv.symm) k
  let d := 89/100*R
  have hcost := hw
  rw [hL] at hcost
  have hcoeff : 28/100*R^(2+k) ≤ d^k*(57/100*R^2) := by
    have hh : (28/100:ℝ) ≤ (89/100:ℝ)^k*(57/100) := by
      interval_cases k <;> norm_num
    unfold d
    rw [mul_pow,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg R) (pow_nonneg hr.le k))]
  have hh := mul_le_mul_of_nonneg_right (hcost.trans hcoeff) (W.xp 2 (by decide)).le
  change (W.A^(2+k)) (W.v 2) (W.v 2) * (-W.X 2) +
      ((W.A^(2+k)) (W.v 2) u * W.col8 2 u + (W.A^(2+k)) (W.v 2) v * W.col8 2 v) < 0 at hbad
  unfold d at hh
  linarith only [hh,pay,hbad]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

noncomputable def debitOne (W : Eight) (u : Fin 6) := max 0 (-W.col8 1 u)

structure Lower (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop extends Spare W R ρ q t u v where
  hs : 65/100*R ≤ W.s
  hv2 : v ∈ W.N 2
  sq : (W.A^2) (W.v 2) (W.v 2) ≤ 11/100*R^2
  four : (W.A^4) (W.v 2) (W.v 2) ≤ 28/100*R^4
  sq3 : ∀ i r, 3 < r → r ≤ 8 → i ∈ W.N 3 → i ∈ W.N r →
    9*(W.A^2) i i ≤ R^2
  long : ∀ i r, 5 ≤ r → r ≤ 8 → i ∈ W.N 3 → i ∈ W.N r →
    5*(W.A^(r-3)) i i ≤ R^(r-3)

namespace Lower
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Lower R ρ q t u v)
include D

lemma up : 0 ≤ W.debitOne u := le_max_left _ _
lemma debt : -W.col8 1 u ≤ W.debitOne u := le_max_right _ _
lemma zp : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp D.hv2)

lemma gp : 0 < W.A t u := by
  have hr := D.spec.pos
  have hs := W.hs
  have hv := D.vp
  have hp : 0 < W.A t u*W.col8 2 u := by
    linarith only [D.gain,mul_nonneg (W.ha t v) D.zp.le,
      show 0 < W.s*(89/100*R)*(-W.col8 1 t) by positivity]
  exact lt_of_le_of_ne (W.ha _ _) (fun e => by rw [← e,zero_mul] at hp; exact lt_irrefl _ hp)

lemma pay :
    let d := W.A u u+W.A v v-ρ
    W.s*d^2*(-W.col8 1 t)+W.s*d*(W.A t u*W.debitOne u) ≤
    W.A t u*(W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  intro d
  by_cases hu1 : u ∈ W.N 1
  · have hp : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu1)
    rw [debitOne,max_eq_right hp.le]
    exact D.toSpare.pay hu1 D.hv2
  have hu : 0 ≤ W.col8 1 u := le_of_not_gt fun hn => hu1 (W.inN.mpr hn)
  rw [debitOne,max_eq_left (neg_nonpos.mpr hu)]
  have hg := D.spare
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  have hD : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
    have hr := D.spec.pos
    have hρ : 0 < ρ := by linarith only [D.spec.rho]
    linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag hρ.le,mul_pos hρ hr,
      mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
  refine spareFee (w:=0) (W.ha u u) le_rfl (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs D.vp D.zp (D.small.under.trans D.diag) (by linarith only [D.spec.diag v])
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

end Lower
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Lower
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Lower R ρ q t u v)
include D

lemma walk4 (j k l : Fin 6) :
    let i := W.v 2
    W.A i j*W.A j k*W.A k l*W.A l i ≤ (W.A^4) i i := by
  intro i
  have hh := single_le_sum (f:=fun r => (W.A^2) i r*(W.A^2) r i)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ k)
  rw [← Matrix.mul_apply,← pow_add] at hh
  linarith only [hh,mul_le_mul (square_edge W.ha i j k) (square_edge W.ha k l i)
    (mul_nonneg (W.ha _ _) (W.ha _ _)) (powers_nn W.ha _ _ _)]

lemma lossI :
    let i := W.v 2
    W.X 2 ≤ W.A i u*W.debitOne u+W.A i t*(-W.col8 1 t) := by
  intro i
  linarith only [D.loss D.hv2,mul_le_mul_of_nonneg_left D.debt (W.ha i u)]

lemma surplus :
    27/100*R^3*(-W.col8 1 t) ≤ W.A t u*(W.col8 3 u-45/100*R^2*W.debitOne u) := by
  let i := W.v 2
  have hr := D.spec.pos
  have hg := D.gp
  have hc := (D.cycle t u).trans D.cube
  have hf := (square_edge W.ha (W.v 2) u (W.v 2)).trans D.sq
  have hd : 51/100*R^3 ≤ W.s*(W.A u u+W.A v v-ρ)^2 := by
    linarith only [mul_le_mul D.hs (pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) D.diag 2)
      (sq_nonneg _) W.hs.le,pow_pos hr 3]
  have he : 56/100*R^2 ≤ W.s*(W.A u u+W.A v v-ρ) := by
    linarith only [mul_le_mul D.hs D.diag (by positivity) W.hs.le,sq_nonneg R]
  linarith only [D.pay,mul_le_mul_of_nonneg_left D.keepU hg.le,
    mul_le_mul_of_nonneg_left D.lossI (mul_nonneg hg.le (W.ha u (W.v 2))),
    mul_le_mul_of_nonneg_right hc D.vp.le,mul_le_mul_of_nonneg_right hd D.vp.le,
    mul_le_mul_of_nonneg_right hf (mul_nonneg hg.le D.up),
    mul_le_mul_of_nonneg_right he (mul_nonneg hg.le D.up)]

lemma thirdU : 45/100*R^2*W.debitOne u ≤ W.col8 3 u := by
  have hr := D.spec.pos
  have hv := D.vp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 27/100*R^3*(-W.col8 1 t)).trans D.surplus) D.gp)

lemma ratio :
    (137/100*R^2)*W.debitOne u ≤ W.A u v*W.A v t*(-W.col8 1 t) := by
  by_cases hu : u ∈ W.N 1
  · have hp : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu)
    rw [debitOne,max_eq_right hp.le]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) (D.eff hu D.hv2).2.2.2.2.2.2
    have hr := D.spec.pos
    have hc : 89/100*R ≤ W.A v v := by linarith only [D.diag,D.spec.diag u]
    have hp := hc.trans (D.spec.diag v)
    linarith only [D.pair,mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t),
      mul_le_mul hp D.diag (by positivity) ((by positivity : 0 ≤ 89/100*R).trans hp),
      mul_le_mul D.hs hc (by positivity) W.hs.le, sq_nonneg R]
  have hn : 0 ≤ W.col8 1 u := le_of_not_gt fun e => hu (W.inN.mpr e)
  rw [debitOne,max_eq_left (neg_nonpos.mpr hn),mul_zero]
  exact mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) D.vp.le

lemma thirdT : 24/100*R^2*(-W.col8 1 t) ≤ W.col8 3 t := by
  let i := W.v 2
  have hr := D.spec.pos
  have hh : W.A i u*W.A t i*W.debitOne u ≤ 21/100*R^2*(-W.col8 1 t) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 137/100*R^2)
    have hl : W.A i u*W.A u v*W.A v t*W.A t i ≤ 28/100*R^4 :=
      (D.walk4 u v t).trans D.four
    linarith only [mul_le_mul_of_nonneg_left D.ratio (mul_nonneg (W.ha i u) (W.ha t i)),
      mul_le_mul_of_nonneg_right hl D.vp.le,mul_nonneg (pow_nonneg hr.le 4) D.vp.le]
  have hc : W.A i t*W.A t i ≤ 11/100*R^2 := (square_edge W.ha i t i).trans D.sq
  have hT : W.s*(89/100*R)*(-W.col8 1 t) - W.A t i*W.X 2 ≤ W.col8 3 t := D.keepT
  have hx : W.X 2 ≤ W.A i u*W.debitOne u+W.A i t*(-W.col8 1 t) := D.lossI
  linarith only [hh,hT,mul_le_mul_of_nonneg_right D.hs (mul_nonneg hr.le D.vp.le),mul_nonneg (sq_nonneg R) D.vp.le,mul_le_mul_of_nonneg_left hx (W.ha t i),mul_le_mul_of_nonneg_right hc D.vp.le]

lemma repeated {j : Fin 6} (hj : j ∈ W.suffix 2) (hne : j ≠ t) (hn : j ∈ W.N 3) :
    ∃ r, 3 < r ∧ r ≤ 8 ∧ j ∈ W.N r := by
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨hne,hj⟩)
  have ha' : a ≠ 2 := by
    rintro rfl
    exact W.near (show j ∈ W.N 2 from ea ▸ W.v_in 2 (by decide)) hn
  exact ⟨b,by omega,hb,eb ▸ W.v_in b hb⟩

lemma et : W.v 3 ≠ t := by
  intro e
  have hn : W.col8 3 t < 0 := W.inN.mp (e ▸ W.v_in 3 (by decide))
  have hv := D.vp
  exact hn.not_ge ((by positivity : 0 ≤ 24/100*R^2*(-W.col8 1 t)).trans D.thirdT)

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
    exact hneg.not_ge ((by positivity : 0 ≤ 45/100*R^2*W.debitOne j).trans D.thirdU)
  exact W.near D.hv2 hn

end Lower
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Lower
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Lower R ρ q t u v)
include D

lemma h1 : W.N 1 ⊆ {u,t} := by
  intro r hr
  by_cases hh : r = t
  · simp [hh]
  have hout : r ∉ W.suffix 2 := by
    intro hrs
    rcases (W.innerFill D.card D.ht D.hn r hrs).1 1 hr with ⟨e,_⟩|⟨_,e⟩
    · omega
    contradiction
  have he := mem_compl.mpr hout
  rw [D.outside,mem_insert,mem_singleton] at he
  exact mem_insert.mpr (.inl (he.resolve_right fun e => W.near hr (e.symm ▸ D.hv2)))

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

lemma cap :
    let e := W.v 3
    W.X 3 ≤ (W.A^2) e u*W.debitOne u+(W.A^2) e t*(-W.col8 1 t) := by
  intro e
  have hl := D.low e 2
  change _ ≤ W.col8 3 e at hl
  change -W.col8 3 e ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left D.debt (powers_nn W.ha 2 e u)]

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
  have hc : 9*(W.A^2) e e ≤ R^2 :=
    D.sq3 e 5 (by decide) (by decide) (W.v_in 3 (by decide)) hn
  have ht : 1/9*R^2*(-W.col8 1 t) ≤ W.col8 3 t := by
    linarith only [D.thirdT,mul_nonneg (sq_nonneg R) D.vp.le]
  have hu : 1/9*R^2*W.debitOne u ≤ W.col8 3 u := by
    linarith only [D.thirdU,mul_nonneg (sq_nonneg R) D.up]
  linarith only [D.bad (L:=2) D.hut D.et hn,mul_le_mul_of_nonneg_right hc (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left D.cap (sq_nonneg R),
    mul_le_mul_of_nonneg_left ht (powers_nn W.ha 2 (W.v 3) t),
    mul_le_mul_of_nonneg_left hu (powers_nn W.ha 2 (W.v 3) u)]

end Lower
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Lower
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Lower R ρ q t u v)
include D

lemma noLong {r : ℕ} (hr : 6 ≤ r) (hm : r ≤ 8) (hn : W.v 3 ∈ W.N r) : False := by
  let e := W.v 3
  let k := r-6
  let d := 89/100*R
  have hR := D.spec.pos
  have hd : 0 < d := by unfold d; positivity
  have hk : k ≤ 2 := by unfold k; omega
  have hr' : 3+(3+k)=r := by unfold k; omega
  have hbad := D.bad (L:=3+k) D.huv D.ev (hr'.symm ▸ hn)
  have hdu : d ≤ W.A u u := D.small.high D.hu
  let P := (W.A^(3+k)) e u
  have hP : 0 ≤ P := powers_nn W.ha _ _ _
  have hpu : d^k*((W.A^2) e t*W.A t u) ≤ P := W.laterPath t e u d hd.le hdu k
  have hpp : d^k*((W.A^2) e u*d) ≤ P :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (powers_nn W.ha 2 e u))
      (pow_nonneg hd.le k)).trans (W.laterPath u e u d hd.le hdu k)

  have hl : P*W.col8 3 u < (W.A^(3+k)) e e*W.X 3 :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (powers_nn W.ha (3+k) e v) (D.nn v D.ev.symm))) hbad
  have hscale : R^(3+k) ≤ 5*d^k*(27/100*R^3) := by
    have hh : (1:ℝ) ≤ 5*(89/100:ℝ)^k*(27/100) := by
      interval_cases k <;> norm_num
    unfold d
    rw [mul_pow,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hR.le 3) (pow_nonneg hR.le k))]
  have hcost : 5*(W.A^(3+k)) e e ≤ 5*d^k*(27/100*R^3) := by
    have hh := D.long e r (by omega) hm (W.v_in 3 (by decide)) hn
    rw [show r-3=3+k by omega] at hh
    exact hh.trans hscale
  have hlow : d^k*(27/100*R^3)*W.X 3 ≤ P*W.col8 3 u := by
    have hg := D.gp
    have hx : 27/100*R^3 ≤ d*(45/100*R^2) := by
      unfold d
      linarith only [pow_pos hR 3]
    have hu : d^k*(27/100*R^3)*((W.A^2) e u*W.debitOne u) ≤
        P*(45/100*R^2*W.debitOne u) := by
      have hp := powers_nn W.ha 2 e u
      have hU := D.up
      linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ d^k*((W.A^2) e u*W.debitOne u)),
        mul_le_mul_of_nonneg_right hpp (by positivity : 0 ≤ 45/100*R^2*W.debitOne u)]
    have ht := mul_le_mul_of_nonneg_right hpu (mul_nonneg
      (by positivity : 0 ≤ 27/100*R^3) D.vp.le)
    have hh : W.X 3 ≤ (W.A^2) e u*W.debitOne u+(W.A^2) e t*(-W.col8 1 t) := D.cap
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ d^k*(27/100*R^3))) ?_
    apply le_of_mul_le_mul_left _ hg
    linarith only [ht,mul_le_mul_of_nonneg_left hu hg.le,mul_le_mul_of_nonneg_left D.surplus hP]
  linarith only [hl,hlow,
    mul_le_mul_of_nonneg_right hcost (W.xp 3 (by decide)).le]

lemma impossible : False := by
  obtain ⟨r,hr,hm,hn⟩ := D.again
  have h4 : r ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hn
  have h5 : r ≠ 5 := by rintro rfl; exact D.noFive hn
  exact D.noLong (by omega) hm hn

end Lower
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma lowerRepeat (h : W.Spectral R ρ) (hj : W.SquareBound R ρ) (hd : W.InnerBound R ρ)
    (hs : 65/100*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hsmall : W.s < 4/5*R)
    (hsq : (W.A^2) (W.v 2) (W.v 2) ≤ 11/100*R^2)
    (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3)
    (hf : (W.A^4) (W.v 2) (W.v 2) ≤ 28/100*R^4)
    (hw : (W.A^(q-2)) (W.v 2) (W.v 2) ≤ 28/100*R^(q-2))
    (hsq3 : ∀ i r, 3 < r → r ≤ 8 → i ∈ W.N 3 → i ∈ W.N r →
      9*(W.A^2) i i ≤ R^2)
    (hlong : ∀ i r, 5 ≤ r → r ≤ 8 → i ∈ W.N 3 → i ∈ W.N r →
      5*(W.A^(r-3)) i i ≤ R^(r-3)) : False := by
  have D : W.Small R ρ q := ⟨h,hq,hm,he,hsmall⟩
  obtain ⟨t,hn,ht⟩ := W.mustMeet hq hm he
  have h2 : 1 < (W.N 2).card := lt_of_not_ge (W.lowerEnd h hj hx hd hs hq hm he ht hn hsmall hw)
  obtain ⟨v,hv,hvi⟩ := exists_mem_ne h2 (W.v 2)
  have hv' : v ∉ W.suffix 2 := fun hh => hvi (D.inside (by decide) hh hv)
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨u,hu,huv⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have F : W.Spare R ρ q t u v := ⟨h,hj,hd,D,hx,hq,hm,he,ht,hn,huv,mem_compl.mp hu,hv'⟩
  exact Lower.impossible (show W.Lower R ρ q t u v from ⟨F,hs,hv,hsq,hf,hsq3,hlong⟩)

lemma below {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    W.s < 65/100 * ∑ i ∈ (univ.erase z).erase u, W.l i := by
  by_contra! hs
  obtain ⟨h,-,hj,hsq,-,-,-,-,hdet⟩ := W.duoAt hz hu hu'
  have hsmall := W.repeatSmall hz hu hu' hq hm he
  have h3 : q ≠ 3 := by
    rintro rfl
    exact W.near (W.v_in 2 (by decide)) (show W.v 2 ∈ W.N 3 from he ▸ W.v_in 3 (by decide))
  have h4 : q ≠ 4 := by
    rintro rfl
    linarith only [W.fourSmall hz hu hu' he,hs,h.pos]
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
  obtain ⟨h2,hcub,hfour,hw⟩ := lowerCost W.ha W.hd W.hl W.hs _ _ le_rfl hq (by omega) (W.neg 2 (by decide))
    hneg a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz hs
  refine W.lowerRepeat h hj hdet hs hq hm he hsmall h2 hcub hfour hw ?_ ?_
  · intro i r hr _ hi hr'
    exact hsq i 3 r le_rfl hr hi hr'
  intro i r hr hm' hi hr'
  have hr3 : 3 < r := by omega
  rcases (show r-3=2 ∨ r-3=3 ∨ r-3=4 ∨ r=3+5 by omega) with e|e|e|e
  · rw [e]
    linarith only [hsq i 3 r le_rfl hr3 hi hr',powers_nn W.ha 2 i i]
  · rw [e]
    have hh := cube_cost W.ha W.hd W.hl W.hs _ _ le_rfl hr3 (W.inN.mp hi) (W.inN.mp hr')
      a b c d hab hac had hbc hbd hcd
    unfold R
    linarith only [hh,powers_nn W.ha 3 i i]
  · rw [e]
    have hh := (even_cost W.ha W.hd W.hl W.hs _ _ le_rfl hr3 (W.inN.mp hi) (W.inN.mp hr')
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz).2 (by omega)
    unfold R
    linarith only [hh,powers_nn W.ha 4 i i]
  exact lowerFar W.ha W.hd W.hl W.hs _ _ le_rfl hr3 (Or.inl e) (W.inN.mp hi) (W.inN.mp hr')
    a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz

end NLA.Statements.MF15.Eight
