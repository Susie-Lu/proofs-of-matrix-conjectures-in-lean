import MF15Proof.ReturnOrder

/-! Exclude a recurring layer following rows with large diagonals. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma retireSlope8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    {r : Fin 6} (hd : 0.89*R ≤ W.A r r) :
    R^2/4*(W.A^3) r W.j ≤ W.s*W.col8 4 r := by
  have hr := h.pos
  have ht := W.hs
  let D := 0.89*R
  have hp : 0 < D := by unfold D; positivity
  have hb := single_le_sum (s:=univ) (f:=fun i => W.A r i*W.buffer8 R 2 i)
    (fun i _ => mul_nonneg (W.ha _ _) (W.bufferNN8 h (by decide) (h3 i))) (mem_univ r)
  rw [W.bufferNext8] at hb
  have hc : D*W.col8 3 r ≤ W.col8 4 r+R^2/(16*W.s)*(W.A^3) r W.j := by
    refine le_trans ?_ hb
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
      (by positivity : 0 ≤ R^2/(16*W.s)) (powers_nn W.ha 2 r W.j))) hp.le).trans
      (mul_le_mul_of_nonneg_right hd (W.bufferNN8 h (by decide) (h3 r)))
  have he : W.s*(R^2/(16*W.s)) = R^2/16 := by field_simp
  have hu : (D^2-R^2/16)*(W.A^3) r W.j ≤ (D+W.s)*W.col8 4 r := by
    have hx := mul_le_mul_of_nonneg_left hc ht.le
    rw [mul_add,← mul_assoc W.s (R^2/(16*W.s)),he] at hx
    have hg : D*(W.A^3) r W.j ≤ W.col8 4 r+W.s*W.col8 3 r :=
      (W.budgetDiag8 hd 3).trans_eq (W.budgetPair8 r 3).symm
    linarith only [hx,mul_le_mul_of_nonneg_left hg hp.le]
  have ha : (D+W.s)*(R^2/4) ≤ W.s*(D^2-R^2/16) := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  apply le_of_mul_le_mul_left _ (add_pos hp ht)
  linarith only [mul_le_mul_of_nonneg_right ha (powers_nn W.ha 3 r W.j),
    mul_le_mul_of_nonneg_left hu ht.le]

lemma retireFirst8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    {r : Fin 6} (hd : 0.89*R ≤ W.A r r) (hn : r ∈ W.N 1) :
    W.s*R^2/4*(-W.col8 1 r) ≤ W.col8 4 r := by
  have he : 0 ≤ W.col8 3 r := by
    by_contra! hx
    obtain ⟨q,hq,hh⟩ := h3 r (W.inN.mpr hx)
    exact (W.inN.mp hn).not_ge
      (no_third W.ha W.hd W.hl W.hs hx (W.inN.mp hh) hq.ne 1 (by decide) (by omega))
  apply le_of_mul_le_mul_left _ W.hs
  linarith only [W.retireSlope8 h hs h3 hd,
    mul_le_mul_of_nonneg_left (W.budgetPrior8 r 1) (sq_nonneg R),mul_nonneg (sq_nonneg R) he]

lemma retireZero8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    {r : Fin 6} (hd : 0.89*R ≤ W.A r r) (hn : r ∈ W.N 0) :
    0.208*W.s*R^3*(-W.col8 0 r) ≤ W.col8 4 r := by
  have hr := h.pos
  have ht := W.hs
  have hp : 0 < -W.col8 0 r := neg_pos.mpr (W.inN.mp hn)
  by_cases h2 : r ∈ W.N 2
  · have hb := W.budgetZero8 h hs hd (.inl ⟨h2,.inl h3⟩)
    linarith only [hb,mul_le_mul_of_nonneg_right hs (mul_pos (mul_pos ht (pow_pos hr 2)) hp).le]
  have he : 0 ≤ W.col8 2 r := le_of_not_gt fun hn => h2 (W.inN.mpr hn)
  apply le_of_mul_le_mul_left _ ht
  linarith only [W.retireSlope8 h hs h3 hd,
    mul_le_mul_of_nonneg_left (W.budgetPrior8 r 0) (pow_pos hr 3).le,
    mul_nonneg (pow_pos hr 3).le he,
    mul_le_mul_of_nonneg_left (W.budgetDiag8 hd 2) (sq_nonneg R),
    mul_pos (mul_pos (pow_pos ht 2) (pow_pos hr 3)) hp]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma retireLong8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {x : Fin 6} (h4 : x ∈ W.N 4) {q : ℕ} (hq : 6 ≤ q) (hq' : q ≤ 8) (hqn : x ∈ W.N q)
    {k : ℕ} (hk : k = 4 ∨ k = 5) :
    3*(W.A^k) x x < 2*((0.89*R)^(k-4)*(0.208*W.s*R^3)) := by
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos

  rcases hk with rfl|rfl
  · have h := (W.returnLoop8 hz hy hy' hR (by decide : 1 ≤ 1) h4 hq hq' hqn).2
      (by linarith only [hr,hs])
    rw [show 4-4=0 by decide,pow_zero]
    linarith only [h,mul_le_mul_of_nonneg_right hs (pow_pos hr 3).le,pow_pos hr 4]
  have h := W.budgetFive8 hz hy hy' hR (by decide : 1 ≤ 1) h4 hq hq' hqn
  rw [show 5-4=1 by decide,pow_one]
  linarith only [h,
    mul_le_mul_of_nonneg_right hs (pow_pos hr 4).le,pow_pos hr 5]

lemma retireShort8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {t r : Fin 6} (ht : W.N 4 = {t}) (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    (hd : 0.89*R ≤ W.A r r) (hn : r ∈ W.N 1) :
    budgetRate8 R W.s 3*(-W.col8 1 r) ≤ W.credit8 t (1+3-4) r := by
  have hr := h.pos
  have he := W.creditPad8 ht (by positivity : 0 ≤ 0.89*R) hd 0
  rw [pow_zero,one_mul] at he
  exact (W.retireFirst8 h hs h3 hd hn).trans he

lemma retireBridge8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t : Fin 6} (ht : W.N 4 = {t}) {L k q : ℕ} (ht' : t ∈ W.N (4+L))
    (hL : L=2 ∨ L=3) (hk : k=4 ∨ k=5) (hq : 1 ≤ q) (hq' : q ≤ 3) (hl : 4 ≤ q+L)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r)
    (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    (hh : ∀ r ∈ W.N q, r ∈ W.N (q+k) ∨ 0.89*R ≤ W.A r r) :
    False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  have ht4 : t ∈ W.N 4 := by simp [ht]
  have hsp := W.hs
  have he := W.retireLong8 hz hy hy' hR hs ht4 (by omega : 6 ≤ 4+L) (by omega) ht' hk
  have hb : 0 < budgetRate8 R W.s L := by unfold budgetRate8; split <;> positivity
  refine W.budgetCut8 ht ht' (by omega : q ≤ 4) hl (by omega : 4 ≤ k) (by positivity) hb he ?_ ?_ ?_
  · obtain ⟨h2,h3⟩ := W.mixLoop h (by decide : 1 ≤ 1) ht4 (by omega : 1+3 < 4+L) ht'
    rcases hL with rfl|rfl
    · norm_num [budgetRate8]; linarith only [h2]
    norm_num [budgetRate8]; linarith only [h3]
  · intro r hn
    have hd := h0 r hn
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (W.retireZero8 h hs h3 hd hn)
      (by positivity)).trans (W.creditPad8 ht (by positivity) hd _)
  intro r hn
  rcases hh r hn with e|hd
  · exact .inl e
  right
  by_cases hq1 : q = 1
  · subst q
    have hL3 : L=3 := by omega
    subst L
    exact W.retireShort8 h hs ht h3 hd hn
  exact W.budgetShortGain8 h hs ht hq hq' hL hl hn ⟨hd,fun e => (hq1 e).elim,fun _ => .inl h3⟩

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
lemma retireTwoCost8 {R s a b c d : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ R^2/12)
    (hb : b ≤ s*R^3/16) (hc : c ≤ s*R^3/16) (hd : d ≤ s*R^4/32) :
    3*(a*(b+c)+0.89*R*d) < 2*((0.89*R)^2*(0.208*s*R^3)) := by
  have ht : 0 < s := by linarith
  have h := (mul_le_mul_of_nonneg_left (add_le_add hb hc) ha).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))
  linarith only [h,mul_le_mul_of_nonneg_left hd hr.le,
    mul_pos ht (pow_pos hr 5)]

lemma retireThreeCost8 {R s a b c d e : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ s*(R^2/12))
    (hb : b ≤ R^4/16) (hc : c ≤ 0.132*R^4) (hd : d ≤ 0.132*R^4) (he : e ≤ s*R^4/12) :
    3*(a*(b+c+d)+(0.89*R)^2*e) < 2*((0.89*R)^3*(0.208*s*R^3)) := by
  have ht : 0 < s := by linarith
  have h := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb hc) hd) ha).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))
  linarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg R),
    mul_pos ht (pow_pos hr 6)]
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma retireSingle8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {t x : Fin 6} (ht : W.N 4 = {t}) (h3 : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    (hx : ∀ r ∈ W.N 1, r ≠ x → 0.89*R ≤ W.A r r)
    (i : Fin 6) :
    W.orderGap8 t 3 (budgetRate8 R W.s 3) (1+1) i ≤
      W.A i x*W.orderGap8 t 3 (budgetRate8 R W.s 3) 1 x := by
  let β := budgetRate8 R W.s 3
  have hr := h.pos
  have hsp := W.hs
  have hp : 0 < β := by unfold β budgetRate8; split <;> positivity
  have hn (r : Fin 6) (hrx : r ≠ x) : W.orderGap8 t 3 β 1 r ≤ 0 := by
    apply sub_nonpos.mpr
    by_cases hn : r ∈ W.N 1
    · exact W.retireShort8 h hs ht h3 (hx r hn hrx) hn
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (neg_nonpos.mpr
      (le_of_not_gt fun h => hn (W.inN.mpr h)))).trans (W.creditNN8 ht _ _)
  have H := sum_le_sum_of_subset_of_nonneg
    (f:=fun r => -(W.A i r*W.orderGap8 t 3 β 1 r)) (subset_univ {x})
    (fun r _ hr => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (W.ha _ _)
      (hn r (fun e => hr (mem_singleton.mpr e)))))
  rw [sum_singleton,sum_neg_distrib,W.orderStep8 (by decide : 4 ≤ 1+3),neg_le_neg_iff] at H
  exact H

set_option maxHeartbeats 1000000 in
lemma retireTwo8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t c b : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {c}) (h6 : W.N 6 = {t}) (h8 : b ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ 0.208*W.s*R^3*(-W.col8 0 r) ≤ W.col8 4 r ∧
      r ≠ t ∧ r ≠ c)
    (h2 : W.orderLayer8 (W.l z) (0.89*R) 2 b) (h3 : W.orderLayer8 (W.l z) (0.89*R) 3 c) :
    False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  have hsp := W.hs
  have ht : t ∈ W.N 4 := by simp [h4]
  have ht' : t ∈ W.N 6 := by simp [h6]
  have hc : c ∈ W.N 5 := by simp [h5]
  have hi : 0 < -W.col8 4 t := neg_pos.mpr (W.inN.mp ht)
  have hg := mul_nonneg (W.ha t c) (W.ha c b)
  have hd : 0 < 0.89*R := by positivity
  have hn := W.orderNeed8 h h4 (Or.inl rfl) ht' (m:=2) (x:=b) hg (by
    rw [mul_assoc]
    exact (W.orderSingle8 h hs h4 (by decide) (by decide) (Or.inl rfl) (by decide) h3 t).trans
      (mul_le_mul_of_nonneg_left (W.orderSingle8 h hs h4 (by decide) (by decide)
        (Or.inl rfl) (by decide) h2 c) (W.ha t c)))
  have hp := W.orderPayTwo8 hd (by positivity : 0 < 0.208*W.s*R^3) h4 h5 h6 h8 h0
  have hm : (W.A^2) t t ≤ R^2/12 := by
    apply le_of_mul_le_mul_left _ hsp
    linarith only [W.backwardCost8 h (le_refl 4) (by decide : 4 < 6) ht ht',
      mul_nonneg hr.le (powers_nn W.ha 2 t t)]
  have h4t := W.dipLongLoops8 hz hy hy' hR (by decide : 1 ≤ 1) ht ht' (Or.inl rfl)
  have h5t := W.dipLongLoops8 hz hy hy' hR (by decide : 1 ≤ 1) ht ht' (Or.inr rfl)
  norm_num at h4t h5t
  exact orderClose8 hi hg (by positivity : 0 < (0.89*R)^2*(0.208*W.s*R^3)) hn hp
    (W.orderRotateTwo8 t c b hd)
    (retireTwoCost8 hr hs (powers_nn W.ha _ _ _) hm (by linarith only [h4t])
      (W.orderEarly8 hz hy hy' hR h3.1 hc) (by linarith only [h5t]))

set_option maxHeartbeats 1000000 in
lemma retireThree8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t c b a : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {b}) (h6 : W.N 6 = {c})
    (h7 : W.N 7 = {t}) (h8 : a ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ 0.208*W.s*R^3*(-W.col8 0 r) ≤ W.col8 4 r ∧
      r ≠ t ∧ r ≠ b ∧ r ≠ c)
    (h1 : ∀ r ∈ W.N 1, r ≠ a → 0.89*R ≤ W.A r r)
    (hrec : ∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q)
    (h2 : W.orderLayer8 (W.l z) (0.89*R) 2 b) (h3 : W.orderLayer8 (W.l z) (0.89*R) 3 c) :
    False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  have hsp := W.hs
  have ht : t ∈ W.N 4 := by simp [h4]
  have ht' : t ∈ W.N 7 := by simp [h7]
  have hc : c ∈ W.N 6 := by simp [h6]
  have hb : b ∈ W.N 5 := by simp [h5]
  have hi : 0 < -W.col8 4 t := neg_pos.mpr (W.inN.mp ht)
  have hg := mul_nonneg (mul_nonneg (W.ha t c) (W.ha c b)) (W.ha b a)
  have hd : 0 < 0.89*R := by positivity
  have hn := W.orderNeed8 h h4 (Or.inr rfl) ht' (m:=1) (x:=a) hg (by
    rw [mul_assoc,mul_assoc]
    refine (W.orderSingle8 h hs h4 (by decide) (by decide) (Or.inr rfl) (by decide) h3 t).trans
      (mul_le_mul_of_nonneg_left ?_ (W.ha t c))
    exact (W.orderSingle8 h hs h4 (by decide) (by decide) (Or.inr rfl) (by decide) h2 c).trans
      (mul_le_mul_of_nonneg_left (W.retireSingle8 h hs h4 hrec h1 b) (W.ha c b)))
  have hp := W.orderPayThree8 hd (by positivity : 0 < 0.208*W.s*R^3) h4 h5 h6 h7 h8 h0
  have hm := (W.mixLoop h (by decide : 1 ≤ 1) ht (by decide : 1+3 < 7) ht').2
  have h4t := (W.returnLoop8 hz hy hy' hR (by decide : 1 ≤ 1) ht
    (by decide : 1+5 ≤ 7) (by decide) ht').2 (by linarith only [hs,hr])
  exact orderClose8 hi hg (by positivity : 0 < (0.89*R)^3*(0.208*W.s*R^3)) hn hp
    (W.orderRotateThree8 t c b a _)
    (retireThreeCost8 hr hs (powers_nn W.ha _ _ _) hm h4t
      (W.orderFour8 hz hy hy' hR hs (by decide : 2 ≤ 2) h2.1 hb)
      (W.orderFour8 hz hy hy' hR hs (by decide : 2 ≤ 3) h3.1 hc)
      (W.orderFive8 hz hy hy' hR ht ht'))
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma retireDistinct8 {m n p q : ℕ} {x y : Fin 6}
    (hm : m ≤ 4) (hn : n ≤ 4) (hp : 5 ≤ p) (he : m ≠ n)
    (hx : x ∈ W.N m) (hy : y ∈ W.N n) (hx' : W.N p = {x}) (hy' : W.N q = {y}) :
    p ≠ q := by
  rintro rfl
  have hxy : x=y := singleton_inj.mp (hx'.symm.trans hy')
  subst y
  exact (W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hy)
    (W.inN.mp (show x ∈ W.N p by simp [hx'])) (by omega) m he.symm (by omega))

set_option maxHeartbeats 1800000 in
lemma retireClose8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {a b c t : Fin 6}
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r)
    (ha : a ∈ W.N 1) (h1 : ∀ r ∈ W.N 1, r ≠ a → 0.89*R ≤ W.A r r)
    (hb : b ∈ W.N 2) (h2 : ∀ r ∈ W.N 2, r ≠ b → 0.89*R ≤ W.A r r)
    (h3 : W.N 3 = {c}) (h4 : W.N 4 = {t})
    (hl : ∀ x ∈ ({a,b,c,t} : Finset (Fin 6)), ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ W.N k = {x}) :
    False := by
  obtain ⟨A,hA1,hA2,hA⟩ := hl a (by simp)
  obtain ⟨B,hB1,hB2,hB⟩ := hl b (by simp)
  obtain ⟨C,hC1,hC2,hC⟩ := hl c (by simp)
  obtain ⟨T,hT1,hT2,hT⟩ := hl t (by simp)
  have hc : c ∈ W.N 3 := by simp [h3]
  have ht : t ∈ W.N 4 := by simp [h4]
  have hab := W.retireDistinct8 (by decide) (by decide) hA1 (by decide) ha hb hA hB
  have hac := W.retireDistinct8 (by decide) (by decide) hA1 (by decide) ha hc hA hC
  have hat := W.retireDistinct8 (by decide) (by decide) hA1 (by decide) ha ht hA hT
  have hbc := W.retireDistinct8 (by decide) (by decide) hB1 (by decide) hb hc hB hC
  have hbt := W.retireDistinct8 (by decide) (by decide) hB1 (by decide) hb ht hB hT
  have hct := W.retireDistinct8 (by decide) (by decide) hC1 (by decide) hc ht hC hT
  have hT5 : T ≠ 5 := by rintro rfl; exact W.near ht (by simp [hT])
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  have hsp := W.hs
  have hrec (i : Fin 6) (hi : i ∈ W.N 3) : ∃ q, 3 < q ∧ i ∈ W.N q :=
    ⟨C,by omega,by rwa [hC,← h3]⟩
  have hT8 : T ≠ 8 := by
    rintro rfl
    have hm := W.retireLong8 hz hy hy' hR hs ht (by decide : 6 ≤ 8) le_rfl
      (by simp [hT]) (Or.inl rfl)
    norm_num at hm
    apply W.returnCut8 (Nat.zero_le 4) le_rfl (by decide : 4 ≤ 0+4) h4
      (by positivity : 0 < 0.208*W.s*R^3) (by linarith only [hm,powers_nn W.ha 4 t t])
      (fun r hn => W.retireZero8 h hs hrec (h0 r hn) hn)
    exact (by rw [h4,show 4+4=8 by decide,hT])
  have aux {q k : ℕ} {x : Fin 6} (hq : 1 ≤ q) (hu : q ≤ 3) (hv : 8 ≤ q+T)
      (he : ∀ r ∈ W.N q, r ≠ x → 0.89*R ≤ W.A r r) (hk : W.N k = {x}) :
      k ≠ q+4 ∧ k ≠ q+5 := by
    have hn (m : ℕ) (hm : m=4 ∨ m=5) (ee : k=q+m) : False := by
      apply W.retireBridge8 hz hy hy' hR hs h4 (L:=T-4)
        (by rw [Nat.add_sub_of_le (by omega : 4 ≤ T),hT]; simp)
        (by omega) hm hq hu (by omega) h0 hrec
      intro r hr
      by_cases e : r=x
      · exact .inl (by rw [← ee,hk,e]; simp)
      exact .inr (he r hr e)
    exact ⟨hn 4 (.inl rfl),hn 5 (.inr rfl)⟩
  have hc' (r : Fin 6) (hn : r ∈ W.N 3) (he : r ≠ c) : 0.89*R ≤ W.A r r :=
    (he (mem_singleton.mp (h3 ▸ hn))).elim
  have hb' := aux (by decide) (by decide) (by omega) h2 hB
  have hc'' := aux (by decide) (by decide) (by omega) hc' hC
  have lay2 : W.orderLayer8 (W.l z) (0.89*R) 2 b :=
    ⟨hb, fun r hn he => ⟨h2 r hn he,by simp,fun _ => .inl hrec⟩⟩
  have lay3 : W.orderLayer8 (W.l z) (0.89*R) 3 c :=
    ⟨hc, fun r hn he => (he (mem_singleton.mp (h3 ▸ hn))).elim⟩
  have outside (x : Fin 6) (m k : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4) (hk : 5 ≤ k)
      (hx : x ∈ W.N m) (hy : W.N k = {x}) : x ∉ W.N 0 :=
    fun hn => (W.inN.mp hn).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hx)
      (W.inN.mp (show x ∈ W.N k by simp [hy])) (by omega) 0 (by omega) (by omega))
  have xt := outside t 4 T (by decide) le_rfl hT1 ht hT
  have xc := outside c 3 C (by decide) (by decide) hC1 hc hC
  have xb := outside b 2 B (by decide) (by decide) hB1 hb hB
  rcases (show T=6 ∨ T=7 by omega) with rfl|rfl
  · have ec : C=5 := by omega
    have eb : B=8 := by omega
    subst C; subst B
    exact W.retireTwo8 hz hy hy' hR hs h4 hC hT (by simp [hB] : b ∈ W.N 8)
      (fun r hn => ⟨h0 r hn,W.retireZero8 h hs hrec (h0 r hn) hn,
        fun e => xt (e ▸ hn),fun e => xc (e ▸ hn)⟩) lay2 lay3
  have ha' := aux (by decide) (by decide) (by omega) h1 hA
  have ea : A=8 := by omega
  have eb : B=5 := by omega
  have ec : C=6 := by omega
  subst A; subst B; subst C
  exact W.retireThree8 hz hy hy' hR hs h4 hB hC hT (by simp [hA] : a ∈ W.N 8)
    (fun r hn => ⟨h0 r hn,W.retireZero8 h hs hrec (h0 r hn) hn,
      fun e => xt (e ▸ hn),fun e => xb (e ▸ hn),fun e => xc (e ▸ hn)⟩) h1 hrec lay2 lay3
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1200000 in
lemma immediateMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.89*R ≤ D) (hc : 1.25*R-1.5*W.s ≤ D)
    (hD : ∀ r ∈ W.N 2, D ≤ W.A r r)
    (hret : ∀ r ∈ W.N 3, ∃ q, 3 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hd : 0 < D := by linarith only [hb,h.pos]
  have hs := W.hs
  let p : ℕ := 3
  have hp : 3 ≤ p := by unfold p; omega
  have hp8 : p ≤ 8 := by decide
  let g := fun x => -W.col8 p x / (W.A^(p-2)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN
  obtain ⟨q,hq,hq8,hqi⟩ := hret i hi
  have hn1 : q ≠ p+1 := by rintro rfl; exact W.near hi hqi
  let L := q-p
  have hL : 2 ≤ L := by unfold L; omega
  have hL5 : L ≤ 5 := by unfold L; omega
  let bnd := W.s*D^(L-1)
  let M := g i
  let Y := fun x => (W.A^(p-2)) x W.j
  have hY (x : Fin 6) (hx : x ∈ W.N p) : 0 < Y x := by
    obtain ⟨q,hq,hm,hx'⟩ := hret x hx
    exact (W.weightedEarly hp hq hx hx' h).1
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi)
  have eqi : W.col8 p i = - M * Y i := by
    dsimp [M,g,Y]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 p x + M*Y x := by
    by_cases hx : x ∈ W.N p
    · have hh := (div_le_iff₀ (hY x hx)).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _

  have he := W.returnOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
  have hbnd : 0 ≤ bnd := mul_nonneg hs.le (pow_pos hd _).le
  have lower (u : Fin 6) (_ : u ∈ univ) :
      bnd*(-(W.A i u*W.col8 2 u)) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    by_cases hu : u ∈ W.N 2
    · have hpos : 0 < -W.col8 2 u := neg_pos.mpr (W.inN.mp hu)
      have hu2 := W.growEdge (i:=i) hd.le (hD u hu) (L-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hu2
      have hn : W.s*(-W.col8 2 u) ≤ W.col8 p u+M*Y u :=
        (W.budgetAfter8 u 2).trans (le_add_of_nonneg_right
          (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
      have hr := mul_le_mul hu2 hn (mul_pos hs hpos).le (powers_nn W.ha _ _ _)
      unfold bnd
      linarith only [hr]
    have hnn : 0 ≤ W.col8 2 u := le_of_not_gt fun ht => hu (W.inN.mpr ht)
    exact (mul_nonpos_of_nonneg_of_nonpos hbnd (neg_nonpos.mpr
      (mul_nonneg (W.ha _ _) hnn))).trans (mul_nonneg (powers_nn W.ha _ _ _) (hnon u))
  have hh := sum_le_sum lower
  have hmix := W.mixSum 2 1 i
  rw [pow_one] at hmix
  rw [← mul_sum,sum_neg_distrib,hmix] at hh
  change bnd*(-W.col8 p i) ≤ _ at hh
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hh
  have hsum : ∑ r, (W.A^L) i r*Y r = (W.A^(q-2)) i W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show L+(p-2)=q-2 by unfold L; omega]
  rw [W.mixSum,show p+L=q by unfold L; omega,hsum] at hh
  have hneg : W.col8 q i < 0 := W.inN.mp hqi
  have hm : M*(W.A^(q-2)) i W.j ≤ bnd*(-W.col8 p i) := by
    rw [eqi]
    exact (mul_le_mul_of_nonneg_left he hMpos.le).trans_eq (by unfold bnd L Y; ring)
  linarith only [hm,hh,hneg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

def Corrected (C : ℝ) (n : ℕ) : Prop :=
  ∀ i, 0 ≤ W.s*lev W.S W.l W.s (n+2) i W.j + C*(W.A^n) i W.j

lemma correctedStep {C : ℝ} {m : ℕ} (h : W.Corrected C m) (i : Fin 6) :
    W.A i i*(W.s*lev W.S W.l W.s (m+2) i W.j+C*(W.A^m) i W.j) ≤
    W.s*lev W.S W.l W.s (m+3) i W.j+C*(W.A^(m+1)) i W.j := by
  have hsum := single_le_sum (s:=univ) (f:=fun r =>
    W.A i r*(W.s*lev W.S W.l W.s (m+2) r W.j+C*(W.A^m) r W.j))
    (fun r _ => mul_nonneg (W.ha _ _) (h r)) (mem_univ i)
  simp_rw [mul_add,mul_left_comm (W.A i _) W.s,mul_left_comm (W.A i _) C,
    sum_add_distrib,← mul_sum,← Matrix.mul_apply,← lev_next W.hd,← pow_succ'] at hsum
  linarith only [hsum]

lemma correctedLater {C : ℝ} {m n : ℕ} (h : W.Corrected C m) (hm : m ≤ n) :
    W.Corrected C n := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    exact fun i => (mul_nonneg (W.ha i i) (ih i)).trans (W.correctedStep ih i)

lemma correctedLight {C : ℝ} {m n : ℕ} (h : W.Corrected C m) (hc : 0 ≤ C) (hm : m ≤ n)
    {i : Fin 6} (hi : i ∈ W.N (n+2)) : W.A i i ^ 2 < C := by
  have hh := W.correctedStep (W.correctedLater h hm) i
  have hn := W.inN.mp hi
  have he := lev_pair W.hd W.hs (n+2) i W.j
  have hv : W.A i i*(W.A^(n+1)) i W.j < W.s*lev W.S W.l W.s (n+2) i W.j := by
    have hw := single_le_sum (s:=univ) (f:=fun r => W.A i r*(W.A^(n+1)) r W.j)
      (fun r _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
    rw [← Matrix.mul_apply,← pow_succ'] at hw
    linarith only [hw,hn,he]
  by_contra! hb
  linarith only [hh,mul_neg_of_pos_of_neg W.hs hn,mul_le_mul_of_nonneg_left hv.le (W.ha i i),
    mul_le_mul_of_nonneg_right hb (powers_nn W.ha (n+1) i W.j),
    mul_nonneg (W.ha i i) (mul_nonneg hc (powers_nn W.ha n i W.j))]

lemma afterAll {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hr : ∀ x ∈ W.N p, ∃ k, p < k ∧ x ∈ W.N k)
    (hq : p < q) {i : Fin 6} (hi : i ∈ W.N q) : 4*W.A i i < R := by
  have hC : W.Corrected (R^2/16) (p-1) := by
    intro x
    rw [show p-1+2=p+1 by omega]
    by_cases hx : x ∈ W.N p
    · obtain ⟨k,hk,hx'⟩ := hr x hx
      obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
      rw [hR]
      linarith only [small_loss W.ha W.hd W.hl W.hs x W.j hp hk (W.inN.mp hx) (W.inN.mp hx')
        a b c d hab hac had hbc hbd hcd]
    exact add_nonneg (mul_nonneg W.hs.le (le_of_not_gt fun hn => hx (W.inN.mpr hn)))
      (mul_nonneg (by positivity) (powers_nn W.ha _ _ _))
  have he := W.correctedLight hC (by positivity) (show p-1 ≤ q-2 by omega)
    (i:=i) (by rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]; exact hi)
  by_contra! hn
  linarith only [he,pow_le_pow_left₀ h.pos.le hn 2]

end NLA.Statements.MF15.Eight
