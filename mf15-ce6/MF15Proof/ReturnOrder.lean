import MF15Proof.ReturnBudget

/-! Control the two possible orders of short returns. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
noncomputable def orderGap8 (t : Fin 6) (L : ℕ) (β : ℝ) (m : ℕ) (r : Fin 6) :=
  β*(-W.col8 m r)-W.credit8 t (m+L-4) r

lemma orderStep8 {t : Fin 6} {m L : ℕ} (hl : 4 ≤ m+L) (β : ℝ) (i : Fin 6) :
    ∑ r, W.A i r * W.orderGap8 t L β m r = W.orderGap8 t L β (m+1) i := by
  have he := W.mixSum m 1 i
  have hf := W.creditSum8 t i (m+L-4) 1
  rw [pow_one] at he hf
  unfold orderGap8
  simp only [mul_sub,mul_left_comm (W.A i _) β,mul_neg,sum_sub_distrib,sum_neg_distrib,
    ← mul_sum,he,hf,show 1+(m+L-4)=m+1+L-4 by omega]

def orderLayer8 (ρ D : ℝ) (m : ℕ) (x : Fin 6) : Prop :=
  x ∈ W.N m ∧ ∀ r ∈ W.N m, r ≠ x → W.budgetShort8 ρ D m r

lemma orderSingle8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {t x : Fin 6} (ht : W.N 4 = {t}) {m L : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3)
    (hL : L=2 ∨ L=3) (hl : 4 ≤ m+L) (hx : W.orderLayer8 ρ (0.89*R) m x)
    (i : Fin 6) :
    W.orderGap8 t L (budgetRate8 R W.s L) (m+1) i ≤
      W.A i x*W.orderGap8 t L (budgetRate8 R W.s L) m x := by
  let β := budgetRate8 R W.s L
  have hr := h.pos
  have hsp := W.hs
  have hp : 0 < β := by unfold β budgetRate8; split <;> positivity
  have hn (r : Fin 6) (hrx : r ≠ x) : W.orderGap8 t L β m r ≤ 0 := by
    apply sub_nonpos.mpr
    by_cases hn : r ∈ W.N m
    · exact W.budgetShortGain8 h hs ht hm hm' hL hl hn (hx.2 r hn hrx)
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (neg_nonpos.mpr
      (le_of_not_gt fun h => hn (W.inN.mpr h)))).trans (W.creditNN8 ht _ _)
  have H := sum_le_sum_of_subset_of_nonneg
    (f:=fun r => -(W.A i r*W.orderGap8 t L β m r)) (subset_univ {x})
    (fun r _ hr => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (W.ha _ _)
      (hn r (fun e => hr (mem_singleton.mpr e)))))
  rw [sum_singleton,sum_neg_distrib,W.orderStep8 hl,neg_le_neg_iff] at H
  exact H

lemma orderEnd8 {R ρ : ℝ} (h : W.Spectral R ρ) {t : Fin 6} (ht : W.N 4 = {t})
    {L : ℕ} (hL : L=2 ∨ L=3) (ht' : t ∈ W.N (4+L)) :
    2*budgetRate8 R W.s L*(-W.col8 4 t) ≤ 3*W.orderGap8 t L (budgetRate8 R W.s L) 4 t := by
  have hn : t ∈ W.N 4 := by simp [ht]
  have h1 : W.col8 4 t < 0 := W.inN.mp hn
  have h2 : W.col8 (4+L) t < 0 := W.inN.mp ht'
  obtain ⟨ha,hb⟩ := W.mixLoop h (by decide : 1 ≤ 1) hn (by omega : 1+3 < 4+L) ht'
  have hm : 3*(W.A^L) t t ≤ budgetRate8 R W.s L := by
    rcases hL with rfl|rfl
    · norm_num [budgetRate8]; linarith only [ha]
    norm_num [budgetRate8]; linarith only [hb]
  unfold orderGap8 credit8
  rw [show 4+L-4=L by omega]
  linarith only [h2,mul_le_mul_of_nonpos_right hm h1.le]

lemma orderStart8 {t : Fin 6} (ht : W.N 4 = {t}) {L m : ℕ} (β : ℝ) (r : Fin 6) :
    W.orderGap8 t L β m r ≤ β*(-W.col8 m r) :=
  sub_le_self _ (W.creditNN8 ht _ _)

lemma orderNeed8 {R ρ : ℝ} (h : W.Spectral R ρ) {t : Fin 6} (ht : W.N 4 = {t})
    {L : ℕ} (hL : L=2 ∨ L=3) (ht' : t ∈ W.N (4+L)) {m : ℕ} {x : Fin 6} {G : ℝ} (hg : 0 ≤ G)
    (he : W.orderGap8 t L (budgetRate8 R W.s L) 4 t ≤ G*W.orderGap8 t L (budgetRate8 R W.s L) m x) :
    2*(-W.col8 4 t) ≤ 3*G*(-W.col8 m x) := by
  have hr := h.pos
  have hs := W.hs
  have hb : 0 < budgetRate8 R W.s L := by unfold budgetRate8; split <;> positivity
  apply le_of_mul_le_mul_left _ hb
  linarith only [W.orderEnd8 h ht hL ht',he,
    mul_le_mul_of_nonneg_left (W.orderStart8 (L:=L) (m:=m) ht (budgetRate8 R W.s L) x) hg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma orderKeep8 {r x : Fin 6} {m : ℕ} {D : ℝ} (hd : D ≤ W.A r r)
    (hx : W.N m = {x}) (hr : r ≠ x) :
    D*W.col8 m r ≤ W.col8 (m+1) r+W.A r x*(-W.col8 m x) := by
  have hn (u : Fin 6) (hu : u ≠ x) : 0 ≤ W.col8 m u :=
    le_of_not_gt fun h => hu (mem_singleton.mp (hx ▸ (W.inN.mpr h : u ∈ W.N m)))
  have he := pair_lower (fun i => W.A r i*W.col8 m i) r x hr
    (fun i _ hi => mul_nonneg (W.ha _ _) (hn i hi))
  have hs := W.mixSum m 1 r
  rw [pow_one] at hs
  linarith only [he,hs,mul_le_mul_of_nonneg_right hd (hn r hr)]

lemma orderEdge8 {m : ℕ} {x : Fin 6} (hx : W.N m = {x}) (r : Fin 6) :
    -W.col8 (m+1) r ≤ W.A r x*(-W.col8 m x) := by
  simpa using W.freshOne (k:=1) hx r

lemma orderProd8 (m n : ℕ) (x y z : Fin 6) :
    (W.A^m) x y * (W.A^n) y z ≤ (W.A^(m+n)) x z := by
  rw [pow_add,Matrix.mul_apply]
  exact single_le_sum (f:=fun i => (W.A^m) x i*(W.A^n) i z)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ y)

lemma orderLeft8 (m : ℕ) (x y z : Fin 6) :
    W.A x y * (W.A^m) y z ≤ (W.A^(m+1)) x z := by
  simpa only [pow_one,add_comm 1 m] using W.orderProd8 1 m x y z

lemma orderPayTwo8 {D α : ℝ} (hd : 0 < D) (ha : 0 < α)
    {t c b : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {c}) (h6 : W.N 6 = {t}) (h8 : b ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, D ≤ W.A r r ∧ α*(-W.col8 0 r) ≤ W.col8 4 r ∧ r ≠ t ∧ r ≠ c) :
    D^2*α*(-W.col8 2 b) ≤
      ((W.A^2) b t*(W.A t c*W.A c t)+D*(W.A^3) b t+(W.A^3) b c*W.A c t)*(-W.col8 4 t) := by
  let I := -W.col8 4 t
  have hi : 0 < I := neg_pos.mpr (W.inN.mp (by simp [h4]))
  have pt (r : Fin 6) : D^2*α*(-W.col8 0 r) ≤ W.col8 6 r +
      ((W.A^0) r t*(W.A t c*W.A c t)+D*W.A r t+W.A r c*W.A c t)*I := by
    have ht := W.ha t c
    have hc := W.ha c t
    have hr := W.ha r t
    have hu := W.ha r c
    have hw : 0 ≤ (W.A^0) r t := powers_nn W.ha _ _ _
    by_cases hn : r ∈ W.N 0
    · obtain ⟨hd',hg,ht',hc'⟩ := h0 r hn
      unfold I at *
      linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg D),
        mul_le_mul_of_nonneg_left (W.orderKeep8 hd' h4 ht') hd.le,W.orderKeep8 hd' h5 hc',
        mul_le_mul_of_nonneg_left (W.orderEdge8 h4 c) hu,
        mul_nonneg (mul_nonneg hw (mul_nonneg ht hc)) hi.le]
    have hneg : W.col8 6 r + (W.A^0) r t*(W.A t c*W.A c t)*I ≥ 0 := by
      have hn' := W.orderEdge8 h5 t
      have hn'' := W.freshOne (k:=0) h6 r
      unfold I
      linarith only [hn'',mul_le_mul_of_nonneg_left hn' hw,
        mul_le_mul_of_nonneg_left (W.orderEdge8 h4 c) (mul_nonneg hw ht)]
    have he : 0 ≤ W.col8 0 r := le_of_not_gt fun h => hn (W.inN.mpr h)
    linarith only [hneg,mul_nonneg (mul_nonneg (sq_nonneg D) ha.le) he,
      mul_nonneg (mul_nonneg hd.le hr) hi.le,mul_nonneg (mul_nonneg hu hc) hi.le]
  have H := sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (pt r) (powers_nn W.ha 2 b r)
  simp only [mul_add,mul_left_comm ((W.A^2) b _) (D^2*α),mul_neg,← mul_assoc] at H
  have hsum (j : Fin 6) : ∑ r, (W.A^2) b r*W.A r j = (W.A^3) b j := by
    rw [← Matrix.mul_apply,pow_succ W.A 2]
  simp only [sum_add_distrib,← sum_mul,sum_neg_distrib,hsum,← Matrix.mul_apply,← pow_add] at H
  have h8' : W.col8 8 b < 0 := W.inN.mp h8
  have hL : ∑ x, D^2*α*(W.A^2) b x*W.col8 0 x = D^2*α*W.col8 2 b := by
    rw [← W.mixSum 0 2 b,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hR : ∑ x, (W.A^2) b x*D*W.A x t = D*(W.A^3) b t := by
    rw [← hsum,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hL,hR,W.mixSum] at H
  unfold I at H
  linarith only [H,h8']

set_option maxHeartbeats 800000 in
lemma orderPayThree8 {D α : ℝ} (hd : 0 < D) (ha : 0 < α)
    {t c b a : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {b}) (h6 : W.N 6 = {c})
    (h7 : W.N 7 = {t}) (h8 : a ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, D ≤ W.A r r ∧ α*(-W.col8 0 r) ≤ W.col8 4 r ∧ r ≠ t ∧ r ≠ b ∧ r ≠ c) :
    D^3*α*(-W.col8 1 a) ≤
      (W.A a t*(W.A t c*W.A c b*W.A b t)+D^2*(W.A^2) a t+(W.A^3) a b*W.A b t+
        (W.A^2) a c*W.A c b*W.A b t)*(-W.col8 4 t) := by
  let I := -W.col8 4 t
  have hi : 0 < I := neg_pos.mpr (W.inN.mp (by simp [h4]))
  have pt (r : Fin 6) : D^3*α*(-W.col8 0 r) ≤ W.col8 7 r +
      ((W.A^0) r t*(W.A t c*W.A c b*W.A b t)+D^2*W.A r t+
        (W.A^2) r b*W.A b t+W.A r c*W.A c b*W.A b t)*I := by
    have ht := W.ha t c
    have hc := W.ha c b
    have hb := W.ha b t
    have hr := W.ha r t
    have hu := W.ha r c
    have hw : 0 ≤ (W.A^0) r t := powers_nn W.ha _ _ _
    have hv := W.ha r b
    by_cases hn : r ∈ W.N 0
    · obtain ⟨hd',hg,ht',hb',hc'⟩ := h0 r hn
      have hp : D*W.A r b ≤ (W.A^2) r b :=
        (mul_le_mul_of_nonneg_right hd' hv).trans (square_edge W.ha r r b)
      unfold I at *
      linarith only [mul_le_mul_of_nonneg_left hg (pow_pos hd 3).le,
        mul_le_mul_of_nonneg_left (W.orderKeep8 hd' h4 ht') (sq_nonneg D),
        mul_le_mul_of_nonneg_left (W.orderKeep8 hd' h5 hb') hd.le,W.orderKeep8 hd' h6 hc',
        mul_le_mul_of_nonneg_left (W.orderEdge8 h4 b) (mul_nonneg hd.le hv),
        mul_le_mul_of_nonneg_right hp (mul_nonneg hb hi.le),
        mul_le_mul_of_nonneg_left (W.orderEdge8 h5 c) hu,
        mul_le_mul_of_nonneg_left (W.orderEdge8 h4 b) (mul_nonneg hu hc),
        mul_nonneg (mul_nonneg hw (mul_nonneg (mul_nonneg ht hc) hb)) hi.le]
    have hneg : W.col8 7 r + (W.A^0) r t*(W.A t c*W.A c b*W.A b t)*I ≥ 0 := by
      unfold I
      linarith only [W.freshOne (k:=0) h7 r,mul_le_mul_of_nonneg_left (W.orderEdge8 h6 t) hw,
        mul_le_mul_of_nonneg_left (W.orderEdge8 h5 c) (mul_nonneg hw ht),
        mul_le_mul_of_nonneg_left (W.orderEdge8 h4 b) (mul_nonneg (mul_nonneg hw ht) hc)]
    have he : 0 ≤ W.col8 0 r := le_of_not_gt fun h => hn (W.inN.mpr h)
    linarith only [hneg,mul_nonneg (mul_nonneg (pow_pos hd 3).le ha.le) he,
      mul_nonneg (mul_nonneg (sq_nonneg D) hr) hi.le,
      mul_nonneg (mul_nonneg (powers_nn W.ha 2 r b) hb) hi.le,
      mul_nonneg (mul_nonneg (mul_nonneg hu hc) hb) hi.le]
  have H := sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (pt r) (powers_nn W.ha 1 a r)
  simp only [mul_add,mul_left_comm ((W.A^1) a _) (D^3*α),mul_neg,← mul_assoc] at H
  have hsum (j : Fin 6) : ∑ r, (W.A^1) a r*W.A r j = (W.A^2) a j := by
    rw [← Matrix.mul_apply,pow_succ W.A 1]
  simp only [sum_add_distrib,← sum_mul,sum_neg_distrib,hsum,← Matrix.mul_apply,← pow_add] at H
  have h8' : W.col8 8 a < 0 := W.inN.mp h8
  have hL : ∑ x, D^3*α*(W.A^1) a x*W.col8 0 x = D^3*α*W.col8 1 a := by
    rw [← W.mixSum 0 1 a,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hR : ∑ x, (W.A^1) a x*D^2*W.A x t = D^2*(W.A^2) a t := by
    rw [← hsum,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hL,hR,W.mixSum,show 1+0=1 by decide,pow_one] at H
  unfold I at H
  linarith only [H,h8']
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma orderTwoLeft8 (m : ℕ) (x y z i : Fin 6) :
    W.A x y * W.A y z * (W.A^m) z i ≤ (W.A^(m+2)) x i := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (W.orderLeft8 m y z i) (W.ha x y)).trans
    (W.orderLeft8 _ x y i)

lemma orderThreeLeft8 (m : ℕ) (x y z u i : Fin 6) :
    W.A x y * W.A y z * W.A z u * (W.A^m) u i ≤ (W.A^(m+3)) x i := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (W.orderLeft8 m z u i)
    (mul_nonneg (W.ha x y) (W.ha y z))).trans (W.orderTwoLeft8 _ x y z i)

lemma orderRotateTwo8 (t c b : Fin 6) {D : ℝ} (hd : 0 < D) :
    W.A t c*W.A c b*((W.A^2) b t*(W.A t c*W.A c t)+D*(W.A^3) b t+(W.A^3) b c*W.A c t) ≤
    (W.A^2) t t*((W.A^4) t t+(W.A^4) c c)+D*(W.A^5) t t := by
  have hF : W.A t c*W.A c t ≤ (W.A^2) t t := square_edge W.ha _ _ _
  have h1 := mul_le_mul (W.orderTwoLeft8 2 t c b t) hF (mul_nonneg (W.ha t c) (W.ha c t))
    (powers_nn W.ha _ _ _)
  have h2 := mul_le_mul (W.orderLeft8 3 c b c) hF (mul_nonneg (W.ha t c) (W.ha c t))
    (powers_nn W.ha _ _ _)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (W.orderTwoLeft8 3 t c b t) hd.le]

lemma orderRotateThree8 (t c b a : Fin 6) (D : ℝ) :
    W.A t c*W.A c b*W.A b a*(W.A a t*(W.A t c*W.A c b*W.A b t)+D^2*(W.A^2) a t+
      (W.A^3) a b*W.A b t+(W.A^2) a c*W.A c b*W.A b t) ≤
    (W.A^3) t t*((W.A^4) t t+(W.A^4) b b+(W.A^4) c c)+D^2*(W.A^5) t t := by
  have hF : W.A t c*W.A c b*W.A b t ≤ (W.A^3) t t := by
    simpa only [pow_one] using W.orderTwoLeft8 1 t c b t
  have hG : W.A t c*W.A c b*W.A b a*W.A a t ≤ (W.A^4) t t := by
    simpa only [pow_one] using W.orderThreeLeft8 1 t c b a t
  have hf := mul_nonneg (mul_nonneg (W.ha t c) (W.ha c b)) (W.ha b t)
  have h1 := mul_le_mul hG hF hf (powers_nn W.ha _ _ _)
  have h2 := mul_le_mul (W.orderLeft8 3 b a b) hF hf (powers_nn W.ha _ _ _)
  have h3 := mul_le_mul (W.orderTwoLeft8 2 c b a c) hF hf (powers_nn W.ha _ _ _)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left (W.orderThreeLeft8 2 t c b a t) (sq_nonneg D)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
lemma orderClose8 {I G M X P B : ℝ} (hi : 0 < I) (hg : 0 ≤ G) (hm : 0 < M)
    (hn : 2*I ≤ 3*G*X) (hp : M*X ≤ P*I) (hb : G*P ≤ B) (hc : 3*B < 2*M) :
    False := by
  linarith only [mul_le_mul_of_nonneg_left hn hm.le,mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_right hb hi.le,mul_lt_mul_of_pos_right hc hi]

lemma orderTwoCost8 {R s a b c d : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ s*(R/6))
    (hb : b ≤ s*R^3/16) (hc : c ≤ s*R^3/16) (hd : d ≤ s*R^4/32) :
    3*(a*(b+c)+0.89*R*d) < 2*((0.89*R)^2*(0.4*s^2*R^2)) := by
  have ht : 0 < s := by linarith
  have h := (mul_le_mul_of_nonneg_left (add_le_add hb hc) ha).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))
  linarith only [h,mul_le_mul_of_nonneg_left hd hr.le,
    mul_le_mul_of_nonneg_right hs (mul_pos ht (pow_pos hr 4)).le,mul_pos ht (pow_pos hr 5)]

lemma orderThreeCost8 {R s a b c d e : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ s*(R^2/12))
    (hb : b ≤ R^4/16) (hc : c ≤ 0.132*R^4) (hd : d ≤ 0.132*R^4) (he : e ≤ s*R^4/12) :
    3*(a*(b+c+d)+(0.89*R)^2*e) < 2*((0.89*R)^3*(0.4*s^2*R^2)) := by
  have ht : 0 < s := by linarith
  have h := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb hc) hd) ha).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))
  linarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg R),
    mul_le_mul_of_nonneg_right hs (mul_pos ht (pow_pos hr 5)).le,mul_pos ht (pow_pos hr 6)]
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma dipLoopEntry8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (_hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) (h5n : x ∈ W.N (n+5)) :
    W.col8 (n+4) x ≤ R^3/16 * W.col8 (n+1) x := by
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have ha : a ∈ T := by rw [ht]; simp
  have hb : b ∈ T := by rw [ht]; simp
  have hc' : c ∈ T := by rw [ht]; simp
  have hd : d ∈ T := by rw [ht]; simp
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    rw [hR,show (univ.erase z).erase y=T from rfl,ht]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  have hsigma : R/4 ≤ W.l y := by
    linarith only [heq,hy' a (mem_erase.mp ha).2,hy' b (mem_erase.mp hb).2,
      hy' c (mem_erase.mp hc').2,hy' d (mem_erase.mp hd).2]
  have he : ((((univ.erase a).erase b).erase c).erase d).erase z = {y} := by
    ext r
    have h := show (r ≠ y ∧ r ≠ z) ↔ r = a ∨ r = b ∨ r = c ∨ r = d by
      simpa [T] using (show r ∈ T ↔ r ∈ ({a,b,c,d} : Finset (Fin 6)) by rw [ht])
    have hyz := (mem_erase.mp hy).1
    simp only [mem_erase,mem_univ,mem_singleton]
    grind
  have h5 := dipLoopDiff8 W.ha W.hd W.hl W.hs x W.j a b c d z hab hac had hbc hbd hcd
    (hn _ ha) (hn _ hb) (hn _ hc') (hn _ hd) hz y he n
  have hf (k : ℕ) (hk : k < n+3) : 0 ≤ W.col8 k x :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp h5n) (by omega) k (by omega) (by omega)
  exact dipLoopRec8 (f:=fun k => W.col8 k x)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hsigma n h5
    (hf n (by omega)) (hf (n+1) (by omega)) (hf (n+2) (by omega)) (W.inN.mp h3) (W.inN.mp h5n)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma dipLongLoops8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) (h5n : x ∈ W.N (n+5))
    {k : ℕ} (hk : k=4 ∨ k=5) : 2*(W.A^k) x x ≤ W.s*(R/2)^(k-1) := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have he := W.dipLoopEntry8 hz hy hy' hR hn h3 h5n
  have hf (j : ℕ) (hj : j < n+3) : 0 ≤ W.col8 j x :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp h5n) (by omega) j (by omega) (by omega)
  have ht : (W.A^(n+5)) x W.j < W.s*W.col8 (n+4) x := by
    have hpair : W.col8 (n+5) x + W.s*W.col8 (n+4) x = (W.A^(n+5)) x W.j :=
      lev_pair W.hd W.hs (n+5) x W.j
    have hneg : W.col8 (n+5) x < 0 := W.inN.mp h5n
    linarith only [hneg,hpair]
  have h0 : 0 < W.col8 (n+4) x :=
    pos_of_mul_pos_right ((powers_nn W.ha _ _ _).trans_lt ht) W.hs.le
  have hr := h.pos
  have hsp := W.hs
  have h1 : 0 < W.col8 (n+1) x :=
    pos_of_mul_pos_right (h0.trans_le he) (by positivity)
  have he1 : W.col8 (n+1) x ≤ (W.A^(n+1)) x W.j := by
    have hv : W.col8 (n+1) x + W.s*W.col8 n x = (W.A^(n+1)) x W.j :=
      lev_pair W.hd W.hs (n+1) x W.j
    linarith only [hv,mul_nonneg hsp.le (hf n (by omega))]
  have hb (j L : ℕ) (hj : L+j=n+5) :
      (W.A^L) x x * (W.A^j) x W.j < W.s*(R^3/16*W.col8 (n+1) x) := by
    have hw := single_le_sum (s:=univ) (f:=fun i => (W.A^L) x i*(W.A^j) i W.j)
      (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ x)
    rw [← Matrix.mul_apply,← pow_add,hj] at hw
    exact (hw.trans_lt ht).trans_le (mul_le_mul_of_nonneg_left he hsp.le)
  rcases hk with rfl|rfl
  · apply le_of_mul_le_mul_right _ h1
    norm_num
    linarith only [hb (n+1) 4 (by omega),mul_le_mul_of_nonneg_left he1 (powers_nn W.ha 4 x x)]
  obtain ⟨u,v,hne,hu⟩ := h.duo
  have hratio : W.col8 (n+1) x ≤ (W.l u+W.l v)*W.col8 n x :=
    pre_ratio W.ha W.hd W.hl W.hs (by omega : 3 ≤ n+3) (by omega : n+3 < n+5)
      (W.inN.mp h3) (W.inN.mp h5n) u v hne (by omega : 2 ≤ n+1) (by omega)
  have h2 : W.col8 (n+1) x ≤ R/2 * (W.A^n) x W.j := by
    have hv : W.col8 n x+W.s*W.col8 (n-1) x = (W.A^n) x W.j := by
      have hh := lev_pair W.hd W.hs n x W.j
      unfold col8
      rw [Nat.sub_add_cancel hn]
      exact hh
    linarith only [hratio,mul_le_mul_of_nonneg_right hu (hf n (by omega)),
      congrArg (fun t => R*t) hv,mul_nonneg hr.le (mul_nonneg hsp.le (hf (n-1) (by omega)))]
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right (h1.trans_le h2) (by positivity))
  norm_num
  linarith only [hb n 5 (by omega),mul_le_mul_of_nonneg_left h2 (mul_nonneg hsp.le
    (show 0 ≤ R^3/16 by positivity))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma orderEarlyEntry8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ}
    (h3 : x ∈ W.N (n+3)) (h5n : x ∈ W.N (n+5)) :
    W.col8 (n+4) x ≤ R^3/16 * W.col8 (n+1) x := by
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have ha : a ∈ T := by rw [ht]; simp
  have hb : b ∈ T := by rw [ht]; simp
  have hc' : c ∈ T := by rw [ht]; simp
  have hd : d ∈ T := by rw [ht]; simp
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    rw [hR,show (univ.erase z).erase y=T from rfl,ht]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  have hsigma : R/4 ≤ W.l y := by
    linarith only [heq,hy' a (mem_erase.mp ha).2,hy' b (mem_erase.mp hb).2,
      hy' c (mem_erase.mp hc').2,hy' d (mem_erase.mp hd).2]
  have he : ((((univ.erase a).erase b).erase c).erase d).erase z = {y} := by
    ext r
    have h := show (r ≠ y ∧ r ≠ z) ↔ r = a ∨ r = b ∨ r = c ∨ r = d by
      simpa [T] using (show r ∈ T ↔ r ∈ ({a,b,c,d} : Finset (Fin 6)) by rw [ht])
    have hyz := (mem_erase.mp hy).1
    simp only [mem_erase,mem_univ,mem_singleton]
    grind
  have h5 := dipLoopDiff8 W.ha W.hd W.hl W.hs x W.j a b c d z hab hac had hbc hbd hcd
    (hn _ ha) (hn _ hb) (hn _ hc') (hn _ hd) hz y he n
  have hf (k : ℕ) (hk : k < n+3) : 0 ≤ W.col8 k x :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp h5n) (by omega) k (by omega) (by omega)
  exact dipLoopRec8 (f:=fun k => W.col8 k x)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hsigma n h5
    (hf n (by omega)) (hf (n+1) (by omega)) (hf (n+2) (by omega)) (W.inN.mp h3) (W.inN.mp h5n)

lemma orderEarly8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} (h3 : x ∈ W.N 3) (h5 : x ∈ W.N 5) :
    (W.A^4) x x ≤ W.s*R^3/16 := by
  have he := W.orderEarlyEntry8 hz hy hy' hR (n:=0) h3 h5
  have ht : W.col8 5 x < 0 := W.inN.mp h5
  have h0 : 0 ≤ W.col8 0 x := no_third W.ha W.hd W.hl W.hs
    (W.inN.mp h3) (W.inN.mp h5) (by decide) 0 (by decide) (by decide)
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  have hs := W.hs
  have hx : 0 < W.col8 4 x := pos_of_mul_pos_right
    (by linarith only [ht,W.budgetPair8 x 4,powers_nn W.ha 5 x W.j] :
      0 < W.s*W.col8 4 x) hs.le
  have hy : 0 < W.col8 1 x := pos_of_mul_pos_right (hx.trans_le he) (by positivity)
  have hb := single_le_sum (s:=univ) (f:=fun i => (W.A^4) x i*(W.A^1) i W.j)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ x)
  rw [← Matrix.mul_apply,← pow_add] at hb
  have h1 : W.col8 1 x ≤ (W.A^1) x W.j := by
    linarith only [W.budgetPair8 x 0,mul_nonneg hs.le h0]
  apply le_of_mul_le_mul_right _ hy
  linarith only [W.budgetPair8 x 4,ht,mul_le_mul_of_nonneg_left he hs.le,
    (mul_le_mul_of_nonneg_left h1 (powers_nn W.ha 4 x x)).trans hb]

lemma orderFive8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {t : Fin 6} (h4 : t ∈ W.N 4) (h7 : t ∈ W.N 7) :
    (W.A^5) t t ≤ W.s*R^4/12 := by
  have he := (W.returnEntry8 hz hy hy' hR (by decide : 1 ≤ 1) h4 (by decide : 1+5 ≤ 7)
    (by decide) h7).1
  have ht : W.col8 7 t < 0 := W.inN.mp h7
  have h1 : 0 ≤ W.col8 1 t := no_third W.ha W.hd W.hl W.hs
    (W.inN.mp h4) (W.inN.mp h7) (by decide) 1 (by decide) (by decide)
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  have hs := W.hs
  have hx : 0 < W.col8 6 t := pos_of_mul_pos_right
    (by linarith only [ht,W.budgetPair8 t 6,powers_nn W.ha 7 t W.j] :
      0 < W.s*W.col8 6 t) hs.le
  have hy : 0 < W.col8 2 t := pos_of_mul_pos_right
    ((show 0 < 12*W.col8 6 t by positivity).trans_le he) (by positivity)
  have hb := single_le_sum (s:=univ) (f:=fun i => (W.A^5) t i*(W.A^2) i W.j)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ t)
  rw [← Matrix.mul_apply,← pow_add] at hb
  have h2 : W.col8 2 t ≤ (W.A^2) t W.j := by
    linarith only [W.budgetPair8 t 1,mul_nonneg hs.le h1]
  apply le_of_mul_le_mul_right _ hy
  linarith only [W.budgetPair8 t 6,ht,mul_le_mul_of_nonneg_left he hs.le,
    (mul_le_mul_of_nonneg_left h2 (powers_nn W.ha 5 t t)).trans hb]

lemma orderFour8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s) {x : Fin 6} {k : ℕ} (hk : 2 ≤ k)
    (ha : x ∈ W.N k) (hb : x ∈ W.N (k+3)) : (W.A^4) x x ≤ 0.132*R^4 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hza,hzb,hzc,hzd,he,_⟩ := W.backwardQuart8 hy hR
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  have hx := loopCost W.ha W.hd W.hl W.hs x W.j hk (by omega : k < k+3) (by omega)
    (W.inN.mp ha) (W.inN.mp hb) a b c d z hab hac had hbc hbd hcd hza hzb hzc hzd hz
    (by linarith only [hs,he,hr])
  dsimp only at hx
  rw [show k+3-(k-1)=4 by omega,← he] at hx
  linarith only [hx]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 1000000 in
lemma orderTwo8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t c b : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {c}) (h6 : W.N 6 = {t}) (h8 : b ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ 0.4*W.s^2*R^2*(-W.col8 0 r) ≤ W.col8 4 r ∧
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
  have hp := W.orderPayTwo8 hd (by positivity : 0 < 0.4*W.s^2*R^2) h4 h5 h6 h8 h0
  have hm := (W.mixLoop h (by decide : 1 ≤ 1) ht (by decide : 1+3 < 6) ht').1
  have h4t := W.dipLongLoops8 hz hy hy' hR (by decide : 1 ≤ 1) ht ht' (Or.inl rfl)
  have h5t := W.dipLongLoops8 hz hy hy' hR (by decide : 1 ≤ 1) ht ht' (Or.inr rfl)
  norm_num at h4t h5t
  exact orderClose8 hi hg (by positivity : 0 < (0.89*R)^2*(0.4*W.s^2*R^2)) hn hp
    (W.orderRotateTwo8 t c b hd)
    (orderTwoCost8 hr hs (powers_nn W.ha _ _ _) hm (by linarith only [h4t])
      (W.orderEarly8 hz hy hy' hR h3.1 hc) (by linarith only [h5t]))

set_option maxHeartbeats 1000000 in
lemma orderThree8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t c b a : Fin 6} (h4 : W.N 4 = {t}) (h5 : W.N 5 = {b}) (h6 : W.N 6 = {c})
    (h7 : W.N 7 = {t}) (h8 : a ∈ W.N 8)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ 0.4*W.s^2*R^2*(-W.col8 0 r) ≤ W.col8 4 r ∧
      r ≠ t ∧ r ≠ b ∧ r ≠ c)
    (h1 : W.orderLayer8 (W.l z) (0.89*R) 1 a)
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
      (mul_le_mul_of_nonneg_left (W.orderSingle8 h hs h4 (by decide) (by decide)
        (Or.inr rfl) (by decide) h1 b) (W.ha c b)))
  have hp := W.orderPayThree8 hd (by positivity : 0 < 0.4*W.s^2*R^2) h4 h5 h6 h7 h8 h0
  have hm := (W.mixLoop h (by decide : 1 ≤ 1) ht (by decide : 1+3 < 7) ht').2
  have h4t := (W.returnLoop8 hz hy hy' hR (by decide : 1 ≤ 1) ht
    (by decide : 1+5 ≤ 7) (by decide) ht').2 (by linarith only [hs,hr])
  exact orderClose8 hi hg (by positivity : 0 < (0.89*R)^3*(0.4*W.s^2*R^2)) hn hp
    (W.orderRotateThree8 t c b a _)
    (orderThreeCost8 hr hs (powers_nn W.ha _ _ _) hm h4t
      (W.orderFour8 hz hy hy' hR hs (by decide : 2 ≤ 2) h2.1 hb)
      (W.orderFour8 hz hy hy' hR hs (by decide : 2 ≤ 3) h3.1 hc)
      (W.orderFive8 hz hy hy' hR ht ht'))
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ReturnFrame8
open Matrix Finset
variable {W : Eight} {p j : ℕ} (F : W.ReturnFrame8 p j)
include F

lemma orderFrame8 (hcase : W.ReturnShiftCase8 p)
    (h0 : ∀ r ∈ W.N 0, r ∉ W.suffix p ∧ (r ∈ W.N 2 ∨ r ∈ W.N 3))
    (h2 : ∀ r ∈ W.N 2, r ∈ W.suffix p → ∃ a, 2 < a ∧ r ∈ W.N a)
    (h3 : ∀ r ∈ W.N 3, r ∈ W.suffix p → ∃ a, 3 < a ∧ r ∈ W.N a)
    {t c b : Fin 6} (h4 : W.N 4 = {t}) (ht : t ∈ W.suffix p)
    (hb : W.N 2 ∩ W.suffix p = {b}) (hc : W.N 3 ∩ W.suffix p = {c})
    (ho : (W.N 5 = {c} ∧ W.N 6 = {t} ∧ b ∈ W.N 8) ∨
      (W.N 5 = {b} ∧ W.N 6 = {c} ∧ W.N 7 = {t} ∧
        ∃ a, W.N 1 ∩ W.suffix p = {a} ∧ a ∈ W.N 8 ∧
          ∀ r ∈ W.N 1, r ∉ W.suffix p → r ∈ W.N 3)) : False := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  let R := ∑ i ∈ (univ.erase z).erase y,W.l i
  have hmax (i) := hz i (mem_univ i)
  have h : W.Spectral R (W.l z) := (W.duoAt hmax hy hy').1
  have hs := F.shift hmax hy hy' (R:=R) rfl hcase
  have layers (m : ℕ) (x : Fin 6) (he : W.N m ∩ W.suffix p = {x})
      (h1 : m=1 → ∀ r ∈ W.N 1, r ∉ W.suffix p → r ∈ W.N 3) :
      W.orderLayer8 (W.l z) (0.89*R) m x ∧ x ∈ W.suffix p := by
    have hx := mem_inter.mp (show x ∈ W.N m ∩ W.suffix p by simp [he])
    refine ⟨⟨hx.1,?_⟩,hx.2⟩
    intro r hr hn
    have hu : r ∉ W.suffix p := fun h => hn (mem_singleton.mp (he ▸
      (mem_inter.mpr ⟨hr,h⟩ : r ∈ W.N m ∩ W.suffix p)))
    exact ⟨(F.outsideMass h hu).2,fun e => h1 e r (e ▸ hr) hu,
      fun e => F.frameAlt h h2 h3 (e ▸ hr) hu⟩
  obtain ⟨h2b,hb'⟩ := layers 2 b hb (by simp)
  obtain ⟨h3c,hc'⟩ := layers 3 c hc (by simp)
  have high (r) (hr : r ∈ W.N 0) : 0.89*R ≤ W.A r r ∧
      0.4*W.s^2*R^2*(-W.col8 0 r) ≤ W.col8 4 r ∧ r ≠ t ∧ r ≠ b ∧ r ≠ c := by
    obtain ⟨hout,hd⟩ := h0 r hr
    have hm := (F.outsideMass h hout).2
    exact ⟨hm,W.budgetZero8 h hs.le hm
      (hd.imp_left fun a => ⟨a,F.frameAlt h h2 h3 a hout⟩),
      fun e => hout (e.symm ▸ ht),fun e => hout (e.symm ▸ hb'),fun e => hout (e.symm ▸ hc')⟩
  rcases ho with ⟨h5,h6,h8⟩|⟨h5,h6,h7,a,ha,h8,h1⟩
  · refine W.orderTwo8 hmax hy hy' rfl hs.le h4 h5 h6 h8 ?_ h2b h3c
    intro r hr
    obtain ⟨hd,hg,hn,_,hn'⟩ := high r hr
    exact ⟨hd,hg,hn,hn'⟩
  exact W.orderThree8 hmax hy hy' rfl hs.le h4 h5 h6 h7 h8 high
    (layers 1 a ha (fun _ => h1)).1 h2b h3c
end NLA.Statements.MF15.Eight.ReturnFrame8
