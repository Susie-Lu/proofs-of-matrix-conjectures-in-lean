import MF15Proof.FourRowBounds

/-! Compare the recovery and loop costs of returns of lengths two through four. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
noncomputable def buffer8 (R : ℝ) (k : ℕ) (i : Fin 6) :=
  W.col8 (k+1) i + R^2/(16*W.s)*(W.A^k) i W.j

lemma bufferNext8 (R : ℝ) (k : ℕ) (i : Fin 6) :
    ∑ r, W.A i r * W.buffer8 R k r = W.buffer8 R (k+1) i := by
  have he := W.mixSum (k+1) 1 i
  rw [pow_one] at he
  unfold buffer8
  simp_rw [mul_add,mul_left_comm (W.A i _) (R^2/(16*W.s)),sum_add_distrib,← mul_sum,
    ← Matrix.mul_apply,← pow_succ',he]

lemma bufferNN8 {R ρ : ℝ} (h : W.Spectral R ρ) {k : ℕ} (hk : 1 ≤ k) {i : Fin 6}
    (hi : i ∈ W.N (k+1) → ∃ q, k+1 < q ∧ i ∈ W.N q) :
    0 ≤ W.buffer8 R k i := by
  have hs := W.hs
  unfold buffer8
  by_cases hn : i ∈ W.N (k+1)
  · obtain ⟨q,hq,hi'⟩ := hi hn
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have ha := small_loss W.ha W.hd W.hl hs i W.j (by omega : 2 ≤ k+1) hq
      (W.inN.mp hn) (W.inN.mp hi') a b c d hab hac had hbc hbd hcd
    rw [← he,Nat.add_sub_cancel] at ha
    rw [add_comm,← neg_le_iff_add_nonneg,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold col8
    linarith only [ha]
  exact add_nonneg (le_of_not_gt fun ht => hn (W.inN.mpr ht))
    (mul_nonneg (by positivity) (powers_nn W.ha _ _ _))

def budgetAlt8 (ρ D : ℝ) (u : Fin 6) : Prop :=
  (∀ i ∈ W.N 3, ∃ q, 3 < q ∧ i ∈ W.N q) ∨
  ∃ v, u ≠ v ∧ ρ+D ≤ W.A u u + W.A v v ∧
    (∀ i ∈ W.N 3, i ≠ v → ∃ q, 3 < q ∧ i ∈ W.N q) ∧
    (∀ i ∈ W.N 2, i ≠ u → ∃ q, 2 < q ∧ i ∈ W.N q)

set_option maxHeartbeats 800000 in
lemma budgetLoss8 {R ρ D : ℝ} (h : W.Spectral R ρ) (hD : 0 < D)
    {u v : Fin 6} (hu : u ∈ W.N 2) (hne : u ≠ v) (hd : ρ+D ≤ W.A u u + W.A v v)
    (h2 : ∀ i ∈ W.N 2, i ≠ u → ∃ q, 2 < q ∧ i ∈ W.N q) :
    -((W.A u u-D)*W.s*(-W.col8 2 u)) ≤ W.A u v*W.buffer8 R 2 v := by
  let a := W.A v v
  let b := W.A u u
  let U := -W.col8 2 u
  have hp : 0 < U := neg_pos.mpr (W.inN.mp hu)
  have ha : 0 ≤ a := W.ha _ _
  have hb : 0 ≤ b-D := by unfold b; linarith only [hd,h.diag v]
  have hs := W.hs
  have hc : W.A u v*W.A v u ≤ a*(b-D) := by
    unfold a b
    linarith only [W.two_sum h hne,mul_le_mul_of_nonneg_left hd
      (by linarith only [h.rho] : 0 ≤ ρ),mul_le_mul_of_nonneg_right (h.diag v) hD.le]
  have hl := pair_lower (fun r => W.A v r*W.buffer8 R 1 r) v u hne.symm
    (fun r _ hr => mul_nonneg (W.ha _ _) (W.bufferNN8 h le_rfl (fun hn => h2 r hn hr)))
  rw [W.bufferNext8] at hl
  have h0 (k i) : W.col8 (k+1) i ≤ W.buffer8 R k i :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (powers_nn W.ha _ _ _))
  have hz : -(W.s*W.A v u*U) ≤ (a+W.s)*W.buffer8 R 2 v := by
    have he : 0 ≤ W.buffer8 R 2 v + W.s*W.buffer8 R 1 v := by
      have e : W.col8 3 v + W.s*W.col8 2 v = (W.A^3) v W.j := lev_pair W.hd hs 3 v W.j
      linarith only [h0 2 v,mul_le_mul_of_nonneg_left (h0 1 v) hs.le,e,powers_nn W.ha 3 v W.j]
    unfold U a
    linarith only [mul_le_mul_of_nonneg_left hl hs.le,mul_nonneg (W.ha v v) he,
      mul_le_mul_of_nonneg_left (h0 1 u) (mul_nonneg hs.le (W.ha v u))]
  change -((b-D)*W.s*U) ≤ _
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hs)
  linarith only [mul_le_mul_of_nonneg_left hz (W.ha u v),
    mul_le_mul_of_nonneg_right hc (mul_pos hs hp).le,
    mul_nonneg (mul_nonneg hb (sq_nonneg W.s)) hp.le]

lemma budgetGain8 {R ρ D : ℝ} (h : W.Spectral R ρ) (hD : 0 < D)
    {u : Fin 6} (hu : u ∈ W.N 2) (hd : D ≤ W.A u u) (hc : W.budgetAlt8 ρ D u) :
    D*W.s*(-W.col8 2 u)+(D-R^2/(16*W.s))*(W.A^3) u W.j ≤ W.col8 4 u := by
  have hs := W.hs
  let U := -W.col8 2 u
  have hp : 0 < U := neg_pos.mpr (W.inN.mp hu)
  have h3 : (W.A^3) u W.j + W.s*U ≤ W.buffer8 R 2 u := by
    have he : W.col8 3 u + W.s*W.col8 2 u = (W.A^3) u W.j := lev_pair W.hd hs 3 u W.j
    unfold buffer8 U
    linarith only [he,mul_nonneg (show 0 ≤ R^2/(16*W.s) by positivity) (powers_nn W.ha 2 u W.j)]
  have hsum : W.A u u*W.buffer8 R 2 u - (W.A u u-D)*W.s*U ≤ W.buffer8 R 3 u := by
    rcases hc with ht|⟨v,hne,hpair,ht,h2⟩
    · have h1 := single_le_sum (s:=univ) (f:=fun r => W.A u r*W.buffer8 R 2 r)
        (fun r _ => mul_nonneg (W.ha _ _) (W.bufferNN8 h (by decide) (ht r))) (mem_univ u)
      rw [W.bufferNext8] at h1
      exact (sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) hs.le) hp.le)).trans h1
    have h1 := pair_lower (fun r => W.A u r*W.buffer8 R 2 r) u v hne
      (fun r _ hr => mul_nonneg (W.ha _ _) (W.bufferNN8 h (by decide) (fun hn => ht r hn hr)))
    rw [W.bufferNext8] at h1
    rw [sub_eq_add_neg]
    exact (add_le_add le_rfl (W.budgetLoss8 h hD hu hne hpair h2)).trans h1
  change _ ≤ W.col8 4 u + R^2/(16*W.s)*(W.A^3) u W.j at hsum
  change D*W.s*U+_ ≤ _
  linarith only [hsum,mul_le_mul_of_nonneg_left h3 (W.ha u u),
    mul_le_mul_of_nonneg_right hd (powers_nn W.ha 3 u W.j)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma budgetDiag8 {u : Fin 6} {D : ℝ} (hd : D ≤ W.A u u) (k : ℕ) :
    D*(W.A^k) u W.j ≤ (W.A^(k+1)) u W.j := by
  rw [pow_succ',Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_right hd (powers_nn W.ha _ _ _)).trans
    (single_le_sum (s:=univ) (f:=fun r => W.A u r*(W.A^k) r W.j)
      (fun r _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ u))

lemma budgetPair8 (u : Fin 6) (k : ℕ) :
    W.col8 (k+1) u + W.s*W.col8 k u = (W.A^(k+1)) u W.j := lev_pair W.hd W.hs _ _ _

lemma budgetAfter8 (u : Fin 6) (k : ℕ) :
    W.s*(-W.col8 k u) ≤ W.col8 (k+1) u := by
  linarith only [W.budgetPair8 u k,powers_nn W.ha (k+1) u W.j]

lemma budgetPrior8 (u : Fin 6) (k : ℕ) :
    W.s^2*(-W.col8 k u) ≤ (W.A^(k+2)) u W.j - W.col8 (k+2) u := by
  linarith only [W.budgetPair8 u (k+1),mul_le_mul_of_nonneg_left (W.budgetAfter8 u k) W.hs.le]

lemma budgetFirst8 {R : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ W.s)
    {u : Fin 6} (hd : 0.89*R ≤ W.A u u) (h3 : u ∈ W.N 3) :
    0.52*R*W.s^2*(-W.col8 1 u) ≤ W.col8 4 u := by
  have hn : W.col8 3 u < 0 := W.inN.mp h3
  linarith only [W.budgetPair8 u 3,W.budgetDiag8 hd 3,
    mul_le_mul_of_nonneg_left (W.budgetPrior8 u 1) (by positivity : 0 ≤ 0.52*R),
    mul_le_mul_of_nonpos_right hs hn.le,mul_nonneg hr.le (powers_nn W.ha 3 u W.j)]

lemma budgetSlope8 {R : ℝ} (hr : 0 < R) (hs : 0.52*R ≤ W.s) :
    0.7*R ≤ 0.89*R-R^2/(16*W.s) := by
  have ht := W.hs
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]

lemma budgetZero8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {u : Fin 6} (hd : 0.89*R ≤ W.A u u)
    (hn : (u ∈ W.N 2 ∧ W.budgetAlt8 ρ (0.89*R) u) ∨ u ∈ W.N 3) :
    0.4*W.s^2*R^2*(-W.col8 0 u) ≤ W.col8 4 u := by
  have hr := h.pos
  have he := W.budgetPrior8 u 0
  have h2 := powers_nn W.ha 2 u W.j
  have h3 := W.budgetDiag8 hd 2
  rcases hn with ⟨hu,hc⟩|hu
  · have hg := W.budgetGain8 h (by positivity : 0 < 0.89*R) hu hd hc
    have hx : 0 < -W.col8 2 u := neg_pos.mpr (W.inN.mp hu)
    linarith only [hg,mul_le_mul_of_nonneg_left he (sq_nonneg R),
      mul_le_mul_of_nonneg_left h3 hr.le,mul_nonneg (sq_nonneg R) h2,
      mul_le_mul_of_nonneg_right (W.budgetSlope8 hr hs) (powers_nn W.ha 3 u W.j),
      mul_le_mul_of_nonneg_right hs (mul_pos hr hx).le,mul_nonneg (sq_nonneg R) hx.le]
  have he2 : 0 ≤ W.col8 2 u := le_of_not_gt fun hn => W.near (W.inN.mpr hn) hu
  have hn3 : W.col8 3 u < 0 := W.inN.mp hu
  linarith only [W.budgetPair8 u 3,W.budgetDiag8 hd 3,
    mul_le_mul_of_nonneg_left he (sq_nonneg R),mul_nonneg (sq_nonneg R) he2,
    mul_le_mul_of_nonneg_left h3 hr.le,mul_nonneg (sq_nonneg R) h2,
    mul_neg_of_pos_of_neg W.hs hn3]

lemma budgetSecond8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {u : Fin 6} (hd : 0.89*R ≤ W.A u u) (hu : u ∈ W.N 2)
    (hc : W.budgetAlt8 ρ (0.89*R) u) :
    0.89*R*W.s*(-W.col8 2 u) ≤ W.col8 4 u := by
  have hr := h.pos
  exact (le_add_of_nonneg_right (mul_nonneg
    ((show 0 ≤ 0.7*R by positivity).trans (W.budgetSlope8 hr hs))
    (powers_nn W.ha 3 u W.j))).trans (W.budgetGain8 h (by positivity) hu hd hc)

noncomputable def credit8 (t : Fin 6) (k : ℕ) (i : Fin 6) :=
  W.col8 (4+k) i - (W.A^k) i t * W.col8 4 t

lemma creditSum8 (t i : Fin 6) (k n : ℕ) :
    ∑ j, (W.A^n) i j * W.credit8 t k j = W.credit8 t (n+k) i := by
  unfold credit8
  simp only [mul_sub,← mul_assoc]
  rw [sum_sub_distrib,W.mixSum,← sum_mul,← Matrix.mul_apply,← pow_add,
    show 4+k+n=4+(n+k) by omega]

lemma creditNN8 {t : Fin 6} (ht : W.N 4 = {t}) (i : Fin 6) (k : ℕ) :
    0 ≤ W.credit8 t k i := by
  have he := W.freshOne (k:=k) ht i
  unfold credit8
  linarith only [he]

lemma creditLift8 {t : Fin 6} (ht : W.N 4 = {t}) (i : Fin 6) (k : ℕ) :
    W.A i i * W.credit8 t k i ≤ W.credit8 t (k+1) i := by
  rw [add_comm k 1,← W.creditSum8,pow_one]
  exact single_le_sum (f:=fun j => W.A i j * W.credit8 t k j)
    (fun j _ => mul_nonneg (W.ha _ _) (W.creditNN8 ht _ _)) (mem_univ i)

lemma creditMove8 {t : Fin 6} (ht : W.N 4 = {t}) {k : ℕ} {α : ℝ} (ha : 0 < α)
    (hb : ∀ r ∈ W.N 0, α*(-W.col8 0 r) ≤ W.credit8 t k r)
    (q : ℕ) (i : Fin 6) : α*(-W.col8 q i) ≤ W.credit8 t (q+k) i := by
  have h (r) : α*(-W.col8 0 r) ≤ W.credit8 t k r := by
    by_cases hn : r ∈ W.N 0
    · exact hb r hn
    exact (mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr
      (le_of_not_gt fun h => hn (W.inN.mpr h)))).trans (W.creditNN8 ht _ _)
  have hs := sum_le_sum (s:=univ) fun r _ => mul_le_mul_of_nonneg_left (h r) (powers_nn W.ha q i r)
  simp only [mul_left_comm ((W.A^q) i _) α,mul_neg,← mul_sum,sum_neg_distrib,W.mixSum,
    zero_add,W.creditSum8] at hs
  linarith only [hs]

set_option maxHeartbeats 900000 in
lemma budgetCut8 {t : Fin 6} (ht : W.N 4 = {t}) {L h q : ℕ}
    (ht' : t ∈ W.N (4+L)) (hq : q ≤ 4) (hl : 4 ≤ q+L) (hh : 4 ≤ h)
    {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hma : 3*(W.A^h) t t < 2*α) (hmb : 3*(W.A^L) t t ≤ β)
    (h0 : ∀ r ∈ W.N 0, α*(-W.col8 0 r) ≤ W.credit8 t (h-4) r)
    (hs : ∀ r ∈ W.N q, r ∈ W.N (q+h) ∨ β*(-W.col8 q r) ≤ W.credit8 t (q+L-4) r) :
    False := by
  let I := -W.col8 4 t
  have hI : 0 < I := neg_pos.mpr (W.inN.mp (by simp [ht]))
  have each (r) : α*β*(-W.col8 q r) ≤
      β*((W.A^(q+(h-4))) r t*I) + α*W.credit8 t (q+L-4) r := by
    have e : 0 ≤ β*((W.A^(q+(h-4))) r t*I) :=
      mul_nonneg hb.le (mul_nonneg (powers_nn W.ha _ _ _) hI.le)
    have f := mul_nonneg ha.le (W.creditNN8 ht r (q+L-4))
    by_cases hn : r ∈ W.N q
    · rcases hs r hn with hr|hr
      · have h1 := W.creditMove8 ht ha h0 q r
        unfold credit8 at h1
        rw [show 4+(q+(h-4))=q+h by omega] at h1
        have h2 : W.col8 (q+h) r < 0 := W.inN.mp hr
        unfold I
        linarith only [mul_le_mul_of_nonneg_left h1 hb.le,mul_neg_of_pos_of_neg hb h2,f]
      linarith only [mul_le_mul_of_nonneg_left hr ha.le,e]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le (neg_nonpos.mpr
      (le_of_not_gt fun h => hn (W.inN.mpr h)))).trans (add_nonneg e f)
  have H := sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (each r) (powers_nn W.ha (4-q) t r)
  simp only [mul_add,mul_left_comm ((W.A^(4-q)) t _) (α*β),
    mul_left_comm ((W.A^(4-q)) t _) β,mul_left_comm ((W.A^(4-q)) t _) α,
    sum_add_distrib,← mul_sum,mul_neg,sum_neg_distrib,W.mixSum,W.creditSum8] at H
  have E : ∑ r, (W.A^(4-q)) t r*((W.A^(q+(h-4))) r t*I) = (W.A^h) t t*I := by
    simp only [← mul_assoc,← sum_mul,← Matrix.mul_apply,← pow_add,
      show 4-q+(q+(h-4))=h by omega]
  rw [show q+(4-q)=4 by omega,show 4-q+(q+L-4)=L by omega] at H
  have hn : W.col8 (4+L) t < 0 := W.inN.mp ht'
  unfold credit8 at H
  have he := congrArg (fun z => β*z) E
  have h1 := mul_lt_mul_of_pos_right hma (mul_pos hb hI)
  have h2 := mul_le_mul_of_nonneg_right hmb (mul_pos ha hI).le
  unfold I at he h1 h2 H
  linarith only [H,he,h1,h2,mul_neg_of_pos_of_neg ha hn]

set_option maxHeartbeats 900000 in
lemma excursionGain8 {a : Fin 6} (h1 : W.N 1 = {a})
    {D : ℝ} (hd : W.s ≤ D) (hh : ∀ r ∈ W.N 0, D ≤ W.A r r) :
    (W.s*D^2-(D-W.s)*(∑ r ∈ W.N 0, W.A a r*W.A r a))*(-W.col8 1 a) ≤
      ∑ r ∈ W.N 0, W.A a r*W.col8 3 r := by
  have ha : a ∈ W.N 1 := by simp [h1]
  have hs := W.hs
  have hD := hs.trans_le hd
  have hl (r) (hr : r ∈ W.N 0) :
      W.s*D^2*(-W.col8 0 r)+(D-W.s)*(W.A r a*W.col8 1 a) ≤ W.col8 3 r := by
    have he : W.A r r * W.col8 1 r + W.A r a * W.col8 1 a ≤ W.col8 2 r :=
      W.only_lower ha (by simp [h1]) (fun e => W.near hr (e.symm ▸ ha))
    have h0 : 0 < -W.col8 0 r := neg_pos.mpr (W.inN.mp hr)
    have h1r : W.s*(-W.col8 0 r) ≤ W.col8 1 r := W.budgetAfter8 r 0
    have h2 : D*(W.s*(-W.col8 0 r))+W.A r a*W.col8 1 a ≤ W.col8 2 r :=
      (add_le_add_left (mul_le_mul (hh r hr) h1r (mul_pos hs h0).le (W.ha r r)) _).trans he
    have hm := single_le_sum (s:=univ) (f:=fun t => W.A r t*(W.A^2) t W.j)
      (fun t _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ r)
    rw [← Matrix.mul_apply,← pow_succ'] at hm
    have hp := (mul_le_mul_of_nonneg_right (hh r hr) (powers_nn W.ha 2 r W.j)).trans hm
    have he1 : W.col8 2 r+W.s*W.col8 1 r = (W.A^2) r W.j := lev_pair W.hd hs 2 r W.j
    have he2 : W.col8 3 r+W.s*W.col8 2 r = (W.A^3) r W.j := lev_pair W.hd hs 3 r W.j
    rw [← he1,← he2] at hp
    linarith only [hp,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hd),
      mul_le_mul_of_nonneg_left h1r (mul_pos hD hs).le]
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A a r*W.col8 0 r)
    (subset_univ (W.N 0)) (fun r _ hr => mul_nonneg (W.ha _ _)
      (le_of_not_gt fun h => hr (W.inN.mpr h)))
  have hm := W.mixSum 0 1 a
  rw [pow_one] at hm
  rw [hm] at hb
  calc
    _ ≤ W.s*D^2*(-∑ r ∈ W.N 0, W.A a r*W.col8 0 r) +
        (D-W.s)*((∑ r ∈ W.N 0, W.A a r*W.A r a)*W.col8 1 a) := by
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hs.le (sq_nonneg D))]
    _ ≤ _ := by
      rw [← sum_neg_distrib,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun r hr => ?_
      linarith only [mul_le_mul_of_nonneg_left (hl r hr) (W.ha a r)]

lemma excursionKeep8 {m : ℕ} {c : Fin 6} (hm : W.N m = {c}) {H : Finset (Fin 6)}
    (hc : c ∉ H) (L : ℕ) (i : Fin 6) :
    ∑ r ∈ H,(W.A^L) i r*W.col8 m r ≤ W.col8 (m+L) i + (W.A^L) i c*(-W.col8 m c) := by
  let f := fun r => (W.A^L) i r*W.col8 m r
  have hb : ∑ r ∈ H, f r ≤ ∑ r ∈ univ.erase c, f r := by
    refine sum_le_sum_of_subset_of_nonneg (fun r hr =>
      mem_erase.mpr ⟨fun e => hc (e ▸ hr),mem_univ _⟩) ?_
    intro r hr _
    refine mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => ?_)
    exact (mem_erase.mp hr).1 (mem_singleton.mp (hm ▸ (W.inN.mpr h : r ∈ W.N m)))
  have he := add_sum_erase univ f (mem_univ c)
  unfold f at he hb
  rw [W.mixSum] at he
  linarith only [he,hb]

set_option maxHeartbeats 950000 in
lemma excursionCost8 {a c : Fin 6} (h1 : W.N 1 = {a}) (h3 : W.N 3 = {c})
    {D : ℝ} (hd : W.s ≤ D) (hh : ∀ r ∈ W.N 0, D ≤ W.A r r)
    {k : ℕ} (hc : c ∈ W.N (6+k)) :
    D^k*(W.s*D^2-(D-W.s)*(∑ r ∈ W.N 0, W.A a r*W.A r a)) < (W.A^(3+k)) c c := by
  have hin : c ∈ W.N 3 := by simp [h3]
  have hout : c ∉ W.N 0 := fun h => (W.inN.mp h).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.inN.mp hin) (W.inN.mp hc) (by omega)
       0 (by decide) (by omega))
  have hn : W.col8 (3+(3+k)) c < 0 := W.inN.mp (by rw [show 3+(3+k)=6+k by omega]; exact hc)
  have hp : 0 < -W.col8 3 c := neg_pos.mpr (W.inN.mp hin)
  have hm : -W.col8 3 c ≤ (W.A^2) c a*(-W.col8 1 a) := W.freshOne (k:=2) h1 c
  have hD := W.hs.trans_le hd
  apply lt_of_mul_lt_mul_right _ (hp.le.trans hm)
  calc
    _ ≤ ((W.A^2) c a*D^k)*(∑ r ∈ W.N 0,W.A a r*W.col8 3 r) := by
      linarith only [mul_le_mul_of_nonneg_left (W.excursionGain8 h1 hd hh)
        (mul_nonneg (powers_nn W.ha 2 c a) (pow_pos hD k).le)]
    _ ≤ ∑ r ∈ W.N 0,(W.A^(3+k)) c r*W.col8 3 r := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hv : 0 ≤ W.col8 3 r := le_of_not_gt fun h =>
        hout ((mem_singleton.mp (h3 ▸ (W.inN.mpr h : r ∈ W.N 3))) ▸ hr)
      have hstep := single_le_sum (s:=univ) (f:=fun i => (W.A^2) c i*(W.A^(k+1)) i r)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ a)
      rw [← Matrix.mul_apply,← pow_add,show 2+(k+1)=3+k by omega] at hstep
      have ht := (mul_le_mul_of_nonneg_left (W.growEdge (i:=a) hD.le (hh r hr) k)
        (powers_nn W.ha 2 c a)).trans hstep
      linarith only [mul_le_mul_of_nonneg_right ht hv]
    _ < _ := by
      linarith only [W.excursionKeep8 h3 hout (3+k) c,hn,
        mul_le_mul_of_nonneg_left hm (powers_nn W.ha (3+k) c c)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
set_option maxHeartbeats 1000000 in
lemma budgetFive8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) {q : ℕ} (hq : n+5 ≤ q) (hq' : q ≤ n+7) (h5n : x ∈ W.N q) :
    24*(W.A^5) x x ≤ (R+W.s)*R^4 := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  obtain ⟨hu,hw⟩ := W.returnEntry8 hz hy hy' hR hn h3 hq hq' h5n
  have hr := h.pos
  have hs := W.hs
  have h1 : 0 < W.col8 (n+1) x := by
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have h2 : 6*W.col8 (n+2) x ≤ R*W.col8 (n+1) x := by
      rw [he]
      exact (charge_local W.ha W.hd W.hl hs x W.j (by omega : 3 ≤ n+3)
        (by omega : n+3 < q) (W.inN.mp h3) (W.inN.mp h5n) a b c d hab hac had hbc hbd hcd).1
    have hp : W.col8 (n+3) x+W.s*W.col8 (n+2) x = (W.A^(n+3)) x W.j :=
      lev_pair W.hd hs (n+3) x W.j
    have hx : W.col8 (n+3) x < 0 := W.inN.mp h3
    have ht : 0 < W.col8 (n+2) x := pos_of_mul_pos_right
      (show 0 < W.s*W.col8 (n+2) x by linarith only [hx,hp,powers_nn W.ha (n+3) x W.j]) hs.le
    exact pos_of_mul_pos_right ((show 0 < 6*W.col8 (n+2) x by positivity).trans_le h2) hr.le
  obtain ⟨u,v,hne,hd⟩ := h.duo
  have hratio : W.col8 (n+1) x ≤ (W.l u+W.l v)*W.col8 n x :=
    pre_ratio W.ha W.hd W.hl hs (by omega : 3 ≤ n+3) (by omega : n+3 < q)
      (W.inN.mp h3) (W.inN.mp h5n) u v hne (by omega : 2 ≤ n+1) (by omega)
  have hx := pos_of_mul_pos_right (h1.trans_le hratio) (add_pos (W.hl u) (W.hl v)).le
  have hg : 2*W.col8 (n+1) x ≤ R*(W.A^n) x W.j := by
    have heq : W.col8 n x + W.s*W.col8 (n-1) x = (W.A^n) x W.j := by
      unfold col8
      rw [Nat.sub_add_cancel hn]
      exact lev_pair W.hd hs n x W.j
    have h0 : 0 ≤ W.col8 (n-1) x := no_third W.ha W.hd W.hl hs
      (W.inN.mp h3) (W.inN.mp h5n) (by omega) (n-1) (by omega) (by omega)
    linarith only [hratio,mul_le_mul_of_nonneg_right hd hx.le,
      mul_le_mul_of_nonneg_left (show W.col8 n x ≤ (W.A^n) x W.j by
        linarith only [heq,mul_nonneg hs.le h0]) hr.le]
  have hb := single_le_sum (s:=univ) (f:=fun i => (W.A^5) x i*(W.A^n) i W.j)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ x)
  rw [← Matrix.mul_apply,← pow_add,show 5+n=n+5 by omega] at hb
  have h5 : W.col8 (n+5) x+W.s*W.col8 (n+4) x = (W.A^(n+5)) x W.j :=
    lev_pair W.hd hs (n+5) x W.j
  have ht : 12*(W.A^5) x x*(W.A^n) x W.j ≤ (R+W.s)*R^3*W.col8 (n+1) x := by
    linarith only [hb,h5,hu,mul_le_mul_of_nonneg_left hw hs.le]
  apply le_of_mul_le_mul_right _ h1
  linarith only [mul_le_mul_of_nonneg_left ht hr.le,
    mul_le_mul_of_nonneg_left hg (powers_nn W.ha 5 x x)]

lemma budgetLong8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {x : Fin 6} (h4 : x ∈ W.N 4) {q : ℕ} (hq : 6 ≤ q) (hq' : q ≤ 8) (hqn : x ∈ W.N q)
    {k : ℕ} (hk : k = 4 ∨ k = 5) :
    3*(W.A^k) x x < 2*((0.89*R)^(k-4)*(0.4*W.s^2*R^2)) := by
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  have hs2 := pow_le_pow_left₀ (show 0 ≤ 0.52*R by positivity) hs 2
  rcases hk with rfl|rfl
  · have h := (W.returnLoop8 hz hy hy' hR (by decide : 1 ≤ 1) h4 hq hq' hqn).2
      (by linarith only [hr,hs])
    rw [show 4-4=0 by decide,pow_zero]
    linarith only [h,mul_le_mul_of_nonneg_right hs2 (sq_nonneg R),pow_pos hr 4]
  have h := W.budgetFive8 hz hy hy' hR (by decide : 1 ≤ 1) h4 hq hq' hqn
  rw [show 5-4=1 by decide,pow_one]
  linarith only [h,mul_nonneg (sq_nonneg (W.s-0.52*R)) (pow_pos hr 3).le,
    mul_le_mul_of_nonneg_right hs (pow_pos hr 4).le,pow_pos hr 5]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma creditPad8 {t r : Fin 6} (ht : W.N 4 = {t}) {D : ℝ} (hd : 0 ≤ D) (hu : D ≤ W.A r r)
    (k : ℕ) : D^k*W.col8 4 r ≤ W.credit8 t k r := by
  induction k with
  | zero =>
    have hn : W.col8 4 t < 0 := W.inN.mp (by simp [ht])
    rw [pow_zero,one_mul]
    unfold credit8
    linarith only [mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha 0 r t) hn.le]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ((mul_le_mul_of_nonneg_left ih hd).trans
      (mul_le_mul_of_nonneg_right hu (W.creditNN8 ht r k))).trans (W.creditLift8 ht r k)

def budgetShort8 (ρ D : ℝ) (q : ℕ) (r : Fin 6) : Prop :=
  D ≤ W.A r r ∧ (q=1 → r ∈ W.N 3) ∧ (q=2 → W.budgetAlt8 ρ D r)

noncomputable def budgetRate8 (R s : ℝ) (L : ℕ) := if L=2 then s*R/2 else s*R^2/4

lemma budgetShortGain8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 0.52*R ≤ W.s)
    {t r : Fin 6} (ht : W.N 4 = {t}) {q L : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 3)
    (hL : L=2 ∨ L=3) (hl : 4 ≤ q+L) (hr : r ∈ W.N q)
    (hb : W.budgetShort8 ρ (0.89*R) q r) :
    budgetRate8 R W.s L*(-W.col8 q r) ≤ W.credit8 t (q+L-4) r := by
  obtain ⟨hd,h1,h2⟩ := hb
  have hR := h.pos
  have ht' := W.hs
  have hx : 0 < -W.col8 q r := neg_pos.mpr (W.inN.mp hr)
  refine le_trans ?_ (W.creditPad8 ht (by positivity : 0 ≤ 0.89*R) hd (q+L-4))
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
  · have hg := W.budgetFirst8 hR hs hd (h1 rfl)
    rw [show L=3 by omega]
    norm_num [budgetRate8]
    linarith only [hg,mul_le_mul_of_nonneg_right hs
      (mul_pos (mul_pos ht' hR) hx).le,mul_pos (mul_pos ht' (pow_pos hR 2)) hx]
  · have hg := W.budgetSecond8 h hs hd hr (h2 rfl)
    rcases hL with rfl|rfl
    · norm_num [budgetRate8]
      linarith only [hg,mul_pos (mul_pos ht' hR) hx]
    norm_num [budgetRate8]
    linarith only [mul_le_mul_of_nonneg_left hg hR.le,mul_pos (mul_pos ht' (pow_pos hR 2)) hx]
  have hg := W.budgetAfter8 r 3
  rcases hL with rfl|rfl
  · norm_num [budgetRate8]
    linarith only [mul_le_mul_of_nonneg_left hg hR.le,mul_pos (mul_pos ht' hR) hx]
  norm_num [budgetRate8]
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg R),mul_pos (mul_pos ht' (pow_pos hR 2)) hx]

lemma budgetBridge8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hs : 0.52*R ≤ W.s)
    {t : Fin 6} (ht : W.N 4 = {t}) {L k q : ℕ} (ht' : t ∈ W.N (4+L))
    (hL : L=2 ∨ L=3) (hk : k=4 ∨ k=5) (hq : 1 ≤ q) (hq' : q ≤ 3) (hl : 4 ≤ q+L)
    (h0 : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧
      ((r ∈ W.N 2 ∧ W.budgetAlt8 (W.l z) (0.89*R) r) ∨ r ∈ W.N 3))
    (hh : ∀ r ∈ W.N q, r ∈ W.N (q+k) ∨ W.budgetShort8 (W.l z) (0.89*R) q r) :
    False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  have ht4 : t ∈ W.N 4 := by simp [ht]
  have hsp := W.hs
  have he := W.budgetLong8 hz hy hy' hR hs ht4 (by omega : 6 ≤ 4+L) (by omega) ht' hk
  have hb : 0 < budgetRate8 R W.s L := by unfold budgetRate8; split <;> positivity
  refine W.budgetCut8 ht ht' (by omega : q ≤ 4) hl (by omega : 4 ≤ k) (by positivity) hb he ?_ ?_ ?_
  · obtain ⟨h2,h3⟩ := W.mixLoop h (by decide : 1 ≤ 1) ht4 (by omega : 1+3 < 4+L) ht'
    rcases hL with rfl|rfl
    · norm_num [budgetRate8]; linarith only [h2]
    norm_num [budgetRate8]; linarith only [h3]
  · intro r hn
    obtain ⟨hd,hm⟩ := h0 r hn
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (W.budgetZero8 h hs hd hm)
      (by positivity)).trans (W.creditPad8 ht (by positivity) hd _)
  intro r hn
  exact (hh r hn).imp_right (W.budgetShortGain8 h hs ht hq hq' hL hl hn)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

lemma backwardScalar8 {a b c d σ R u v w x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : a ≤ σ) (hb' : b ≤ σ) (hc' : c ≤ σ) (hd' : d ≤ σ)
    (hR : R = a+b+c+d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hp : v ≤ 2*σ*u) (ht : 6*w ≤ R*v)
    (h : (a*b+a*c+b*c)*w ≤ a*b*c*v ∨
      (R*x+pairSum a b c d*w ≤ cubicSum a b c d*v ∧
        pairSum a b c d*v ≤ cubicSum a b c d*u+R*w+x)) :
    w ≤ σ^2*u := by
  have hs := ha.trans_le ha'
  have hr : 0 < R := by rw [hR]; positivity
  have small (h : 3*w ≤ σ*v) : w ≤ σ^2*u := by
    linarith only [h,mul_le_mul_of_nonneg_left hp hs.le,mul_nonneg (sq_nonneg σ) hu]
  rcases h with h|⟨h,h'⟩
  · apply small
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b+a*c+b*c)
    linarith only [h,mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ b*c*v),
      mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ a*c*v),
      mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ a*b*v)]
  by_cases hσ : R ≤ 3*σ
  · linarith only [ht,mul_le_mul_of_nonneg_right hσ hv,mul_le_mul_of_nonneg_left hp hs.le]
  have hE : R^2 ≤ 3*pairSum a b c d := by
    have hh : R^2 ≤ 2*pairSum a b c d+σ*R := by
      rw [hR]
      unfold pairSum
      linarith only [mul_le_mul_of_nonneg_left ha' ha.le,mul_le_mul_of_nonneg_left hb' hb.le,
        mul_le_mul_of_nonneg_left hc' hc.le,mul_le_mul_of_nonneg_left hd' hd.le]
    linarith only [hh,mul_le_mul_of_nonneg_left (le_of_not_ge hσ) hr.le]
  have hE' : pairSum a b c d ≤ R^2 := by
    rw [hR]
    unfold pairSum
    nlinarith [sq_nonneg (a+b+c+d)]
  have hsum : 6*(R*w+x) ≤ R*(R*v) := by
    have hh := charge_drop a b c d (R*v) (R*w+x) 0 0 ha hb hc hd
      (by positivity) (by positivity) le_rfl le_rfl (Or.inr (by
        rw [← hR]
        linarith only [mul_le_mul_of_nonneg_left h hr.le,mul_le_mul_of_nonneg_right hE' hx]))
    rw [← hR] at hh
    exact hh.1
  have hvu : 8*v ≤ 3*R*u := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [hsum,h',mul_le_mul_of_nonneg_right hE hv,
      mul_le_mul_of_nonneg_right (sym_bounds _ _ _ _ ha hb hc hd).1 hu,
      show (a+b+c+d)^3*u = R^3*u by rw [hR]]
  have hbnd : R ≤ 4*σ := by linarith only [hR,ha',hb',hc',hd']
  linarith only [ht,mul_le_mul_of_nonneg_left hvu hr.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hbnd 2) hu]

set_option maxHeartbeats 800000 in
lemma backwardCube8 {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 4 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {z : Fin 6} (hz : ∀ i, l i ≤ l z) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {σ : ℝ} (ha' : l a ≤ σ) (hb' : l b ≤ σ) (hc' : l c ≤ σ) (hd' : l d ≤ σ) :
    (A^3) i i < s*σ^2 := by
  classical
  let f := fun m => lev S l s m i j
  let G := dropTerm (l a) f
  have pair (m : ℕ) : f (m+1) + s*f m = (A^m) i j := lev_pair hd hs m i j
  have flags (k : ℕ) (hk : f (k+1) < 0) : 0 < f k ∧ G k < 0 ∧ 0 < G (k+1) := by
    have hleft : 0 < f k := pos_of_mul_pos_right
      (by linarith only [pair k,hk,powers_nn ha k i j] : 0 < s*f k) hs.le
    refine ⟨hleft,?_,?_⟩ <;> unfold G dropTerm
    · linarith only [hk,mul_pos (hl a) hleft]
    · linarith only [mul_neg_of_pos_of_neg hs hk, pair (k+1),powers_nn ha (k+1) i j,
        mul_neg_of_pos_of_neg (hl a) hk]
  obtain ⟨hfp,hpn,hpp⟩ := flags p hnp
  obtain ⟨_,hqn,hqp⟩ := flags q hnq
  let coefs := fun i' => S i i' * S⁻¹ i' j / (s+l i')
  have hf (m : ℕ) : f m = ∑ i' ∈ univ, coefs i' * l i'^m := by
    rw [show f m = _ from spec_apply S (fun k => l k^m/(s+l k)) i j]
    exact sum_congr rfl fun k _ => by unfold coefs; ring
  have ht := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  have hdrop := drop_pattern G (l b) (l c) (l d) (hl b) (hl c) (hl d)
    (by omega : 2 ≤ p) hq hpn hpp hqn hqp (by
      refine ⟨(((univ.erase a).erase b).erase c).erase d,
        (fun k => coefs k*(l k-l a)*(l k-l b)*(l k-l c)*(l k-l d)),fun k => Real.log (l k),?_,?_⟩
      · simp [card_erase_of_mem,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
      · intro m
        rw [show dropTerm (l d) (dropTerm (l c) (dropTerm (l b) G)) m = _ from ht m]
        refine sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_def_of_pos (hl k), Real.rpow_natCast])
  have hn (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p) : 0 ≤ f m := by
    rw [← Nat.sub_add_cancel hm]
    exact no_third ha hd hl hs hnp hnq hq.ne _ (by omega) (by omega)
  have hpr : f (p-2+1) ≤ (l a+l b)*f (p-2) :=
    pre_ratio ha hd hl hs (by omega : 3 ≤ p) hq hnp hnq a b hab (by omega) (by omega)
  rw [show p-2+1=p-1 by omega] at hpr
  have hu := hn (p-2) (by omega) (by omega)
  have hv := hn (p-1) (by omega) (by omega)
  have hw := hn (p-3) (by omega) (by omega)
  have ht1 : 6*f p ≤ (l a+l b+l c+l d)*f (p-1) :=
    (charge_local ha hd hl hs i j (by omega : 3 ≤ p) hq hnp hnq a b c d hab hac had hbc hbd hcd).1
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 ≤ f (p+2) := by linarith only [pair (p+1),powers_nn ha (p+1) i j,mul_pos hs hx]
  have hf3 : f p ≤ σ^2*f (p-2) := by
    refine backwardScalar8 (hl a) (hl b) (hl c) (hl d) ha' hb' hc' hd' rfl hu hv hfp.le hx.le
      (hpr.trans (mul_le_mul_of_nonneg_right (by linarith only [ha',hb']) hu)) ht1 ?_
    rcases hdrop with he|he
    · left
      unfold G dropTerm at he
      rw [show p-1+1=p by omega] at he
      linarith only [he,hy,mul_nonneg (add_pos (add_pos (hl a) (hl b)) (hl c)).le hx.le]
    · right
      have ht' : diff4 (l a) (l b) (l c) (l d) f (p-3) ≤ 0 := by
        by_contra! h
        have hh := diff4_step ha hd hl hs i j a b c d z hab hac had hbc hbd hcd
          hza hzb hzc hzd hz (p-3) h
        rw [show p-3+1=p-2 by omega] at hh
        exact he.not_ge hh.le
      change diff4 (l a) (l b) (l c) (l d) f (p-2) < 0 at he
      rw [diff4_apply,show p-2+4=p+2 by omega,show p-2+3=p+1 by omega,
        show p-2+2=p by omega,show p-2+1=p-1 by omega] at he
      rw [diff4_apply,show p-3+4=p+1 by omega,show p-3+3=p by omega,
        show p-3+2=p-1 by omega,show p-3+1=p-2 by omega] at ht'
      have hprod := (mul_pos (mul_pos (mul_pos (hl a) (hl b)) (hl c)) (hl d)).le
      constructor
      · linarith only [he,hy,mul_nonneg hprod hu]
      · linarith only [ht',mul_nonneg hprod hw]
  have hp2 := pos_of_mul_pos_right (hfp.trans_le hf3) (sq_nonneg σ)
  have hp3 : f (p-2) ≤ (A^(p-3)) i j := by
    have hh := pair (p-3)
    rw [show p-3+1=p-2 by omega] at hh
    linarith only [hh,mul_nonneg hs.le hw]
  have hh := single_le_sum (f:=fun r => (A^3) i r*(A^(p-3)) r j)
    (fun r _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 3+(p-3)=p by omega] at hh
  apply lt_of_mul_lt_mul_right _ hp2.le
  linarith only [pair p,hx,mul_le_mul_of_nonneg_left hp3 (powers_nn ha 3 i i),hh,
    mul_le_mul_of_nonneg_left hf3 hs.le]
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma backwardThree8 {p q d : ℕ} (hp : 4 ≤ p) (hd : d ≤ 3) (he : q+d=p) {i : Fin 6}
    (hi : W.N p = {i}) (hit : i ∈ W.N (p+3)) :
    ∃ r ∈ W.N q, 0 < (W.A^d) i r ∧ ∀ k < q, r ∉ W.N k := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l
    (card_pos.mp (by simp))
  have hez (k) := hz k (mem_univ k)
  have hni : i ∈ W.N p := by rw [hi]; simp
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,f,hab,hac,haf,hbc,hbf,hcf,ht⟩ := card_eq_four.mp hc
  have hn (k) (hk : k ∈ T) : z ≠ k ∧ W.l k ≤ W.l y :=
    ⟨(mem_erase.mp (mem_erase.mp hk).2).1.symm,hy' k (mem_erase.mp hk).2⟩
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hf := hn f (by rw [ht]; simp)
  have hcube := backwardCube8 W.ha W.hd W.hl W.hs i W.j hp (by omega : p < p+3)
    (W.inN.mp hni) (W.inN.mp hit) a b c f hab hac haf hbc hbf hcf hez
    ha.1 hb.1 hc'.1 hf.1 ha.2 hb.2 hc'.2 hf.2
  subst p
  obtain ⟨r,hr,hw,hb⟩ := W.backwardWeight8 hd hi (e:=0) le_rfl (L:=3)
    (by rw [zero_mul]; exact W.inN.mp hit)
  rw [add_zero] at hb
  exact ⟨r,hr,hw,W.backwardFresh8 hez (mem_erase.mp hy).1 (L:=2) hr
    (hb.trans_le (mul_le_mul_of_nonneg_right hcube.le (neg_nonneg.mpr (W.inN.mp hr).le)))⟩

lemma backwardAny8 {p q L : ℕ} (hL : L = 2 ∨ L = 3) (hp : L < p)
    (hqp : q ≤ p) (hpq : p ≤ q+L) {i : Fin 6}
    (hi : W.N p = {i}) (hit : i ∈ W.N (p+L)) :
    ∃ r ∈ W.N q, 0 < (W.A^(p-q)) i r ∧ ∀ k < q, r ∉ W.N k := by
  rcases hL with rfl|rfl
  · obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
    obtain ⟨y,hy⟩ := (show (univ.erase z : Finset (Fin 6)).Nonempty from card_pos.mp (by simp))
    obtain ⟨_,r,hr,hw,_,hf⟩ := W.backwardReturn8 (fun k => hz k (mem_univ k)) hy rfl hp
      (by omega : p-q ≤ 2) (Nat.add_sub_of_le hqp) hi hit
    exact ⟨r,hr,hw,hf.1⟩
  · exact W.backwardThree8 hp (by omega) (Nat.add_sub_of_le hqp) hi hit

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ReturnFrame8
open Matrix Finset
variable {W : Eight} {p j : ℕ} (F : W.ReturnFrame8 p j)
include F

lemma frameAlt {R ρ : ℝ} (h : W.Spectral R ρ)
    (h2 : ∀ r ∈ W.N 2, r ∈ W.suffix p → ∃ q, 2 < q ∧ r ∈ W.N q)
    (h3 : ∀ r ∈ W.N 3, r ∈ W.suffix p → ∃ q, 3 < q ∧ r ∈ W.N q)
    {u : Fin 6} (hu : u ∈ W.N 2) (hu' : u ∉ W.suffix p) :
    W.budgetAlt8 ρ (0.89*R) u := by
  by_cases hn : ∀ r ∈ W.N 3, r ∈ W.suffix p
  · exact .inl fun r hr => h3 r hr (hn r hr)
  push Not at hn
  obtain ⟨v,hv,hv'⟩ := hn
  have huv : u ≠ v := by rintro rfl; exact W.near hu hv
  have hc : (W.suffix p)ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu')
      (singleton_subset_iff.mpr (mem_compl.mpr hv'))) ?_
    rw [card_compl,F.hb,card_pair huv]; decide
  have inside (r) (hu : r ≠ u) (hv : r ≠ v) : r ∈ W.suffix p := by
    by_contra ht
    have he := mem_compl.mpr ht
    simp [hc,hu,hv] at he
  refine .inr ⟨v,huv,?_,?_,?_⟩
  · linarith only [F.pairMass h huv hu' hv',h.small]
  · intro i hi hi'
    exact h3 i hi (inside i (by rintro rfl; exact W.near hu hi) hi')
  intro i hi hi'
  exact h2 i hi (inside i hi' (by rintro rfl; exact W.near hi hv))

lemma budgetFrame8 (hcase : W.ReturnShiftCase8 p)
    {t : Fin 6} (ht : W.N 4 = {t}) {L k q : ℕ} (ht' : t ∈ W.N (4+L))
    (hL : L=2 ∨ L=3) (hk : k=4 ∨ k=5) (hq : 1 ≤ q) (hq' : q ≤ 3) (hl : 4 ≤ q+L)
    (h0 : ∀ r ∈ W.N 0, r ∉ W.suffix p ∧ (r ∈ W.N 2 ∨ r ∈ W.N 3))
    (h2 : ∀ r ∈ W.N 2, r ∈ W.suffix p → ∃ a, 2 < a ∧ r ∈ W.N a)
    (h3 : ∀ r ∈ W.N 3, r ∈ W.suffix p → ∃ a, 3 < a ∧ r ∈ W.N a)
    (hh : ∀ r ∈ W.N q, r ∈ W.N (q+k) ∨ (r ∉ W.suffix p ∧ (q=1 → r ∈ W.N 3))) :
    False := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  let R := ∑ i ∈ (univ.erase z).erase y,W.l i
  have hmax (i) := hz i (mem_univ i)
  have h : W.Spectral R (W.l z) := (W.duoAt hmax hy hy').1
  have hs := F.shift hmax hy hy' (R:=R) rfl hcase
  refine W.budgetBridge8 hmax hy hy' rfl hs.le ht ht' hL hk hq hq' hl ?_ ?_
  · intro r hr
    obtain ⟨ho,hm⟩ := h0 r hr
    exact ⟨(F.outsideMass h ho).2,hm.imp_left fun a => ⟨a,F.frameAlt h h2 h3 a ho⟩⟩
  intro r hr
  rcases hh r hr with hm|⟨ho,h1⟩
  · exact .inl hm
  exact .inr ⟨(F.outsideMass h ho).2,h1,fun e => F.frameAlt h h2 h3 (e ▸ hr) ho⟩

end NLA.Statements.MF15.Eight.ReturnFrame8
