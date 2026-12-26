import MF15Proof.ThreeLayers

/-! Bound a long return with a weighted sum of paths. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma lateOrdinary8 {a : Fin 6} (h1 : W.N 1 = {a}) {D : ℝ} (hd : 0 < D)
    (hh : ∀ r ∈ W.N 0, D ≤ W.A r r) :
    (W.s*(D+W.s)-(∑ r ∈ W.N 0,W.A a r*W.A r a))*(-W.col8 1 a) ≤
      ∑ r ∈ W.N 0,W.A a r*(W.A^2) r W.j := by
  have ha : a ∈ W.N 1 := by simp [h1]
  have hs := W.hs
  have hl (r) (hr : r ∈ W.N 0) :
      W.s*(D+W.s)*(-W.col8 0 r)+W.A r a*W.col8 1 a ≤ (W.A^2) r W.j := by
    have he : W.A r r * W.col8 1 r + W.A r a * W.col8 1 a ≤ W.col8 2 r :=
      W.only_lower ha (by simp [h1]) (fun e => W.near hr (e.symm ▸ ha))
    have h0 : 0 < -W.col8 0 r := neg_pos.mpr (W.inN.mp hr)
    have h1r : W.s*(-W.col8 0 r) ≤ W.col8 1 r := W.budgetAfter8 r 0
    have hy : W.col8 2 r+W.s*W.col8 1 r = (W.A^2) r W.j := W.budgetPair8 r 1
    linarith only [he,hy,mul_le_mul (hh r hr) h1r (mul_pos hs h0).le (W.ha r r),
      mul_le_mul_of_nonneg_left h1r hs.le]
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A a r*W.col8 0 r)
    (subset_univ (W.N 0)) (fun r _ hr => mul_nonneg (W.ha _ _)
      (le_of_not_gt fun h => hr (W.inN.mpr h)))
  have hm := W.mixSum 0 1 a
  rw [pow_one] at hm
  rw [hm] at hb
  calc
    _ ≤ W.s*(D+W.s)*(-∑ r ∈ W.N 0, W.A a r*W.col8 0 r) +
        (∑ r ∈ W.N 0,W.A a r*W.A r a)*W.col8 1 a := by
      linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ W.s*(D+W.s))]
    _ ≤ _ := by
      rw [← sum_neg_distrib,sum_mul,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun r hr => ?_
      linarith only [mul_le_mul_of_nonneg_left (hl r hr) (W.ha a r)]

lemma lateScalar8 {s R σ F : ℝ} (hs : 0 < s) (hr : 0 < R)
    (hy : R/4 ≤ σ) (ht : s ≤ 0.52*R)
    (hf : (R+σ-s)*F ≤ s*R*(σ+0.41*R)) :
    s*R/10 ≤ s*(σ+0.64*R+s)-F := by
  have hp : (σ+0.64*R+s-R/10)*(R+σ-s) ≥ R*(σ+0.41*R) := by
    linarith only [sq_nonneg σ,sq_nonneg R,mul_le_mul_of_nonneg_left hy hr.le,
      mul_le_mul_of_nonneg_left ht hs.le,mul_le_mul_of_nonneg_left ht hr.le]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < R+σ-s)
  linarith only [hf,mul_le_mul_of_nonneg_left hp hs.le]

lemma lateGrow8 {R : ℝ} (hr : 0 < R) (ht : W.s ≤ 0.52*R)
    {r : Fin 6} (hd : 0.89*R ≤ W.A r r)
    {k : ℕ} (hk : k ≤ 2) (hn : r ∉ W.N (3+k)) :
    R^(3+k)/9*(W.A^2) r W.j ≤ W.col8 (5+k) r := by
  have hs := W.hs
  let D := 0.89*R
  have hD : 0 < D := by unfold D; positivity
  have hg (n : ℕ) : D^n*(W.A^2) r W.j ≤ (W.A^(2+n)) r W.j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_le_mul_of_nonneg_left ih hD.le).trans (W.budgetDiag8 hd _)
  have h0 : 0 ≤ W.col8 (3+k) r := le_of_not_gt fun h => hn (W.inN.mpr h)
  have h4 := W.budgetPair8 r (3+k)
  have h5 := W.budgetPair8 r (4+k)
  rw [show 3+k+1=4+k by omega] at h4
  rw [show 4+k+1=5+k by omega] at h5
  have hy := W.budgetDiag8 hd (4+k)
  rw [show 4+k+1=5+k by omega] at hy
  have he : 0.37*R*(W.A^(4+k)) r W.j ≤ W.col8 (5+k) r := by
    linarith only [hy,h5,congrArg (fun z => W.s*z) h4,
      mul_le_mul_of_nonneg_right ht (powers_nn W.ha (4+k) r W.j),
      mul_nonneg (sq_nonneg W.s) h0]
  have hm : R^(3+k)/9 ≤ 0.37*R*D^(2+k) := by
    unfold D
    interval_cases k <;> norm_num <;> first
      | linarith only [pow_pos hr 3]
      | linarith only [pow_pos hr 4]
      | linarith only [pow_pos hr 5]
  have hx := hg (2+k)
  rw [show 2+(2+k)=4+k by omega] at hx
  linarith only [he,mul_le_mul_of_nonneg_left hx (show 0 ≤ 0.37*R by positivity),
    mul_le_mul_of_nonneg_right hm (powers_nn W.ha 2 r W.j)]

lemma lateCost8 {a c i : Fin 6} {k : ℕ} (hk : k ≤ 2)
    (h1 : W.N 1 = {a}) (h3 : W.N 3 = {c}) (hi : W.N (5+k) = {i}) (ha : a ∈ W.N (6+k))
    {R : ℝ} (hr : 0 < R) (ht : W.s ≤ 0.52*R)
    (hd : ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ r ∉ W.N (3+k) ∧ r ≠ i)
    (ho : W.s*R/10*(-W.col8 1 a) ≤ ∑ r ∈ W.N 0, W.A a r*(W.A^2) r W.j)
    (h2 : 6*(W.A^2) c c ≤ W.s*R)
    {B : ℝ} (hb : 0 ≤ B) (hp : -W.col8 (5+k) i ≤ B*(-W.col8 5 c))
    (hloop : W.A a i*B*(W.A^2) c a ≤ R^(3+k)/16) : False := by
  have hs := W.hs
  have hx : 0 < -W.col8 1 a := neg_pos.mpr (W.inN.mp (by simp [h1]))
  have hneg : W.col8 (5+k+1) a < 0 := W.inN.mp (by rw [show 5+k+1=6+k by omega]; exact ha)
  have hcut := W.excursionKeep8 hi (H:=W.N 0) (fun hn => (hd i hn).2.2 rfl) 1 a
  rw [pow_one] at hcut
  have he : R^(3+k)/9*(W.s*R/10*(-W.col8 1 a)) < W.A a i*(-W.col8 (5+k) i) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ho (by positivity)) ?_
    rw [mul_sum]
    apply lt_of_le_of_lt _ (hcut.trans_lt (by linarith only [hneg]))
    refine sum_le_sum fun r hm => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (W.lateGrow8 hr ht (hd r hm).1 hk (hd r hm).2.1) (W.ha a r)
  have h5 : -W.col8 5 c ≤ (W.A^2) c c*(-W.col8 3 c) := W.freshOne (k:=2) h3 c
  have h31 : -W.col8 3 c ≤ (W.A^2) c a*(-W.col8 1 a) := W.freshOne (k:=2) h1 c
  have hu := (h5.trans (mul_le_mul_of_nonneg_left h31 (powers_nn W.ha _ _ _)))
  have hf := he.trans_le (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left hu hb)) (W.ha a i))
  have hm := mul_le_mul hloop h2 (by have := powers_nn W.ha 2 c c; positivity) (by positivity)
  linarith only [hf,mul_le_mul_of_nonneg_right hm hx.le,
    mul_pos (pow_pos hr (3+k)) (mul_pos (mul_pos hs hr) hx)]

lemma lateRotate8 (a c m n : Fin 6) :
    W.A a n*(W.A n m*W.A m c)*(W.A^2) c a ≤ (W.A^5) m m ∧
    W.A a n*(W.A n m*W.A m c)*(W.A^2) c a ≤ (W.A^5) n n := by
  have hr (i : Fin 6) : (W.A^2) c a*W.A a i ≤ (W.A^3) c i := by
    simpa only [pow_one] using W.orderProd8 2 1 c a i
  have hu : (W.A^3) c n * W.A n m ≤ (W.A^4) c m := by
    simpa only [pow_one] using W.orderProd8 3 1 c n m
  constructor
  · have h := (mul_le_mul_of_nonneg_right (hr n) (W.ha n m)).trans hu
    linarith only [mul_le_mul_of_nonneg_left h (W.ha m c),W.orderLeft8 4 m c m]
  linarith only [mul_le_mul_of_nonneg_left (hr n) (mul_nonneg (W.ha n m) (W.ha m c)),
    W.orderTwoLeft8 3 n m c n]

lemma lateRotateOne8 (a c m : Fin 6) :
    W.A a m*W.A m c*(W.A^2) c a ≤ (W.A^4) c c := by
  have h : W.A a m*W.A m c ≤ (W.A^2) a c := by
    simpa only [pow_one] using W.orderProd8 1 1 a m c
  linarith only [mul_le_mul_of_nonneg_left h (powers_nn W.ha 2 c a),W.orderProd8 2 2 c a c]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ThreePlace8
open Matrix Finset
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.ThreePlace8 j z y R)
include P

lemma lateSource {a : Fin 6} (h1 : W.N 1 = {a}) {q : ℕ} (hq : 5 ≤ q)
    (ha : a ∈ W.N q) :
    W.s*R/10*(-W.col8 1 a) ≤ ∑ r ∈ W.N 0, W.A a r*(W.A^2) r W.j := by
  have h1a : a ∈ W.N 1 := by simp [h1]
  have hprev : a ∉ W.N (q-2) := fun hn => (W.inN.mp hn).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.inN.mp h1a) (W.inN.mp ha) (by omega)
      _ (by omega) (by omega))
  have hh (r) (hr : r ∈ W.N 0) : W.l y+0.64*R ≤ W.A r r :=
    (le_max_left ..).trans (P.sharpMass (P.zeroOut hr))
  have hF := W.excursion8 P.hz P.hy P.hy' P.hR hh hq ha hprev
  obtain ⟨b,_,_,_,_,_,_,_,_,_,hzb,_,_,_,_,hy⟩ := W.backwardQuart8 P.hy P.hR
  have hs := hy.trans (P.hy' b (mem_erase.mpr ⟨hzb.symm,mem_univ _⟩))
  have hr := P.spectral.pos
  have ht := lateScalar8 W.hs hr hs P.small.le hF
  exact (mul_le_mul_of_nonneg_right ht (neg_nonneg.mpr (W.inN.mp h1a).le)).trans
    (W.lateOrdinary8 h1 (by linarith) hh)

lemma lateHigh {k : ℕ} (hk : k ≤ 2) {i : Fin 6} (hi : W.N (5+k) = {i}) :
    ∀ r ∈ W.N 0, 0.89*R ≤ W.A r r ∧ r ∉ W.N (3+k) ∧ r ≠ i := by
  intro r hr
  have ho := P.zeroOut hr
  exact ⟨(P.F.outsideMass P.spectral ho).2,fun hn => ho (P.late (by omega) hn),
    fun e => ho (P.late (by omega : 3 ≤ 5+k) (by simp [hi,e]))⟩

lemma lateLast {a c : Fin 6} (h1 : W.N 1 = {a}) (h8 : W.N 8 = {a}) :
    W.A a (W.v 7)*(W.A (W.v 7) (W.v 6)*W.A (W.v 6) c)*(W.A^2) c a ≤ R^5/16 := by
  have h4 := W.v_in 4 (by decide)
  have hb := P.late (by decide : 3 ≤ 4) h4
  obtain ⟨k,hk,hu,he⟩ := P.futureFive hb
  have hn : W.v 4 ∈ W.N k := by simp [he]
  have h5 : k ≠ 5 := by rintro rfl; exact W.near h4 hn
  have h8' : k ≠ 8 := by
    rintro rfl
    rw [h8,mem_singleton] at hn
    exact absurd (P.earlyFour (by decide : 1 ≤ 4) (by decide : 4 ≤ 4) hb
      (by simp [h1,hn]) h4) (by decide)
  have hr := P.spectral.pos
  have hs := mul_le_mul_of_nonneg_right P.small.le (pow_pos hr 4).le
  have hv : W.v k = W.v 4 := mem_singleton.mp (he ▸ W.v_in k hu)
  rcases (show k=6 ∨ k=7 by omega) with rfl|rfl
  · refine (W.lateRotate8 a c (W.v 6) (W.v 7)).1.trans ?_
    rw [hv]
    have h := W.dipLongLoops8 P.hz P.hy P.hy' P.hR (by decide : 1 ≤ 1) h4 hn (Or.inr rfl)
    norm_num at h
    linarith only [h,hs,pow_pos hr 5]
  refine (W.lateRotate8 a c (W.v 6) (W.v 7)).2.trans ?_
  rw [hv]
  linarith only [W.orderFive8 P.hz P.hy P.hy' P.hR h4 hn,hs,pow_pos hr 5]

set_option maxHeartbeats 1200000 in
theorem close : False := by
  obtain ⟨f,hf,_⟩ := P.layers
  have ha : f 1 ∈ W.suffix 3 := (mem_inter.mp
    (show f 1 ∈ W.N 1 ∩ W.suffix 3 by simp [hf 1 (by decide)])).2
  obtain ⟨v,_,_,_,h1,_⟩ := P.exactStart (hf 1 (by decide)) (hf 2 (by decide))
  have hc := hf 3 (by decide)
  rw [inter_eq_left.mpr P.inside] at hc
  let c := W.v 3
  let a := f 1
  have h3 : W.N 3 = {c} := by
    have he := W.v_in 3 (by decide)
    rw [hc,mem_singleton] at he
    unfold c
    rw [hc,he]
  have he : W.v 5 = c := by rw [← P.atFive]; exact P.F.he
  have h5 := P.lateSingle (by decide : 4 ≤ 5) (by decide)
  rw [he] at h5
  have hc5 : c ∈ W.N 5 := by simp [h5]
  have hc3 : c ∈ W.N 3 := by simp [h3]
  obtain ⟨q,hq,hu,hqa⟩ := P.futureFive ha
  have hq' : q ≠ 5 := by
    rintro rfl
    have hx : c ∈ W.N 1 := by rw [h1,← hqa]; exact hc5
    exact absurd (P.earlyFour (by decide : 1 ≤ 4) (by decide : 3 ≤ 4)
      (P.inside hc3) hx hc3) (by decide)
  have hn : a ∈ W.N q := by simp [hqa,a]
  have ho := P.lateSource h1 hq hn
  have hr := P.spectral.pos
  have hs := W.hs
  have hneg : W.col8 5 c < 0 := W.inN.mp hc5
  have hx : 0 < -W.col8 3 c := neg_pos.mpr (W.inN.mp hc3)
  have hch := (W.backwardCharge8 P.hz P.hy P.hR hc3 (hneg.trans
    (by positivity : 0 < W.s*(R/4)*(-W.col8 3 c)))).2 le_rfl
  have h2 := hch.1.le
  have h6 := P.lateSingle (by decide : 4 ≤ 6) (by decide)
  have h7 := P.lateSingle (by decide : 4 ≤ 7) (by decide)
  rcases (show q=6 ∨ q=7 ∨ q=8 by omega) with rfl|rfl|rfl
  · refine W.lateCost8 (by decide : 0 ≤ 2) h1 h3 h5 hn hr P.small.le
      (P.lateHigh (by decide) h5) ho h2 (by norm_num : (0:ℝ) ≤ 1) (by simp) ?_
    rw [mul_one,mul_comm]
    have hh : (W.A^2) c a*W.A a c ≤ (W.A^3) c c := by
      simpa only [pow_one] using W.orderProd8 2 1 c a c
    exact hh.trans (by linarith only [hch.2.2.1,mul_nonneg (sq_nonneg R) (W.ha c c)])
  · refine W.lateCost8 (by decide : 1 ≤ 2) h1 h3 h6 hn hr P.small.le
      (P.lateHigh (by decide) h6) ho h2 (W.ha (W.v 6) c) (W.orderEdge8 h5 _) ?_
    exact (W.lateRotateOne8 a c (W.v 6)).trans (by
      linarith only [W.orderEarly8 P.hz P.hy P.hy' P.hR hc3 hc5,
        mul_le_mul_of_nonneg_right P.small.le (pow_pos hr 3).le,pow_pos hr 4])
  exact W.lateCost8 (by decide : 2 ≤ 2) h1 h3 h7 hn hr P.small.le
    (P.lateHigh (by decide) h7) ho h2 (mul_nonneg (W.ha (W.v 7) (W.v 6)) (W.ha (W.v 6) c))
    (by rw [mul_assoc]; exact (W.orderEdge8 h6 _).trans (mul_le_mul_of_nonneg_left (W.orderEdge8 h5 _) (W.ha _ _))) (P.lateLast h1 hqa)
end NLA.Statements.MF15.Eight.ThreePlace8
