import MF15Proof.Feedback

/-! Trace a failed recovery back to a fresh predecessor with small loops. -/

namespace NLA.Statements.MF15
open Finset Matrix

lemma backwardSign8 (G : ℕ → ℝ) {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ m, 0 < dropTerm d (dropTerm c (dropTerm b G)) m →
      0 < dropTerm d (dropTerm c (dropTerm b G)) (m+1))
    {p q : ℕ} (hpq : p < q) (hp : G p < 0) (hp' : 0 < G (p+1))
    (hq : G q < 0) (hq' : 0 < G (q+1)) {n : ℕ} (hn : q+1 ≤ n) : 0 ≤ G n := by
  let H := dropTerm b G
  let J := dropTerm c H
  let U := dropTerm d J
  have step {F : ℕ → ℝ} {a : ℝ} (ha : 0 < a) {k : ℕ} (h : F k < 0) (h' : 0 < F (k+1)) :
      0 < dropTerm a F k := sub_pos.mpr ((mul_neg_of_pos_of_neg ha h).trans h')
  by_contra! h
  have h1 : 0 < H p := step hb hp hp'
  have h2 : 0 < H q := step hb hq hq'
  obtain ⟨r,hr,hrq,h3⟩ := neg_diff G hb.le hp'.le hpq hq
  obtain ⟨t,ht,_,h4⟩ := neg_diff G hb.le hq'.le hn h
  change H r < 0 at h3
  change H t < 0 at h4
  obtain ⟨x,_,hxr,hx⟩ := neg_diff H hc.le h1.le (by omega) h3
  obtain ⟨y,hy,hyq,hy'⟩ := neg_diff (fun k => -H k) hc.le (neg_nonneg.mpr h3.le)
    hrq.le (neg_neg_of_pos h2)
  obtain ⟨z,hz,_,hz'⟩ := neg_diff H hc.le h2.le (by omega) h4
  change J x < 0 at hx
  change J z < 0 at hz'
  have hyv : 0 < J y := by unfold J dropTerm; linarith only [hy']
  obtain ⟨u,_,huy,hu'⟩ := neg_diff (fun k => -J k) hd.le (neg_nonneg.mpr hx.le)
    (by omega) (neg_neg_of_pos hyv)
  obtain ⟨v,hv,_,hv'⟩ := neg_diff J hd.le hyv.le (by omega) hz'
  have hU : 0 < U u := by unfold U dropTerm; linarith only [hu']
  have inc (k : ℕ) (hk : u ≤ k) : 0 < U k := by
    induction k,hk using Nat.le_induction with
    | base => exact hU
    | succ k _ ih => exact hu k ih
  exact (inc v (by omega)).not_ge hv'.le

lemma backwardDrop8 (G : ℕ → ℝ) {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ m, 0 < dropTerm d (dropTerm c (dropTerm b G)) m →
      0 < dropTerm d (dropTerm c (dropTerm b G)) (m+1))
    {q : ℕ} (h : 2 ≤ q) (hq : G q < 0) (hq' : 0 < G (q+1)) (hn : G (q+2) < 0) :
    dropTerm c (dropTerm b G) (q-1) ≤ 0 ∨
    dropTerm d (dropTerm c (dropTerm b G)) (q-2) ≤ 0 := by
  let H := dropTerm b G
  let J := dropTerm c H
  have h1 : 0 < H q := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hq).trans hq')
  have h2 : H (q+1) < 0 := sub_neg.mpr (hn.trans (mul_pos hb hq'))
  have h3 : J q < 0 := sub_neg.mpr (h2.trans (mul_pos hc h1))
  by_contra! he
  have h4 : 0 < dropTerm d J (q-1) := by
    simpa only [show q-2+1=q-1 by omega] using hu (q-2) he.2
  change 0 < J (q-1+1) - d * J (q-1) at h4
  rw [show q-1+1=q by omega] at h4
  exact h3.not_ge ((mul_pos hd he.1).trans (sub_pos.mp h4)).le

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

lemma backwardFlags8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i j : Fin 6} {k : ℕ}
    (hk : lev S l s (k+1) i j < 0) (a : Fin 6) :
    let G := dropTerm (l a) (fun n => lev S l s n i j)
    0 < lev S l s k i j ∧ G k < 0 ∧ 0 < G (k+1) := by
  have hx : 0 < lev S l s k i j := pos_of_mul_pos_right
    (by linarith only [lev_pair hd hs k i j,hk,powers_nn ha k i j] : 0 < s*lev S l s k i j) hs.le
  refine ⟨hx,sub_neg.mpr (hk.trans (mul_pos (hl _) hx)),sub_pos.mpr ?_⟩
  linarith only [lev_pair hd hs (k+1) i j,mul_neg_of_pos_of_neg hs hk,
    powers_nn ha (k+1) i j,mul_neg_of_pos_of_neg (hl a) hk]

lemma backwardGrowth8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i j : Fin 6} {p q : ℕ} (hpq : p < q)
    (hp : lev S l s (p+1) i j < 0) (hq : lev S l s (q+1) i j < 0)
    {z a : Fin 6} (hz : ∀ i, l i ≤ l z) (haz : a ≠ z)
    {n : ℕ} (hn : q+1 ≤ n) :
    l a * lev S l s n i j ≤ lev S l s (n+1) i j := by
  let T := (univ.erase z).erase a
  have hc : T.card = 4 := by simp [T,card_erase_of_mem,haz]
  obtain ⟨b,c,d,e,hbc,hbd,_,hcd,_,_,ht⟩ := card_eq_four.mp hc
  have h (k) (hk : k ∈ T) : a ≠ k ∧ z ≠ k :=
    ⟨(mem_erase.mp hk).1.symm,(mem_erase.mp (mem_erase.mp hk).2).1.symm⟩
  have hb := h b (by rw [ht]; simp)
  have hc' := h c (by rw [ht]; simp)
  have hd' := h d (by rw [ht]; simp)
  have hu := diff4_step ha hd hl hs i j a b c d z hb.1 hc'.1 hd'.1 hbc hbd hcd
    haz.symm hb.2 hc'.2 hd'.2 hz
  have h1 := (backwardFlags8 ha hd hl hs hp a).2
  have h2 := (backwardFlags8 ha hd hl hs hq a).2
  exact sub_nonneg.mp (backwardSign8 _ (hl b) (hl c) (hl d) hu hpq h1.1 h1.2 h2.1 h2.2 hn)

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

theorem charge_coeff (S U E F b a x y : ℝ) (hu : 0 < U) (hs : U ≤ S) (he : 0 < E)
    (hF : 16*F ≤ U^3) (hf : 6*F ≤ U*E) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+U*x+E*a ≤ F*b) :
    6*a ≤ S*b ∧ 16*y+6*S^2*a ≤ S^3*b := by
  have hS := hu.trans_le hs
  have h₁ : 6*a ≤ U*b := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h,mul_le_mul_of_nonneg_right hf hb,hy,mul_nonneg hu.le hx]
  have h₂ : 6*a ≤ S*b := h₁.trans (mul_le_mul_of_nonneg_right hs hb)
  refine ⟨h₂,?_⟩
  have hh : S*y ≤ F*(S*b-6*a) := by
    linarith only [mul_le_mul_of_nonneg_left h hS.le,mul_le_mul_of_nonneg_right hf ha,
      mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg he.le ha),mul_nonneg hS.le (mul_nonneg hu.le hx)]
  apply le_of_mul_le_mul_left _ hS
  linarith only [hh,mul_le_mul_of_nonneg_right (hF.trans (pow_le_pow_left₀ hu.le hs 3))
    (sub_nonneg.mpr h₂)]

theorem charge_drop (r t u v b a x y : ℝ)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+(r+t+u)*x+(r*t+r*u+t*u)*a ≤ r*t*u*b ∨
      y+(r+t+u+v)*x+pairSum r t u v*a ≤ cubicSum r t u v*b) :
    6*a ≤ (r+t+u+v)*b ∧ 16*y+6*(r+t+u+v)^2*a ≤ (r+t+u+v)^3*b := by
  have tri (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      6*a*b*c ≤ a^2*(b+c)+b^2*(a+c)+c^2*(a+b) := by
    linarith only [mul_nonneg ha.le (sq_nonneg (b-c)),mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b))]
  rcases h with h|h
  · refine charge_coeff _ (r+t+u) _ _ _ _ _ _ (by positivity) (by linarith) (by positivity)
      ?_ ?_ hb ha hx hy h
    · have h1 : 4*(r*t) ≤ (r+t)^2 := by nlinarith [sq_nonneg (r-t)]
      have h2 : 4*((r+t)*u) ≤ (r+t+u)^2 := by nlinarith [sq_nonneg (r+t-u)]
      linarith only [mul_le_mul_of_nonneg_right h1 hu.le,
        mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ r+t),
        show 0 ≤ (r+t+u)^2*u by positivity]
    · linarith only [tri r t u hr ht hu,show 0 ≤ r*t*u by positivity]
  · refine charge_coeff _ _ _ _ _ _ _ _ (by positivity) le_rfl
      (by unfold pairSum; positivity) (sym_bounds _ _ _ _ hr ht hu hv).1 ?_ hb ha hx hy h
    unfold cubicSum pairSum
    linarith only [tri r t u hr ht hu,tri r t v hr ht hv,tri r u v hr hu hv,tri t u v ht hu hv]

theorem charge_local {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    6*f p ≤ R*f (p-1) ∧ 16*f (p+2)+6*R^2*f p ≤ R^3*f (p-1) := by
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
  let z := fun i' => S i i' * S⁻¹ i' j / (s+l i')
  have hf (m : ℕ) : f m = ∑ i' ∈ univ, z i' * l i'^m := by
    rw [show f m = _ from spec_apply S (fun k => l k^m/(s+l k)) i j]
    exact sum_congr rfl fun k _ => by unfold z; ring
  have ht := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  have hz := drop_pattern G (l b) (l c) (l d) (hl b) (hl c) (hl d)
    (by omega : 2 ≤ p) hq hpn hpp hqn hqp (by
      refine ⟨(((univ.erase a).erase b).erase c).erase d,
        (fun k => z k*(l k-l a)*(l k-l b)*(l k-l c)*(l k-l d)),fun k => Real.log (l k),?_,?_⟩
      · simp [card_erase_of_mem,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
      · intro m
        rw [show dropTerm (l d) (dropTerm (l c) (dropTerm (l b) G)) m = _ from ht m]
        refine sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_def_of_pos (hl k), Real.rpow_natCast])
  have hpos : -s*f (p+1) ≤ f (p+2) := by linarith only [pair (p+1),powers_nn ha (p+1) i j]
  have hnn (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ p) : 0 ≤ f m := by
    rcases eq_or_ne m p with e|e
    · rw [e]; exact hfp.le
    rw [← Nat.sub_add_cancel hm]
    exact no_third ha hd hl hs hnp hnq hq.ne _ (by omega) (by omega)
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 ≤ f (p+2) := by linarith only [hpos,mul_pos hs hx]
  refine charge_drop _ _ _ _ _ _ _ _ (hl a) (hl b) (hl c) (hl d)
    (hnn (p-1) (by omega) (by omega)) hfp.le hx.le hy ?_
  unfold G dropTerm at hz
  simp only [show p-2+1=p-1 by omega,show p-1+1=p by omega] at hz
  rcases hz with he|he
  · left
    linarith only [he]
  · right
    unfold cubicSum pairSum
    linarith only [he,mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hl a).le (hl b).le)
      (hl c).le) (hl d).le) (hnn (p-2) (by omega) (by omega))]

theorem chargedCube {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let R := l a+l b+l c+l d
    16*(A^3) i i+6*R^2*A i i ≤ R^3 ∧ A i i < 16/100*R := by
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  obtain ⟨h1,h3⟩ := charge_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  have hfp : 0 < lev S l s p i j := pos_of_mul_pos_right
    (by linarith only [lev_pair hd hs p i j,hnp,powers_nn ha p i j] :
      0 < s*lev S l s p i j) hs.le
  have hb : 0 < lev S l s (p-1) i j := pos_of_mul_pos_right ((show 0 < 6*lev S l s p i j by positivity).trans_le h1) hr.le
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have he := lev_pair hd hs (p-2) i j
  rw [show p-2+1=p-1 by omega] at he
  have hy : lev S l s (p-1) i j ≤ (A^(p-2)) i j := by
    linarith only [he,mul_nonneg hs.le hn]
  have hh := single_le_sum (s := univ) (f := fun k => (A^3) i k * (A^(p-2)) k j)
    (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 3+(p-2)=p+1 by omega] at hh

  intro _
  have hlp := lev_pair hd hs (p-1) i j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hlp
  have hz := single_le_sum (s:=univ) (f:=fun k => A i k*(A^(p-1)) k j)
    (fun _ _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at hz
  have hi : A i i*lev S l s (p-1) i j ≤ lev S l s p i j := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hz,congrArg (fun z => A i i*z) hlp,
      lev_pair hd hs p i j,hnp,mul_nonneg (ha i i) hfp.le]
  change 16*lev S l s (p+2) i j+6*R^2*lev S l s p i j ≤ R^3*lev S l s (p-1) i j at h3
  have hc : 16*(A^3) i i+6*R^2*A i i ≤ R^3 := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_left hy (powers_nn ha 3 i i),hh,h3,
      mul_le_mul_of_nonneg_left hi (sq_nonneg R),lev_pair hd hs (p+1) i j,
      mul_neg_of_pos_of_neg hs hnp]
  refine ⟨hc,?_⟩
  have hpw (n : ℕ) : (A i i)^n ≤ (A^n) i i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_apply]
      exact (mul_le_mul_of_nonneg_left ih (ha i i)).trans
        (single_le_sum (f:=fun k => A i k*(A^n) k i)
          (fun k _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ i))
  by_contra! hu
  change 16/100*R ≤ A i i at hu
  linarith only [hc,hpw 3,pow_le_pow_left₀ (by positivity : 0 ≤ 16/100*R) hu 3,
    mul_le_mul_of_nonneg_left hu (sq_nonneg R),pow_pos hr 3]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma backwardQuart8 {z y : Fin 6} (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧
      R = W.l a+W.l b+W.l c+W.l d ∧ R/4 ≤ W.l a := by
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,ha,ham⟩ := exists_max_image T W.l (card_pos.mp (by omega))
  obtain ⟨b,c,d,hbc,hbd,hcd,ht⟩ := card_eq_three.mp
    (show (T.erase a).card = 3 by rw [card_erase_of_mem ha,hc])
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hb := mem_erase.mp (show b ∈ T.erase a by rw [ht]; simp)
  have hc' := mem_erase.mp (show c ∈ T.erase a by rw [ht]; simp)
  have hd := mem_erase.mp (show d ∈ T.erase a by rw [ht]; simp)
  have he : R = W.l a+W.l b+W.l c+W.l d := by
    change R = ∑ i ∈ T, W.l i at hR
    rw [hR,← insert_erase ha,ht]
    simp [hb.1.symm,hc'.1.symm,hd.1.symm,hbc,hbd,hcd,add_assoc]
  exact ⟨a,b,c,d,hb.1.symm,hc'.1.symm,hd.1.symm,hbc,hbd,hcd,hn _ ha,hn _ hb.2,hn _ hc'.2,
    hn _ hd.2,he,by linarith! only [he,ham b hb.2,ham c hc'.2,ham d hd.2]⟩

lemma backwardFresh8 {z a : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (haz : a ≠ z)
    {r : Fin 6} {q L : ℕ} (hq : r ∈ W.N q)
    (hn : W.col8 (q+1+L) r < W.s*W.l a^L*(-W.col8 q r)) :
    ∀ k < q, r ∉ W.N k := by
  intro k hk h
  have hf (n : ℕ) : W.s*W.l a^n*(-W.col8 q r) ≤ W.col8 (q+1+n) r := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      unfold col8
      linarith! only [lev_pair W.hd W.hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
    | succ n ih =>
      have he : W.l a*W.col8 (q+1+n) r ≤ W.col8 (q+1+n+1) r :=
        backwardGrowth8 W.ha W.hd W.hl W.hs hk (W.inN.mp h) (W.inN.mp hq)
          hz haz (n:=q+1+n+1) (by omega)
      rw [pow_succ,← Nat.add_assoc]
      linarith! only [he,mul_le_mul_of_nonneg_left ih (W.hl a).le]
  exact hn.not_ge (hf L)

set_option maxHeartbeats 700000 in
lemma backwardLocal8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {r : Fin 6} {q : ℕ} (hq : r ∈ W.N q)
    (hn : W.col8 (q+2) r < W.s*(R/4)*(-W.col8 q r)) :
    (∀ k < q, r ∉ W.N k) ∧ (3 ≤ q →
      let f := fun k => lev W.S W.l W.s k r W.j
      6*f q ≤ R*f (q-1) ∧ 16*f (q+2)+6*R^2*f q ≤ R^3*f (q-1)) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hza,hzb,hzc,hzd,he,hmax⟩ := W.backwardQuart8 hy hR
  have hx : 0 < -W.col8 q r := neg_pos.mpr (W.inN.mp hq)
  have hev := hn.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax W.hs.le) hx.le)
  have fresh := W.backwardFresh8 hz hza.symm (L:=1) hq (by rw [pow_one]; exact hev)
  refine ⟨fresh,fun h => ?_⟩
  let f := fun k => lev W.S W.l W.s k r W.j
  let G := dropTerm (W.l a) f
  obtain ⟨hp,h1,h2⟩ := backwardFlags8 W.ha W.hd W.hl W.hs (W.inN.mp hq) a
  have hy' : W.s*(-W.col8 q r) ≤ f (q+2) := by
    unfold col8 f
    linarith! only [lev_pair W.hd W.hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h3 : G (q+2) < 0 := by
    apply sub_neg.mpr
    change W.col8 (q+2) r < W.l a*f (q+2)
    linarith! only [hev,mul_le_mul_of_nonneg_left hy' (W.hl a).le]
  have hu := diff4_step W.ha W.hd W.hl W.hs r W.j a b c d z hab hac had hbc hbd hcd
    hza hzb hzc hzd hz
  have hz' := backwardDrop8 G (W.hl b) (W.hl c) (W.hl d) hu (by omega : 2 ≤ q) h1 h2 h3
  have hnn (m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ q) : 0 ≤ f m := by
    have ht : 0 ≤ f (m-1+1) := le_of_not_gt fun hneg => fresh (m-1) (by omega) (W.inN.mpr hneg)
    rwa [Nat.sub_add_cancel hm] at ht
  rw [he]
  refine charge_drop _ _ _ _ _ _ _ _ (W.hl a) (W.hl b) (W.hl c) (W.hl d)
    (hnn (q-1) (by omega) (by omega)) hp.le hx.le ((mul_pos W.hs hx).le.trans hy') ?_
  unfold G dropTerm at hz'
  simp only [show q-2+1=q-1 by omega,show q-1+1=q by omega] at hz'
  rcases hz' with hh|hh
  · left
    linarith! only [hh]
  · right
    unfold cubicSum pairSum
    linarith! only [hh,mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (W.hl a).le (W.hl b).le)
      (W.hl c).le) (W.hl d).le) (hnn (q-2) (by omega) (by omega))]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem backwardLoops8 {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hs : 0 < s) (i j : Fin 6) {p : ℕ} (hp : 3 ≤ p)
    (hnp : lev S l s (p+1) i j < 0) (hn : 0 ≤ lev S l s (p-2) i j)
    {R : ℝ} (hr : 0 < R)
    (h1 : 6*lev S l s p i j ≤ R*lev S l s (p-1) i j)
    (h3 : 16*lev S l s (p+2) i j + 6*R^2*lev S l s p i j ≤ R^3*lev S l s (p-1) i j) :
    6*(A^2) i i < s*R ∧ 16*s*(A^2) i i ≤ R^3 ∧
    16*(A^3) i i+6*R^2*A i i ≤ R^3 ∧ A i i < 16/100*R := by
  have hfp : 0 < lev S l s p i j := pos_of_mul_pos_right
    (by linarith only [lev_pair hd hs p i j,hnp,powers_nn ha p i j] :
      0 < s*lev S l s p i j) hs.le
  have hb : 0 < lev S l s (p-1) i j := pos_of_mul_pos_right ((show 0 < 6*lev S l s p i j by positivity).trans_le h1) hr.le
  have he := lev_pair hd hs (p-2) i j
  rw [show p-2+1=p-1 by omega] at he
  have hy : lev S l s (p-1) i j ≤ (A^(p-2)) i j := by
    linarith only [he,mul_nonneg hs.le hn]
  have hh := single_le_sum (s := univ) (f := fun k => (A^3) i k * (A^(p-2)) k j)
    (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 3+(p-2)=p+1 by omega] at hh

  have hlp := lev_pair hd hs (p-1) i j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hlp
  have hz := single_le_sum (s:=univ) (f:=fun k => A i k*(A^(p-1)) k j)
    (fun _ _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at hz
  have hi : A i i*lev S l s (p-1) i j ≤ lev S l s p i j := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hz,congrArg (fun z => A i i*z) hlp,
      lev_pair hd hs p i j,hnp,mul_nonneg (ha i i) hfp.le]
  change 16*lev S l s (p+2) i j+6*R^2*lev S l s p i j ≤ R^3*lev S l s (p-1) i j at h3
  have hsq (k : ℕ) : (A^2) i i*(A^k) i j ≤ (A^(2+k)) i j := by
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun t => (A^2) i t*(A^k) t j)
      (fun t _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hs1 := hsq (p-2)
  have hs2 := hsq (p-1)
  rw [show 2+(p-2)=p by omega] at hs1
  rw [show 2+(p-1)=p+1 by omega] at hs2
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hy (powers_nn ha 2 i i),hs1,
      mul_le_mul_of_nonneg_left h1 hs.le,lev_pair hd hs p i j,hnp]
  · apply le_of_mul_le_mul_right _ hb
    have hy2 : s*lev S l s (p-1) i j ≤ (A^(p-1)) i j := by linarith only [hlp,hfp]
    linarith only [mul_le_mul_of_nonneg_left hy2 (powers_nn ha 2 i i),hs2,
      mul_nonneg (sq_nonneg R) hfp.le,h3,lev_pair hd hs (p+1) i j,mul_neg_of_pos_of_neg hs hnp]
  have hc : 16*(A^3) i i+6*R^2*A i i ≤ R^3 := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_left hy (powers_nn ha 3 i i),hh,h3,
      mul_le_mul_of_nonneg_left hi (sq_nonneg R),lev_pair hd hs (p+1) i j,
      mul_neg_of_pos_of_neg hs hnp]
  refine ⟨hc,?_⟩
  have hpw (n : ℕ) : (A i i)^n ≤ (A^n) i i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_apply]
      exact (mul_le_mul_of_nonneg_left ih (ha i i)).trans
        (single_le_sum (f:=fun k => A i k*(A^n) k i)
          (fun k _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ i))
  by_contra! hu
  change 16/100*R ≤ A i i at hu
  linarith only [hc,hpw 3,pow_le_pow_left₀ (by positivity : 0 ≤ 16/100*R) hu 3,
    mul_le_mul_of_nonneg_left hu (sq_nonneg R),pow_pos hr 3]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma backwardWeight8 {q d L : ℕ} (hd : d ≤ L) {i : Fin 6}
    (hm : W.N (q+d) = {i}) {e : ℝ} (he : 0 ≤ e)
    (hr : W.col8 (q+d+L) i < e*(-W.col8 (q+d) i)) :
    ∃ r ∈ W.N q, 0 < (W.A^d) i r ∧
      W.col8 (q+L) r < ((W.A^L) i i + e)*(-W.col8 q r) := by
  let γ := (W.A^L) i i + e
  have hg : 0 ≤ γ := add_nonneg (powers_nn W.ha _ _ _) he
  by_contra! hh
  have h (r : Fin 6) :
      0 ≤ (W.A^d) i r * (W.col8 (q+L) r + γ * W.col8 q r -
        (W.A^(L-d)) r i * W.col8 (q+d) i) := by
    rcases (powers_nn W.ha d i r).eq_or_lt with hz|hz
    · rw [← hz, zero_mul]
    apply mul_nonneg hz.le
    by_cases hn : r ∈ W.N q
    · have hi : i ∈ W.N (q+d) := by rw [hm]; simp
      have hx := mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha (L-d) r i) (W.inN.mp hi).le
      have hy : γ*(-W.col8 q r) ≤ W.col8 (q+L) r := hh r hn hz
      unfold col8 at hy ⊢
      linarith only [hx,hy]
    have hv : 0 ≤ W.col8 q r := le_of_not_gt fun h => hn (W.inN.mpr h)
    have hret : (∑ j ∈ ({i} : Finset (Fin 6)), (W.A^(L-d)) r j * W.col8 (q+d) j) ≤
        ∑ j, (W.A^(L-d)) r j * W.col8 (q+d) j := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => hj ?_)
      rw [← hm]
      exact W.inN.mpr h
    rw [sum_singleton,W.mixSum,show q+d+(L-d)=q+L by omega] at hret
    exact sub_nonneg.mpr (hret.trans (le_add_of_nonneg_right (mul_nonneg hg hv)))
  have ht := sum_nonneg (s:=univ) fun r _ => h r
  simp only [mul_sub,mul_add,← mul_assoc] at ht
  rw [sum_sub_distrib,sum_add_distrib,W.mixSum,← sum_mul,← Matrix.mul_apply,← pow_add,
    Nat.add_sub_of_le hd,show q+L+d=q+d+L by omega] at ht
  have heq : ∑ r, (W.A^d) i r * γ * W.col8 q r = γ * W.col8 (q+d) i := by
    conv => rhs; rw [← W.mixSum q d i,mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [heq] at ht
  unfold γ at ht
  linarith only [hr,ht]

lemma backwardCost8 {R ρ : ℝ} (h : W.Spectral R ρ) {p t : ℕ} (hp : 4 ≤ p) (ht : p < t)
    {i : Fin 6} (hi : i ∈ W.N p) (hit : i ∈ W.N t) :
    6*(W.A^2) i i*(R+2*W.s) < W.s*R^2 := by
  let f := fun k => lev W.S W.l W.s k i W.j
  have hr := h.pos
  have hs := W.hs
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
  have hn : f (p+1) < 0 := W.inN.mp hi
  have hn' := W.inN.mp hit
  have h1 : 6*f p ≤ R*f (p-1) := by
    rw [he]
    exact (charge_local W.ha W.hd W.hl hs i W.j (by omega : 3 ≤ p) ht hn hn'
      a b c d hab hac had hbc hbd hcd).1
  have hy : (W.A^p) i W.j < W.s*f p := by
    have hh : f (p+1)+W.s*f p = (W.A^p) i W.j := lev_pair W.hd hs p i W.j
    linarith only [hh,hn]
  have hx := pos_of_mul_pos_right ((powers_nn W.ha _ _ _).trans_lt hy) hs.le
  have hb := pos_of_mul_pos_right ((show 0 < 6*f p by positivity).trans_le h1) hr.le
  obtain ⟨u,v,huv,hu⟩ := h.duo
  have hpr : f (p-2+1) ≤ (W.l u+W.l v)*f (p-2) :=
    pre_ratio W.ha W.hd W.hl hs (by omega : 3 ≤ p) ht hn hn' u v huv (by omega) (by omega)
  have heq : f (p-2+1)+W.s*f (p-2) = (W.A^(p-2)) i W.j := lev_pair W.hd hs (p-2) i W.j
  rw [show p-2+1=p-1 by omega] at hpr heq
  have hn2 := pos_of_mul_pos_right (hb.trans_le hpr) (add_pos (W.hl u) (W.hl v)).le
  have hg : (R+2*W.s)*f (p-1) ≤ R*(W.A^(p-2)) i W.j := by
    linarith only [mul_le_mul_of_nonneg_left (hpr.trans (mul_le_mul_of_nonneg_right hu hn2.le)) hs.le,
      congrArg (fun z => R*z) heq]
  have hw := single_le_sum (f:=fun r => (W.A^2) i r*(W.A^(p-2)) r W.j)
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 2+(p-2)=p by omega] at hw
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith only [mul_le_mul_of_nonneg_left hg (powers_nn W.ha 2 i i),
    mul_lt_mul_of_pos_left (hw.trans_lt hy) hr,mul_le_mul_of_nonneg_left h1 (mul_pos hr hs).le]

def BackwardCharge8 (R : ℝ) (q : ℕ) (r : Fin 6) : Prop :=
  (∀ k < q, r ∉ W.N k) ∧ (3 ≤ q →
    6*(W.A^2) r r < W.s*R ∧ 16*W.s*(W.A^2) r r ≤ R^3 ∧
    16*(W.A^3) r r+6*R^2*W.A r r ≤ R^3 ∧ W.A r r < 16/100*R)

lemma backwardCharge8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {r : Fin 6} {q : ℕ} (hq : r ∈ W.N q)
    (hn : W.col8 (q+2) r < W.s*(R/4)*(-W.col8 q r)) :
    W.BackwardCharge8 R q r := by
  obtain ⟨h1,h2⟩ := W.backwardLocal8 hz hy hR hq hn
  refine ⟨h1,fun h => ?_⟩
  have hr : 0 < R := by
    obtain ⟨a,b,c,d,_,_,_,_,_,_,_,_,_,_,he,_⟩ := W.backwardQuart8 hy hR
    rw [he]
    exact add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _)
  have ht : 0 ≤ lev W.S W.l W.s (q-3+1) r W.j :=
    le_of_not_gt fun hneg => h1 (q-3) (by omega) (W.inN.mpr hneg)
  rw [show q-3+1=q-2 by omega] at ht
  exact backwardLoops8 W.ha W.hd W.hs r W.j h (W.inN.mp hq) ht hr (h2 h).1 (h2 h).2

lemma backwardReturn8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {p q d : ℕ} (hp : 3 ≤ p) (hd : d ≤ 2) (he : q+d=p) {i : Fin 6}
    (hi : W.N p = {i}) (hit : i ∈ W.N (p+2)) :
    6*(W.A^2) i i < W.s*R ∧
    ∃ r ∈ W.N q, 0 < (W.A^d) i r ∧ W.col8 (q+2) r < (W.A^2) i i*(-W.col8 q r) ∧
      W.BackwardCharge8 R q r := by
  subst p
  have hni : i ∈ W.N (q+d) := by rw [hi]; simp
  have hneg : W.col8 (q+d+2) i < 0 := W.inN.mp hit
  have hr : 0 < R := by
    obtain ⟨a,b,c,d,_,_,_,_,_,_,_,_,_,_,he,_⟩ := W.backwardQuart8 hy hR
    rw [he]
    exact add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _)
  have hx : 0 < -W.col8 (q+d) i := neg_pos.mpr (W.inN.mp hni)
  have hs := W.hs
  have hc := ((W.backwardCharge8 hz hy hR hni (hneg.trans (by positivity))).2 hp).1
  obtain ⟨r,hr',hw,hb⟩ := W.backwardWeight8 hd hi (e:=0) le_rfl (L:=2) (by rwa [zero_mul])
  rw [add_zero] at hb
  have hg : (W.A^2) i i ≤ W.s*(R/4) := by linarith only [hc,mul_pos hs hr]
  exact ⟨hc,r,hr',hw,hb,W.backwardCharge8 hz hy hR hr' (hb.trans_le
    (mul_le_mul_of_nonneg_right hg (neg_nonneg.mpr (W.inN.mp hr').le)))⟩

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma backwardSecond8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {a b c d z : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) :
    let H := dropTerm (W.l b) (dropTerm (W.l a) (fun m => lev W.S W.l W.s m r W.j))
    ∀ n, q ≤ n → 0 < H n := by
  let G := dropTerm (W.l a) (fun m => lev W.S W.l W.s m r W.j)
  let H := dropTerm (W.l b) G
  let J := dropTerm (W.l c) H
  let U := dropTerm (W.l d) J
  have hu (m : ℕ) : 0 < U m → 0 < U (m+1) :=
    diff4_step W.ha W.hd W.hl W.hs r W.j a b c d z hab hac had hbc hbd hcd hza hzb hzc hzd hz m
  have hb := W.hl b
  have hc := W.hl c
  have hd := W.hl d
  obtain ⟨_,hk1,hk2⟩ := backwardFlags8 W.ha W.hd W.hl W.hs (W.inN.mp h1) a
  obtain ⟨_,hq1,hq2⟩ := backwardFlags8 W.ha W.hd W.hl W.hs (W.inN.mp h2) a
  have hkp : 0 < H k := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hk1).trans hk2)
  have hqp : 0 < H q := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hq1).trans hq2)
  obtain ⟨t,ht,htq,htn⟩ := neg_diff G hb.le hk2.le hk hq1
  change H t < 0 at htn
  obtain ⟨u,_,hut,hun⟩ := neg_diff H hc.le hkp.le (by omega) htn
  obtain ⟨v,hvt,hvq,hvp⟩ := pos_drop H hc.le htn.le htq.le hqp
  obtain ⟨w,_,hwv,hwp⟩ := pos_drop J hd.le hun.le (by omega) hvp
  have hU (i : ℕ) (hi : w ≤ i) : 0 < U i := by
    induction i,hi using Nat.le_induction with
    | base => exact hwp
    | succ i _ ih => exact hu i ih
  have hJ (i : ℕ) (hi : v ≤ i) : 0 < J i := by
    induction i,hi using Nat.le_induction with
    | base => exact hvp
    | succ i hi ih => exact (mul_pos hd ih).trans (sub_pos.mp (hU i (by omega)))
  intro _ n hn
  change 0 < H n
  induction n,hn using Nat.le_induction with
  | base => exact hqp
  | succ i hi ih => exact (mul_pos hc ih).trans (sub_pos.mp (hJ i (by omega)))

lemma backwardPair8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {a b c d z : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (hr : 0 < R) (hsum : R/2 ≤ W.l a+W.l b) :
    W.s*(R/2)*(-W.col8 q r) ≤ W.col8 (q+2) r ∧
    W.s*(3*R^2/16)*(-W.col8 q r) ≤ W.col8 (q+3) r := by
  let X := -W.col8 q r
  let M := W.l a+W.l b
  let B := W.l a*W.l b
  have hs := W.hs
  have hx : 0 < X := neg_pos.mpr (W.inN.mp h2)
  have hm : 0 < M := add_pos (W.hl a) (W.hl b)
  have hb : 0 < B := mul_pos (W.hl _) (W.hl _)
  have h := W.backwardSecond8 hk h1 h2 hz hab hac had hbc hbd hcd hza hzb hzc hzd
  have h3 : W.s*X ≤ W.col8 (q+1) r := by
    unfold X col8
    linarith only [lev_pair W.hd hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h4 : M*W.col8 (q+1) r+B*X ≤ W.col8 (q+2) r := by
    have he := h (q+1) (by omega)
    unfold dropTerm at he
    unfold M B X col8
    linarith! only [he]
  have h5 : M*W.col8 (q+2) r-B*W.col8 (q+1) r ≤ W.col8 (q+3) r := by
    have he := h (q+2) (by omega)
    unfold dropTerm at he
    unfold M B col8
    linarith! only [he]
  have hl : 3*R^2/16 ≤ M^2-B := by
    unfold M B
    linarith only [sq_nonneg (W.l a-W.l b),pow_le_pow_left₀ (by positivity) hsum 2]
  change R/2 ≤ M at hsum
  change W.s*(R/2)*X ≤ _ ∧ W.s*(3*R^2/16)*X ≤ _
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hsum (mul_pos hs hx).le,
      mul_le_mul_of_nonneg_left h3 hm.le,h4,mul_pos hb hx]
  · linarith only [mul_le_mul_of_nonneg_left h4 hm.le,h5,mul_pos hm (mul_pos hb hx),
      mul_le_mul_of_nonneg_right hl (mul_pos hs hx).le,
      mul_le_mul_of_nonneg_left h3 ((by positivity : 0 ≤ 3*R^2/16).trans hl)]
end NLA.Statements.MF15.Eight
