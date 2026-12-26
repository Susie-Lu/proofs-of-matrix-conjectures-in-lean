import MF15Proof.HigherDifferences

/-! Compare excursion sums with the fifth moment at a repeated row. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 2200000 in
lemma quintEntry8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} (h3 : x ∈ W.N 3) {q : ℕ} (hq : 6 ≤ q) (hq' : q ≤ 8) (h5n : x ∈ W.N q) :
    let A := R+W.l y
    let D := R^4/256+W.l y*(R^3/16)
    (q=6 → 3*A*W.col8 4 x ≤ 5*D*W.col8 1 x) ∧
    (7 ≤ q → W.col8 5 x ≤ 2*D*W.col8 1 x ∧ A*W.col8 4 x ≤ 3*D*W.col8 1 x) ∧
    (q=8 → 3*W.col8 6 x ≤ 2*A*W.col8 5 x) := by
  intro A D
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
    (hn _ ha) (hn _ hb) (hn _ hc') (hn _ hd) hz y he
  have hf (k : ℕ) (hk : k < 6) (he : 3 ≠ k) : 0 ≤ W.col8 k x :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp h5n) (by omega) k he (by omega)
  let f := fun n => W.col8 n x
  let B := W.l a*W.l b+W.l a*W.l c+W.l a*W.l d+W.l b*W.l c+W.l b*W.l d+W.l c*W.l d+W.l y*R
  let C := W.l a*W.l b*W.l c+W.l a*W.l b*W.l d+W.l a*W.l c*W.l d+W.l b*W.l c*W.l d+
    W.l y*(W.l a*W.l b+W.l a*W.l c+W.l a*W.l d+W.l b*W.l c+W.l b*W.l d+W.l c*W.l d)
  let D' := W.l a*W.l b*W.l c*W.l d+W.l y*(W.l a*W.l b*W.l c+W.l a*W.l b*W.l d+
    W.l a*W.l c*W.l d+W.l b*W.l c*W.l d)
  let E := W.l y*(W.l a*W.l b*W.l c*W.l d)
  have hstep (n : ℕ) : 0 ≤ f (n+5)-A*f (n+4)+B*f (n+3)-C*f (n+2)+D'*f (n+1)-E*f n :=
    returnExpand8 (f:=f) heq n (h5 n)
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  have hla := W.hl a
  have hlb := W.hl b
  have hlc := W.hl c
  have hld := W.hl d
  have hly := W.hl y
  have hA : 0 < A := add_pos hr hly
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D' := by unfold D'; positivity
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨hb1,hb2,hb3,hb4,hb5,hb6⟩ := quintBounds8 hla hlb hlc hld hly
  obtain ⟨hv,hz8,hv7,hz7⟩ := quintSigns8 hla hlb hlc hld hly
  have hb0 := (returnCoeff8 hla hlb hlc hld hly).1
  have hb7 := quintMoment8 (by positivity) hb1 hb2 hb3
  have hp : (f 6 < 0 → 3*A*f 4 ≤ 5*D'*f 1) ∧
      (f 7 < 0 ∨ f 8 < 0 → f 5 ≤ 2*D'*f 1 ∧ A*f 4 ≤ 3*D'*f 1) ∧
      (f 8 < 0 → 3*f 6 ≤ 2*A*f 5) := by
    refine quintSteps8 hA hB hC hD hE (hf 0 (by decide) (by decide))
      (hf 1 (by decide) (by decide)) (hf 2 (by decide) (by decide)) (W.inN.mp h3)
      (hf 4 (by decide) (by decide)) (hf 5 (by decide) (by decide))
      (hstep 0) (hstep 1) (hstep 2) (hstep 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [A,B,C,D',E]; try rw [heq]
    all_goals assumption
  have hd0 : D' ≤ D := by
    obtain ⟨hF,hG⟩ := sym_bounds _ _ _ _ hla hlb hlc hld
    unfold D D'
    rw [heq]
    unfold cubicSum at hF
    exact add_le_add (by linarith only [hG]) (mul_le_mul_of_nonneg_left (by linarith only [hF]) hly.le)
  have hh := mul_le_mul_of_nonneg_right hd0 (hf 1 (by decide) (by decide))
  change D'*f 1 ≤ D*f 1 at hh
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact (hp.1 (W.inN.mp h5n)).trans (by linarith only [hh])
  · intro hq7
    have hn : f 7 < 0 ∨ f 8 < 0 := by
      rcases (show q=7 ∨ q=8 by omega) with rfl|rfl
      · exact .inl (W.inN.mp h5n)
      exact .inr (W.inN.mp h5n)
    have hw := hp.2.1 hn
    exact ⟨hw.1.trans (by linarith only [hh]),hw.2.trans (by linarith only [hh])⟩
  rintro rfl
  exact hp.2.2 (W.inN.mp h5n)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
lemma excursionLoop8 {i : Fin 6} (k : ℕ) :
    (W.A^k) i i*(W.A^1) i W.j ≤ W.col8 (k+1) i + W.s*W.col8 k i := by
  have he := single_le_sum (s:=univ) (f:=fun t => (W.A^k) i t*(W.A^1) t W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add] at he
  exact he.trans_eq (lev_pair W.hd W.hs (k+1) i W.j).symm

set_option maxHeartbeats 950000 in
lemma excursionUpper8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {i : Fin 6} (h3 : i ∈ W.N 3) {k : ℕ} (hk : k ≤ 2) (hq : i ∈ W.N (6+k))
    {g D : ℝ}
    (hbound : let A := R+W.l y
              let d := R^4/256+W.l y*(R^3/16)
              5*d ≤ 3*A*g ∧ (2*A+3*W.s)*d ≤ A*D*g ∧ (4*A+6*W.s)*d ≤ 3*D^2*g) :
    (W.A^(3+k)) i i ≤ D^k*g := by
  let A := R+W.l y
  let d := R^4/256+W.l y*(R^3/16)
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hY : 0 < (W.A^1) i W.j := (W.weightedEarly le_rfl (by omega : 3 < 6+k) h3 hq h).1
  have h0 : 0 ≤ W.col8 0 i :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp hq) (by omega) 0 (by decide) (by omega)
  have hy1 : W.col8 1 i ≤ (W.A^1) i W.j := by
    unfold col8 at *
    linarith only [lev_pair W.hd W.hs 1 i W.j,mul_nonneg W.hs.le h0]
  have hA : 0 < A := add_pos h.pos (W.hl y)
  have hd : 0 < d := by
    have hr := h.pos
    have hs := W.hl y
    unfold d; positivity
  have hs := W.hs
  have he := W.quintEntry8 hz hy hy' hR h3 (by omega : 6 ≤ 6+k) (by omega) hq
  change (6+k=6 → 3*A*W.col8 4 i ≤ 5*d*W.col8 1 i) ∧
    (7 ≤ 6+k → W.col8 5 i ≤ 2*d*W.col8 1 i ∧ A*W.col8 4 i ≤ 3*d*W.col8 1 i) ∧
    (6+k=8 → 3*W.col8 6 i ≤ 2*A*W.col8 5 i) at he
  change 5*d ≤ 3*A*g ∧ (2*A+3*W.s)*d ≤ A*D*g ∧ (4*A+6*W.s)*d ≤ 3*D^2*g at hbound
  apply le_of_mul_le_mul_right _ hY
  have hu := mul_le_mul_of_nonneg_left hy1 hd.le
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · rw [pow_zero D,one_mul]
    have hm := W.excursionLoop8 (i:=i) 3
    change (W.A^3) i i*(W.A^1) i W.j ≤ W.col8 4 i + W.s*W.col8 3 i at hm
    have hn : W.col8 3 i < 0 := W.inN.mp h3
    apply le_of_mul_le_mul_left _ hA
    linarith only [he.1 rfl,hu,mul_le_mul_of_nonneg_right hbound.1 hY.le,
      mul_le_mul_of_nonneg_left (hm.trans (le_of_lt (add_lt_of_neg_right _
        (mul_neg_of_pos_of_neg hs hn)))) hA.le]
  · rw [pow_one D]
    have hm := W.excursionLoop8 (i:=i) 4
    obtain ⟨h5,h4⟩ := he.2.1 (by decide)
    apply le_of_mul_le_mul_left _ hA
    linarith only [mul_le_mul_of_nonneg_left hm hA.le,
      mul_le_mul_of_nonneg_left h5 hA.le,mul_le_mul_of_nonneg_left h4 hs.le,
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*A+3*W.s),
      mul_le_mul_of_nonneg_right hbound.2.1 hY.le]
  have hm := W.excursionLoop8 (i:=i) 5
  linarith only [hm,he.2.2 rfl,
    mul_le_mul_of_nonneg_left (he.2.1 (by decide)).1 (by positivity : 0 ≤ 2*A+3*W.s),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*A+6*W.s),
    mul_le_mul_of_nonneg_right hbound.2.2 hY.le]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
set_option maxHeartbeats 3800000 in
lemma excursionBox08 {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let R := u+v
    let s := 0.06*u+0.24*v
    let σ := x+R/4
    let A := R+σ
    let D := σ+R-1.5*s
    let d := R^4/256+σ*(R^3/16)
    let g := s*(D^2*(A-s)-(D-s)*R*(σ+0.41*R))
    5*d*(A-s) ≤ 3*A*g ∧ (2*A+3*s)*d*(A-s) ≤ A*D*g ∧
    (4*A+6*s)*d*(A-s) ≤ 3*D^2*g := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals rw [← sub_nonneg]; ring_nf; positivity

set_option maxHeartbeats 3800000 in
lemma excursionBox18 {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let R := u+v
    let s := 0.24*u+0.52*v
    let σ := x+R/4
    let A := R+σ
    let D := σ+0.64*R
    let d := R^4/256+σ*(R^3/16)
    let g := s*(D^2*(A-s)-(D-s)*R*(σ+0.41*R))
    5*d*(A-s) ≤ 3*A*g ∧ (2*A+3*s)*d*(A-s) ≤ A*D*g ∧
    (4*A+6*s)*d*(A-s) ≤ 3*D^2*g := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals rw [← sub_nonneg]; ring_nf; positivity

set_option maxHeartbeats 1400000 in
lemma excursionBand8 {R s σ F : ℝ} (hr : 0 < R) (hy : R/4 ≤ σ)
    (hs : 0.06*R ≤ s) (ht : s ≤ 0.52*R) (hf : (R+σ-s)*F ≤ s*R*(σ+0.41*R)) :
    let D := max (σ+0.64*R) (σ+R-1.5*s)
    let A := R+σ
    let d := R^4/256+σ*(R^3/16)
    let g := s*D^2-(D-s)*F
    5*d ≤ 3*A*g ∧ (2*A+3*s)*d ≤ A*D*g ∧ (4*A+6*s)*d ≤ 3*D^2*g := by
  intro D A d g
  let G := s*(D^2*(A-s)-(D-s)*R*(σ+0.41*R))
  have hA : 0 < A := by unfold A; linarith
  have hD : 0 < D := by linarith [show σ+0.64*R ≤ D from le_max_left ..]
  have hp : 0 < A-s := by unfold A; linarith
  have hd : 0 ≤ D-s := by linarith [show σ+0.64*R ≤ D from le_max_left ..]
  have hg : G ≤ g*(A-s) := by
    unfold G g A
    linarith only [mul_le_mul_of_nonneg_left hf hd]
  suffices 5*d*(A-s) ≤ 3*A*G ∧ (2*A+3*s)*d*(A-s) ≤ A*D*G ∧
      (4*A+6*s)*d*(A-s) ≤ 3*D^2*G by
    obtain ⟨h1,h2,h3⟩ := this
    refine ⟨?_,?_,?_⟩
    all_goals apply le_of_mul_le_mul_right _ hp; rw [mul_assoc _ g]
    · exact h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    · exact h2.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    exact h3.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  dsimp only [G,d,A,D]
  rcases le_total s (0.24*R) with h|h
  · let u := (0.24*R-s)/0.18
    let v := (s-0.06*R)/0.18
    let x := σ-R/4
    have hu : 0 ≤ u := by unfold u; exact div_nonneg (by linarith) (by norm_num)
    have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by norm_num)
    have hx : 0 ≤ x := by unfold x; linarith
    have he := excursionBox08 hx hu hv
    dsimp only at he
    rw [show u+v=R by unfold u v; ring,show x+R/4=σ by unfold x; ring,
      show 0.06*u+0.24*v=s by unfold u v; ring] at he
    rw [max_eq_right (by linarith)]
    exact he
  · let u := (0.52*R-s)/0.28
    let v := (s-0.24*R)/0.28
    let x := σ-R/4
    have hu : 0 ≤ u := by unfold u; exact div_nonneg (by linarith) (by norm_num)
    have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by norm_num)
    have hx : 0 ≤ x := by unfold x; linarith
    have he := excursionBox18 hx hu hv
    dsimp only at he
    rw [show u+v=R by unfold u v; ring,show x+R/4=σ by unfold x; ring,
      show 0.24*u+0.52*v=s by unfold u v; ring] at he
    rw [max_eq_left (by linarith)]
    exact he
end NLA.Statements.MF15

namespace NLA.Statements.MF15
lemma returnBand8 {R s D a b : ℝ} (hr : 0 < R) (hs : 0 < s)
    (ha : a*R ≤ s) (hb : b*R ≤ D) (hb' : 0 ≤ b)
    (h2 : 1/16 ≤ a*b^2)
    (h3 : 0.08*(1+a) ≤ a*b^3) (h3' : 0.08 ≤ b^3)
    (h4 : 0.08*(1+a) ≤ a*b^4) (h4' : 0.08 ≤ b^4) :
    R^3/16 ≤ s*D^2 ∧ 0.08*(R+s)*R^3 ≤ s*D^3 ∧ 0.08*(R+s)*R^4 ≤ s*D^4 := by
  have h (k : ℕ) := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hb' hr.le) hb k) hs.le
  refine ⟨?_,?_,?_⟩
  · linarith only [h 2,mul_le_mul_of_nonneg_right h2 (pow_nonneg hr.le 3),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (b*R))]
  · have ht := mul_le_mul_of_nonneg_right h3' (sub_nonneg.mpr ha)
    linarith only [h 3,mul_le_mul_of_nonneg_right h3 (pow_nonneg hr.le 4),
      mul_le_mul_of_nonneg_right ht (pow_nonneg hr.le 3)]
  have ht := mul_le_mul_of_nonneg_right h4' (sub_nonneg.mpr ha)
  linarith only [h 4,mul_le_mul_of_nonneg_right h4 (pow_nonneg hr.le 5),
    mul_le_mul_of_nonneg_right ht (pow_nonneg hr.le 4)]

lemma returnWindow8 {R s D : ℝ} (hr : 0 < R) (hs : 0 < s)
    (ha : 0.06*R ≤ s) (hb : 0.89*R ≤ D) (hc : 1.25*R-1.5*s ≤ D) :
    R^3/16 ≤ s*D^2 ∧ 0.08*(R+s)*R^3 ≤ s*D^3 ∧ 0.08*(R+s)*R^4 ≤ s*D^4 := by
  rcases le_total s (0.075*R) with h|h
  · apply returnBand8 hr hs ha (show 1.137*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.1*R) with i|i
  · apply returnBand8 hr hs h (show 1.1*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.15*R) with j|j
  · apply returnBand8 hr hs i (show 1.025*R ≤ D by linarith) <;> norm_num
  rcases le_total s (0.2*R) with k|k
  · apply returnBand8 hr hs j (show 0.95*R ≤ D by linarith) <;> norm_num
  apply returnBand8 hr hs k hb <;> norm_num
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma feedbackWalk8 {D : ℝ} {u x : Fin 6} (hD : 0 < D)
    (hu : D ≤ W.A u u) (hx : W.s*D ≤ W.A x u*W.A u x)
    (m n : ℕ) :
    W.s*D^(n+1)*(W.A^m) x W.j ≤ (W.A^(m+(n+2))) x W.j := by
  have step (i k : Fin 6) (p : ℕ) : W.A i k*(W.A^p) k W.j ≤
      (W.A^(p+1)) i W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f := fun l => W.A i l * (W.A^p) l W.j)
      (fun l _ => mul_nonneg (W.ha _ _) (powers_nn W.ha p _ _)) (mem_univ k)
  have hb : 0 ≤ (W.A^m) x W.j := powers_nn W.ha m _ _
  have hl (k : ℕ) : D^k*(W.A u x*(W.A^m) x W.j) ≤ (W.A^(m+1+k)) u W.j := by
    induction k with
    | zero => simpa using step u x m
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_le_mul hu ih (mul_nonneg (pow_pos hD _).le (mul_nonneg (W.ha _ _) hb)) (W.ha _ _)).trans (step u u _)
  calc
    _ = W.s*D*(D^n*(W.A^m) x W.j) := by ring
    _ ≤ W.A x u*W.A u x*(D^n*(W.A^m) x W.j) := by gcongr
    _ = W.A x u*(D^n*(W.A u x*(W.A^m) x W.j)) := by ring
    _ ≤ _ := by
      rw [show m+(n+2)=m+1+n+1 by omega]
      exact (mul_le_mul_of_nonneg_left (hl n) (W.ha _ _)).trans (step x u _)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma feedbackEntry8 {B C : ℝ} (hBC : B=0.64 ∧ C=0.52 ∨ B=0.6 ∧ C=0.48) {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {u x : Fin 6} (hu : W.l y+B*R ≤ W.A u u)
    (hx : W.s*(W.l y+B*R) ≤ W.A x u*W.A u x)
    (n : ℕ) (hq : (W.A^(n+5)) x W.j < W.s*(W.A^(n+4)) x W.j) :
    C*R < W.s := by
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
  have hs : R/4 ≤ W.l y := by
    linarith only [heq,hy' a (mem_erase.mp ha).2,hy' b (mem_erase.mp hb).2,
      hy' c (mem_erase.mp hc').2,hy' d (mem_erase.mp hd).2]
  have he : ((((univ.erase a).erase b).erase c).erase d).erase z = {y} := by
    ext r
    have h := show (r ≠ y ∧ r ≠ z) ↔ r = a ∨ r = b ∨ r = c ∨ r = d by
      simpa [T] using (show r ∈ T ↔ r ∈ ({a,b,c,d} : Finset (Fin 6)) by rw [ht])
    have hyz := (mem_erase.mp hy).1
    simp only [mem_erase,mem_univ,mem_singleton]
    grind
  have h5 := feedbackDiff8 W.ha W.hd W.hl x W.j a b c d z hab hac had hbc hbd hcd
    (hn _ ha) (hn _ hb) (hn _ hc') (hn _ hd) hz y he n
  have hp : 0 < (W.A^(n+4)) x W.j := by
    exact pos_of_mul_pos_right ((powers_nn W.ha _ _ _).trans_lt hq) W.hs.le
  have hr : 0 < R := by linarith only [heq,W.hl a,W.hl b,W.hl c,W.hl d]
  have hD : 0 < W.l y+B*R := by rcases hBC with h|h <;> nlinarith [W.hl y]
  refine feedbackRec8 hBC (f := fun k => (W.A^k) x W.j) (fun k => powers_nn W.ha k x W.j)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hs n h5 hp hq ?_ ?_
  · have h := W.feedbackWalk8 hD hu hx (n+3) 0
    rw [pow_one, mul_assoc] at h
    exact (le_of_mul_le_mul_left (h.trans hq.le) W.hs)
  · have h := W.feedbackWalk8 hD hu hx (n+1) 2
    rw [mul_assoc] at h
    exact (le_of_mul_le_mul_left (h.trans hq.le) W.hs)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma feedbackCharge8 {R ρ D : ℝ} (h : W.Spectral R ρ) {m : ℕ} {u v x : Fin 6}
    (hu : W.N m = {u}) (hvx : W.N (m+1) = {v,x}) (hne : v ≠ x)
    (hu2 : u ∈ W.N (m+2)) (hd : ρ+D ≤ W.A v v+W.A u u) (hD : 0 ≤ D) :
    W.s*D ≤ W.A x u*W.A u x := by
  have hv : u ∈ W.N m := by simp [hu]
  have h1 : (W.N m).card ≤ 1 := by simp [hu]
  have hx : v ≠ u := by rintro rfl; exact W.near hv (by simp [hvx])
  have hxu : x ≠ u := by rintro rfl; exact W.near hv (by simp [hvx])
  let a := W.A v v
  let b := W.A u u
  let V := -W.col8 m u
  have hp : 0 < V := neg_pos.mpr (W.inN.mp hv)
  have ha : 0 ≤ a := W.ha _ _
  have hb : 0 ≤ b := W.ha _ _
  have hsp := W.hs
  have hc : W.A u v*W.A v u ≤ a*(b-D) := by
    unfold a b
    linarith only [W.two_sum h hx,mul_le_mul_of_nonneg_left hd (by linarith only [h.rho] : 0 ≤ ρ),mul_le_mul_of_nonneg_right (h.diag v) hD]
  have hlow : a*W.col8 m v-W.A v u*V ≤ W.col8 (m+1) v := by
    rw [sub_eq_add_neg,← mul_neg,show -V = W.col8 m u from neg_neg _]
    exact W.only_lower hv h1 hx
  have hpair (r) : W.col8 (m+1) r + W.s*W.col8 m r = (W.A^(m+1)) r W.j :=
    lev_pair W.hd W.hs (m+1) r W.j
  have hl : -((b-D)*W.s*V) ≤ W.A u v*W.col8 (m+1) v := by
    have hz : -(W.s*W.A v u*V) ≤ (a+W.s)*W.col8 (m+1) v := by
      linarith only [mul_le_mul_of_nonneg_left hlow hsp.le,
        congrArg (fun z => a*z) (hpair v),mul_nonneg ha (powers_nn W.ha (m+1) v W.j)]
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hsp)
    linarith only [mul_le_mul_of_nonneg_left hz (W.ha u v),
      mul_le_mul_of_nonneg_right hc (mul_pos hsp hp).le,mul_nonneg (mul_nonneg (by unfold b; linarith only [hd,h.diag v] : 0 ≤ b-D) (sq_nonneg W.s)) hp.le]

  have hlx : -(W.A x u * V) ≤ W.col8 (m+1) x := by
    have hn : 0 ≤ W.col8 m x := le_of_not_gt fun h0 => hxu (card_le_one.mp h1 x (W.inN.mpr h0) u hv)
    have hw : W.A x x * W.col8 m x + W.A x u * W.col8 m u ≤ W.col8 (m+1) x :=
      W.only_lower hv h1 hxu
    unfold V
    linarith only [hw,mul_nonneg (W.ha x x) hn]
  let F := fun r => W.A u r*W.col8 (m+1) r - if r=x then W.A u x*W.col8 (m+1) x else 0
  have hsum : F u+F v ≤ ∑ r, F r := by
    refine pair_lower F u v hx.symm fun r _ hr => ?_
    by_cases he : r=x
    · simp [F,he]
    simp only [F,ite_eq_right he,sub_zero]
    exact mul_nonneg (W.ha _ _) (le_of_not_gt fun h0 => by
      have hm := W.inN.mpr h0
      simp [hvx,hr,he] at hm)
  have he : ∑ r, F r = W.col8 (m+2) u-W.A u x*W.col8 (m+1) x := by
    unfold F col8
    rw [sum_sub_distrib,← Matrix.mul_apply,← lev_next W.hd]
    simp
  rw [he] at hsum
  simp only [F,ite_eq_right hxu.symm,ite_eq_right hne,sub_zero] at hsum
  have hu1 : W.s*V ≤ W.col8 (m+1) u := by
    unfold V
    linarith only [hpair u,powers_nn W.ha (m+1) u W.j]
  apply le_of_mul_le_mul_right _ hp
  unfold b at hl
  have hn : W.col8 (m+2) u < 0 := W.inN.mp hu2
  linarith only [hsum,hl,mul_le_mul_of_nonneg_left hu1 (W.ha u u),
    mul_le_mul_of_nonneg_left hlx (W.ha u x),hn]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma feedbackShiftParam8 {B C : ℝ} (hBC : B=0.64 ∧ C=0.52 ∨ B=0.6 ∧ C=0.48) {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {m : ℕ} {u v x : Fin 6}
    (hu : W.N m = {u}) (hvx : W.N (m+1) = {v,x}) (hne : v ≠ x)
    (hu2 : u ∈ W.N (m+2)) (hd : 1-(1-B)*R ≤ W.A v v+W.A u u)
    {q : ℕ} (hq : 5 ≤ q) (hxq : x ∈ W.N q) (hprev : x ∉ W.N (q-2)) :
    C*R < W.s := by
  have hb : B=0.64 ∨ B=0.6 := hBC.imp And.left And.left
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have he : W.l y = 1-W.l z-R := by
    linarith only [add_sum_erase univ W.l (mem_univ z), W.norm, add_sum_erase _ W.l hy,hR]
  have hd' : W.l z+(W.l y+B*R) ≤ W.A v v+W.A u u := by linarith
  have hc := W.feedbackCharge8 h hu hvx hne hu2 hd' (by rcases hb with hb|hb <;> nlinarith [h.pos,W.hl y])
  let n := q - 5
  apply W.feedbackEntry8 hBC hz hy hy' hR (by linarith [h.diag v] : W.l y+B*R ≤ W.A u u) hc n
  have h5 : W.col8 (n+5) x < 0 := W.inN.mp (by rw [show n+5=q by unfold n; omega]; exact hxq)
  have h3 : 0 ≤ W.col8 (n+3) x := le_of_not_gt fun ht => hprev (by
    rw [show q-2=n+3 by unfold n; omega]
    exact W.inN.mpr ht)
  have hpair (k : ℕ) : W.col8 (k+1) x+W.s*W.col8 k x = (W.A^(k+1)) x W.j :=
    lev_pair W.hd W.hs (k+1) x W.j
  linarith only [h5,hpair (n+4),congrArg (fun z => W.s*z) (hpair (n+3)),
    mul_nonneg (sq_nonneg W.s) h3]

lemma feedbackShift8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {m : ℕ} {u v x : Fin 6}
    (hu : W.N m = {u}) (hvx : W.N (m+1) = {v,x}) (hne : v ≠ x)
    (hu2 : u ∈ W.N (m+2)) (hd : 1-0.36*R ≤ W.A v v+W.A u u)
    {q : ℕ} (hq : 5 ≤ q) (hxq : x ∈ W.N q) (hprev : x ∉ W.N (q-2)) :
    0.52*R < W.s := by
  exact W.feedbackShiftParam8 (B:=0.64) (C:=0.52) (.inl ⟨rfl,rfl⟩) hz hy hy' hR hu hvx hne hu2
    (by linarith) hq hxq hprev

end NLA.Statements.MF15.Eight
