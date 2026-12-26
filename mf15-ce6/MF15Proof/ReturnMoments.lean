import MF15Proof.MixedReturns

/-! Use the characteristic recurrence to bound fourth and fifth moments. -/

namespace NLA.Statements.MF15
set_option maxHeartbeats 1200000 in
lemma feedbackRec8 {B C : ℝ} (hBC : B=0.64 ∧ C=0.52 ∨ B=0.6 ∧ C=0.48) {R σ a b c d : ℝ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hR : R = a+b+c+d) (hσ : R/4 ≤ σ) (n : ℕ)
    (h5 : 0 ≤ diff4 a b c d f (n+1) - σ * diff4 a b c d f n)
    {s : ℝ} (hy : 0 < f (n+4)) (hz : f (n+5) < s*f (n+4))
    (h2 : (σ+B*R)*f (n+3) ≤ f (n+4))
    (h4 : (σ+B*R)^3*f (n+1) ≤ f (n+4)) : C*R < s := by
  have hr : 0 < R := by rw [hR]; positivity
  have hs : 0 < σ := by linarith
  let E := a*b+a*c+a*d+b*c+b*d+c*d
  let F := a*b*c+a*b*d+a*c*d+b*c*d
  let G := a*b*c*d
  have he : E ≤ 3*R^2/8 := by
    rw [hR]
    unfold E
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have hF : F ≤ R^3/16 := by
    rw [hR]
    unfold F
    linear_combination (c+d)/4 * sq_nonneg (a-b) + (a+b)/4 * sq_nonneg (c-d) +
      (a+b+c+d)/16 * sq_nonneg (a+b-(c+d))
  have hG : G ≤ R^4/256 := by
    have h1 : 0 ≤ (a+b)*(c+d) := by positivity
    have h2' : (a+b)*(c+d) ≤ R^2/4 := by rw [hR]; nlinarith [sq_nonneg (a+b-(c+d))]
    unfold G
    linear_combination (c*d)/4 * sq_nonneg (a-b) + (a+b)^2/16 * sq_nonneg (c-d) +
      ((a+b)*(c+d)+R^2/4)/16 * h2'
  have he0 : 0 ≤ E := by unfold E; positivity
  have hf0 : 0 ≤ F := by unfold F; positivity
  have hg0 : 0 ≤ G := by unfold G; positivity
  refine feedbackScalar8 hBC hr hσ he hF hG he0 hf0 hg0 hy hz ?_ h2 h4
  have hneg := mul_nonneg (add_nonneg hf0 (mul_nonneg hs.le he0)) (hf (n+2))
  have hneg' := mul_nonneg (mul_nonneg hs.le hg0) (hf n)
  unfold diff4 dropTerm at h5
  rw [hR]
  unfold E F G
  unfold F E at hneg
  unfold G at hneg'
  linear_combination h5 + hneg + hneg'

end NLA.Statements.MF15

namespace NLA.Statements.MF15
set_option maxHeartbeats 1000000 in
lemma excursionScalar8 {R σ E F G s y z b c U : ℝ}
    (hR : 0 < R) (hσ : R/4 ≤ σ)
    (he : E ≤ 3*R^2/8) (hf : F ≤ R^3/16) (hg : G ≤ R^4/256)
    (he0 : 0 ≤ E) (hf0 : 0 ≤ F) (hg0 : 0 ≤ G)
    (hs : 0 < s) (hU : 0 ≤ U) (hy : 0 < y) (hz : z < s*y)
    (hrec : (R+σ)*y ≤ z + (E+σ*R)*b + (G+σ*F)*c)
    (hb : U*b ≤ s*y) (hc : U*((σ+0.64*R)^2*c) ≤ s*y) :
    (R+σ-s)*U ≤ s*R*(σ+0.41*R) := by
  have ht : 0 < σ := by linarith
  let D := σ+0.64*R
  have hd : 0 < D := by unfold D; positivity
  have hp : G+σ*F ≤ 0.035*R^2*D^2 := by
    unfold D
    linarith only [hg,mul_le_mul_of_nonneg_left hf ht.le,
      sq_nonneg (R*(σ-177/700*R)),pow_pos hR 4]
  change U*(D^2*c) ≤ s*y at hc
  have hx : 0 ≤ E+σ*R := by positivity
  have hy' : 0 ≤ G+σ*F := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < y*D^2 by positivity)
  linear_combination U*D^2 * hrec + U*D^2 * hz.le + (E+σ*R)*D^2 * hb +
    (G+σ*F) * hc + s*y * hp + s*y*D^2 * he
set_option maxHeartbeats 1200000 in
lemma excursionRec8 {R σ a b c d : ℝ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hR : R = a+b+c+d) (hσ : R/4 ≤ σ) (n : ℕ)
    (h5 : 0 ≤ diff4 a b c d f (n+1) - σ * diff4 a b c d f n)
    {s U : ℝ} (hs0 : 0 < s) (hu : 0 ≤ U) (hy : 0 < f (n+4)) (hz : f (n+5) < s*f (n+4))
    (h2 : U*f (n+3) ≤ s*f (n+4))
    (h4 : U*((σ+0.64*R)^2*f (n+1)) ≤ s*f (n+4)) : (R+σ-s)*U ≤ s*R*(σ+0.41*R) := by
  have hr : 0 < R := by rw [hR]; positivity
  have hs : 0 < σ := by linarith
  let E := a*b+a*c+a*d+b*c+b*d+c*d
  let F := a*b*c+a*b*d+a*c*d+b*c*d
  let G := a*b*c*d
  have he : E ≤ 3*R^2/8 := by
    rw [hR]
    unfold E
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have hF : F ≤ R^3/16 := by
    rw [hR]
    unfold F
    linear_combination (c+d)/4 * sq_nonneg (a-b) + (a+b)/4 * sq_nonneg (c-d) +
      (a+b+c+d)/16 * sq_nonneg (a+b-(c+d))
  have hG : G ≤ R^4/256 := by
    have h1 : 0 ≤ (a+b)*(c+d) := by positivity
    have h2' : (a+b)*(c+d) ≤ R^2/4 := by rw [hR]; nlinarith [sq_nonneg (a+b-(c+d))]
    unfold G
    linear_combination (c*d)/4 * sq_nonneg (a-b) + (a+b)^2/16 * sq_nonneg (c-d) +
      ((a+b)*(c+d)+R^2/4)/16 * h2'
  have he0 : 0 ≤ E := by unfold E; positivity
  have hf0 : 0 ≤ F := by unfold F; positivity
  have hg0 : 0 ≤ G := by unfold G; positivity
  refine excursionScalar8 hr hσ he hF hG he0 hf0 hg0 hs0 hu hy hz ?_ h2 h4
  have hneg := mul_nonneg (add_nonneg hf0 (mul_nonneg hs.le he0)) (hf (n+2))
  have hneg' := mul_nonneg (mul_nonneg hs.le hg0) (hf n)
  unfold diff4 dropTerm at h5
  rw [hR]
  unfold E F G
  unfold F E at hneg
  unfold G at hneg'
  linear_combination h5 + hneg + hneg'

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}

theorem feedbackDiff8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (v : Fin 6) (hv' : ((((univ.erase a).erase b).erase c).erase d).erase u = {v})
    (m : ℕ) :
    let g := diff4 (l a) (l b) (l c) (l d) (fun k => (A^k) i j)
    0 ≤ g (m+1) - l v * g m := by
  let f := fun k => (A^k) i j
  let z := fun r => S i r * S⁻¹ r j
  have hf (k : ℕ) : f k = ∑ r ∈ univ, z r*l r^k := by
    unfold f
    rw [hd.2.2,conj_pow_aux S _ hd.1,diagonal_pow,spec_apply]
    rfl
  have hd4 := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  let V := (((univ.erase a).erase b).erase c).erase d
  have hv : u ∈ V := by simp [V,hua,hub,huc,hud]
  have hve := (mem_erase.mp (hv'.symm ▸ mem_singleton_self v : v ∈ V.erase u)).1
  have he : (V.erase v) = {u} := by
    rw [← insert_erase hv,hv',erase_insert_of_ne hve.symm,erase_singleton]
    simp
  have h5 := erase_drop hd4 v
  rw [show ((((univ.erase a).erase b).erase c).erase d).erase v = {u} from he] at h5
  intro g
  have hn : 0 ≤ g (m+1) - l v * g m := by
    change 0 ≤ dropTerm (l v) (diff4 (l a) (l b) (l c) (l d) f) m
    unfold diff4
    rw [h5,sum_singleton]
    by_cases hm : ∀ r, r ≠ u → l r < l u
    · have hz : 0 ≤ z u := lead_pos ha hd hl i j u hm
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg hz (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _)))
        (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _)))
        (pow_pos (hl _) _).le
    · push Not at hm
      obtain ⟨r,hr,hr'⟩ := hm
      have eq := (hu r).antisymm hr'
      have hmem : r = a ∨ r = b ∨ r = c ∨ r = d ∨ r = v := by
        have ht : r ∉ V.erase v := by simp [he,hr]
        simp [V] at ht
        grind
      rcases hmem with rfl|rfl|rfl|rfl|rfl <;> simp [eq]
  exact hn

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma returnCharge8 {m : ℕ} {x : Fin 6} (h1 : W.N (m+1) = {x})
    (hn : W.N m ⊆ W.N (m+2)) {D : ℝ} (hd : 0 < D)
    (hh : ∀ r ∈ W.N m, D ≤ W.A r r) :
    W.s*D ≤ ∑ r ∈ W.N m, W.A x r*W.A r x := by
  have hs := W.hs
  have hx : x ∈ W.N (m+1) := by simp [h1]
  have hp : 0 < -W.col8 (m+1) x := neg_pos.mpr (W.inN.mp hx)
  have h2 (r) (hr : r ∈ W.N m) :
      W.s*D*(-W.col8 m r) ≤ W.A r x*(-W.col8 (m+1) x) := by
    have hne : r ≠ x := by rintro rfl; exact W.near hr hx
    have he : W.A r r*W.col8 (m+1) r + W.A r x*W.col8 (m+1) x ≤ W.col8 (m+2) r :=
      W.only_lower hx (by simp [h1]) hne
    have ht : W.col8 (m+2) r < 0 := W.inN.mp (hn hr)
    have ht' : 0 < -W.col8 m r := neg_pos.mpr (W.inN.mp hr)
    have hr' : W.s*(-W.col8 m r) ≤ W.col8 (m+1) r := by
      unfold col8
      linarith only [lev_pair W.hd hs (m+1) r W.j,powers_nn W.ha (m+1) r W.j]
    linarith only [he,ht,mul_le_mul (hh r hr) hr' (mul_pos hs ht').le (W.ha r r)]
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A x r*W.col8 m r)
    (subset_univ (W.N m)) (fun r _ hr => mul_nonneg (W.ha _ _)
      (le_of_not_gt fun h => hr (W.inN.mpr h)))
  have hm := W.mixSum m 1 x
  rw [pow_one] at hm
  rw [hm] at hb
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ W.s*D*(-∑ r ∈ W.N m, W.A x r*W.col8 m r) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hb) (mul_pos hs hd).le
    _ ≤ _ := by
      rw [← sum_neg_distrib,mul_sum,sum_mul]
      refine sum_le_sum fun r hr => ?_
      linarith only [mul_le_mul_of_nonneg_left (h2 r hr) (W.ha x r)]

lemma returnWalk8 {m : ℕ} {x : Fin 6} (h1 : W.N (m+1) = {x})
    (hn : W.N m ⊆ W.N (m+2)) {D : ℝ} (hd : 0 < D)
    (hh : ∀ r ∈ W.N m, D ≤ W.A r r) (j n : ℕ) :
    W.s*D^(n+1)*(W.A^j) x W.j ≤ (W.A^(j+(n+2))) x W.j := by
  have step (i k : Fin 6) (p : ℕ) : W.A i k*(W.A^p) k W.j ≤
      (W.A^(p+1)) i W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f := fun l => W.A i l * (W.A^p) l W.j)
      (fun l _ => mul_nonneg (W.ha _ _) (powers_nn W.ha p _ _)) (mem_univ k)
  have hb : 0 ≤ (W.A^j) x W.j := powers_nn W.ha j _ _
  have hl (r : Fin 6) (hr : r ∈ W.N m) (k : ℕ) :
      D^k*(W.A r x*(W.A^j) x W.j) ≤ (W.A^(j+1+k)) r W.j := by
    induction k with
    | zero => simpa using step r x j
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_le_mul (hh r hr) ih (mul_nonneg (pow_pos hd _).le
        (mul_nonneg (W.ha _ _) hb)) (W.ha _ _)).trans (step r r _)
  rw [show j+(n+2)=j+1+n+1 by omega,pow_succ' D]
  have he := W.returnCharge8 h1 hn hd hh
  calc
    _ = W.s*D*(D^n*(W.A^j) x W.j) := by ring
    _ ≤ (∑ r ∈ W.N m, W.A x r*W.A r x)*(D^n*(W.A^j) x W.j) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (pow_pos hd _).le hb)
    _ ≤ ∑ r ∈ W.N m, W.A x r*(W.A^(j+1+n)) r W.j := by
      rw [sum_mul]
      refine sum_le_sum fun r hr => ?_
      linarith only [mul_le_mul_of_nonneg_left (hl r hr n) (W.ha x r)]
    _ ≤ _ := by
      rw [pow_succ', Matrix.mul_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun r _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma returnFeedback8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {m : ℕ} {x : Fin 6} (h1 : W.N (m+1) = {x})
    (hsub : W.N m ⊆ W.N (m+2))
    (hh : ∀ r ∈ W.N m, W.l y+0.64*R ≤ W.A r r)
    {q : ℕ} (hq5 : 5 ≤ q) (hxq : x ∈ W.N q) (hprev : x ∉ W.N (q-2)) :
    0.52*R < W.s := by
  let n := q - 5
  have hq : (W.A^(n+5)) x W.j < W.s*(W.A^(n+4)) x W.j := by
    have h5 : W.col8 (n+5) x < 0 := W.inN.mp (by rw [show n+5=q by unfold n; omega]; exact hxq)
    have h3 : 0 ≤ W.col8 (n+3) x := le_of_not_gt fun ht => hprev (by
      rw [show q-2=n+3 by unfold n; omega]
      exact W.inN.mpr ht)
    have hpair (k : ℕ) : W.col8 (k+1) x+W.s*W.col8 k x = (W.A^(k+1)) x W.j :=
      lev_pair W.hd W.hs (k+1) x W.j
    linarith only [h5,hpair (n+4),congrArg (fun z => W.s*z) (hpair (n+3)),
      mul_nonneg (sq_nonneg W.s) h3]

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
  have hD : 0 < W.l y+0.64*R := by linarith [W.hl y]
  refine feedbackRec8 (B:=0.64) (C:=0.52) (.inl ⟨rfl,rfl⟩) (f := fun k => (W.A^k) x W.j) (fun k => powers_nn W.ha k x W.j)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hs n h5 hp hq ?_ ?_
  · have h := W.returnWalk8 h1 hsub hD hh (n+3) 0
    rw [pow_one, mul_assoc] at h
    exact (le_of_mul_le_mul_left (h.trans hq.le) W.hs)
  · have h := W.returnWalk8 h1 hsub hD hh (n+1) 2
    rw [mul_assoc] at h
    exact (le_of_mul_le_mul_left (h.trans hq.le) W.hs)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma excursionWalk8 {x : Fin 6} {H : Finset (Fin 6)} {D : ℝ} (hd : 0 < D)
    (hh : ∀ r ∈ H, D ≤ W.A r r) (j n : ℕ) :
    (∑ r ∈ H,W.A x r*W.A r x)*(D^n*(W.A^j) x W.j) ≤ (W.A^(j+(n+2))) x W.j := by
  have step (i k : Fin 6) (p : ℕ) : W.A i k*(W.A^p) k W.j ≤
      (W.A^(p+1)) i W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f := fun l => W.A i l * (W.A^p) l W.j)
      (fun l _ => mul_nonneg (W.ha _ _) (powers_nn W.ha p _ _)) (mem_univ k)
  have hb : 0 ≤ (W.A^j) x W.j := powers_nn W.ha j _ _
  have hl (r : Fin 6) (hr : r ∈ H) (k : ℕ) :
      D^k*(W.A r x*(W.A^j) x W.j) ≤ (W.A^(j+1+k)) r W.j := by
    induction k with
    | zero => simpa using step r x j
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_le_mul (hh r hr) ih (mul_nonneg (pow_pos hd _).le
        (mul_nonneg (W.ha _ _) hb)) (W.ha _ _)).trans (step r r _)
  rw [show j+(n+2)=j+1+n+1 by omega]
  calc
    _ ≤ ∑ r ∈ H, W.A x r*(W.A^(j+1+n)) r W.j := by
      rw [sum_mul]
      refine sum_le_sum fun r hr => ?_
      linarith only [mul_le_mul_of_nonneg_left (hl r hr n) (W.ha x r)]
    _ ≤ _ := by
      rw [pow_succ', Matrix.mul_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun r _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))

set_option maxHeartbeats 900000 in
lemma excursion8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {H : Finset (Fin 6)} {x : Fin 6}
    (hh : ∀ r ∈ H, W.l y+0.64*R ≤ W.A r r)
    {q : ℕ} (hq5 : 5 ≤ q) (hxq : x ∈ W.N q) (hprev : x ∉ W.N (q-2)) :
    (R+W.l y-W.s)*(∑ r ∈ H,W.A x r*W.A r x) ≤ W.s*R*(W.l y+0.41*R) := by
  let n := q - 5
  have hq : (W.A^(n+5)) x W.j < W.s*(W.A^(n+4)) x W.j := by
    have h5 : W.col8 (n+5) x < 0 := W.inN.mp (by rw [show n+5=q by unfold n; omega]; exact hxq)
    have h3 : 0 ≤ W.col8 (n+3) x := le_of_not_gt fun ht => hprev (by
      rw [show q-2=n+3 by unfold n; omega]
      exact W.inN.mpr ht)
    have hpair (k : ℕ) : W.col8 (k+1) x+W.s*W.col8 k x = (W.A^(k+1)) x W.j :=
      lev_pair W.hd W.hs (k+1) x W.j
    linarith only [h5,hpair (n+4),congrArg (fun z => W.s*z) (hpair (n+3)),
      mul_nonneg (sq_nonneg W.s) h3]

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
  have hD : 0 < W.l y+0.64*R := by linarith [W.hl y]
  refine excursionRec8 (f := fun k => (W.A^k) x W.j) (fun k => powers_nn W.ha k x W.j)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hs n h5 W.hs
    (sum_nonneg fun r _ => mul_nonneg (W.ha _ _) (W.ha _ _)) hp hq ?_ ?_
  · have h := W.excursionWalk8 (x:=x) hD hh (n+3) 0
    rw [pow_zero,one_mul] at h
    exact h.trans hq.le
  exact (W.excursionWalk8 hD hh (n+1) 2).trans hq.le
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
set_option maxHeartbeats 1800000 in
lemma dipLoopRec8 {R σ a b c d : ℝ} {f : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hR : R = a+b+c+d) (hσ : R/4 ≤ σ) (n : ℕ)
    (h5 : 0 ≤ diff4 a b c d f (n+1) - σ * diff4 a b c d f n)
    (hn : 0 ≤ f n) (h1 : 0 ≤ f (n+1)) (h2 : 0 ≤ f (n+2))
    (h3 : f (n+3) < 0) (h5n : f (n+5) < 0) :
    f (n+4) ≤ R^3/16 * f (n+1) := by
  have hr : 0 < R := by rw [hR]; positivity
  have hs : 0 < σ := by linarith
  let E := a*b+a*c+a*d+b*c+b*d+c*d
  let F := a*b*c+a*b*d+a*c*d+b*c*d
  let G := a*b*c*d
  have he : E ≤ 3*R^2/8 := by
    rw [hR]
    unfold E
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have hF : F ≤ R^3/16 := by
    rw [hR]
    unfold F
    linear_combination (c+d)/4 * sq_nonneg (a-b) + (a+b)/4 * sq_nonneg (c-d) +
      (a+b+c+d)/16 * sq_nonneg (a+b-(c+d))
  have hG : G ≤ R^4/256 := by
    have h1 : 0 ≤ (a+b)*(c+d) := by positivity
    have h2' : (a+b)*(c+d) ≤ R^2/4 := by rw [hR]; nlinarith [sq_nonneg (a+b-(c+d))]
    unfold G
    linear_combination (c*d)/4 * sq_nonneg (a-b) + (a+b)^2/16 * sq_nonneg (c-d) +
      ((a+b)*(c+d)+R^2/4)/16 * h2'
  have he0 : 0 ≤ E := by unfold E; positivity
  have hf0 : 0 ≤ F := by unfold F; positivity
  have hg0 : 0 ≤ G := by unfold G; positivity

  have hrec : (R+σ)*f (n+4) ≤ f (n+5)+(E+σ*R)*f (n+3)+(G+σ*F)*f (n+1) := by
    have hneg := mul_nonneg (add_nonneg hf0 (mul_nonneg hs.le he0)) h2
    have hneg' := mul_nonneg (mul_nonneg hs.le hg0) hn
    unfold diff4 dropTerm at h5
    rw [hR]
    unfold E F G
    unfold F E at hneg
    unfold G at hneg'
    linear_combination h5 + hneg + hneg'
  have hpoly : G+σ*F ≤ (R+σ)*(R^3/16) := by
    linarith only [hG,mul_le_mul_of_nonneg_left hF hs.le,pow_pos hr 4]
  apply le_of_mul_le_mul_left _ (add_pos hr hs)
  linarith only [hrec,h5n,mul_nonpos_of_nonneg_of_nonpos
    (add_nonneg he0 (mul_nonneg hs.le hr.le)) h3.le,mul_le_mul_of_nonneg_right hpoly h1]

end NLA.Statements.MF15
