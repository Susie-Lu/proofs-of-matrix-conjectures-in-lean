import MF15Proof.Differences

/-! Bound return costs with ordinary powers and short closed walks. -/

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

theorem no_third (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i j : Fin 6} {p q : ℕ}
    (hp : lev S l s (p+1) i j < 0) (hq : lev S l s (q+1) i j < 0)
    (hpq : p ≠ q) (r : ℕ) (hrp : p ≠ r) (hrq : q ≠ r) : 0 ≤ lev S l s (r+1) i j := by
  by_contra! hr
  have h := two_dips ha hd hl hs i j {p,q,r} (by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl <;> assumption)
  simp [hpq,hrp,hrq] at h

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

theorem tight_coeff (S U E F b a x y : ℝ) (hu : 0 < U) (hs : U ≤ S) (he : 0 < E)
    (hF : 16*F ≤ U^3) (hf : 6*F ≤ U*E) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+U*x+E*a ≤ F*b) :
    6*a ≤ S*b ∧ 16*x ≤ S^2*b ∧ 16*y ≤ S^3*b ∧ 16*(y+S*x) ≤ S^3*b := by
  have hi : 16*(F*b) ≤ U^3*b := by linarith only [mul_le_mul_of_nonneg_right hF hb]
  have ha' : 6*a ≤ U*b := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h,mul_le_mul_of_nonneg_right hf hb,hy,mul_nonneg hu.le hx]
  have hx' : 16*x ≤ U^2*b := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hi,h,hy,mul_nonneg he.le ha]
  have hj : 16*(y+S*x) ≤ S^3*b := by
    have h1 := mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hs)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hs 2)
      (mul_nonneg (hu.le.trans hs) hb)
    linarith only [h1,h2,hi,h,mul_nonneg he.le ha]
  exact ⟨ha'.trans (mul_le_mul_of_nonneg_right hs hb),
    hx'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hs 2) hb),
    by linarith only [h,mul_nonneg hu.le hx,mul_nonneg he.le ha,hi,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hs 3) hb],hj⟩

theorem tight_drop (r t u v b a x y : ℝ)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+(r+t+u)*x+(r*t+r*u+t*u)*a ≤ r*t*u*b ∨
      y+(r+t+u+v)*x+pairSum r t u v*a ≤ cubicSum r t u v*b) :
    6*a ≤ (r+t+u+v)*b ∧ 16*x ≤ (r+t+u+v)^2*b ∧ 16*y ≤ (r+t+u+v)^3*b ∧ 16*(y+(r+t+u+v)*x) ≤ (r+t+u+v)^3*b := by
  have tri (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      6*a*b*c ≤ a^2*(b+c)+b^2*(a+c)+c^2*(a+b) := by
    linarith only [mul_nonneg ha.le (sq_nonneg (b-c)),mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b))]
  rcases h with h|h
  · refine tight_coeff _ (r+t+u) _ _ _ _ _ _ (by positivity) (by linarith) (by positivity)
      ?_ ?_ hb ha hx hy h
    · have h1 : 4*(r*t) ≤ (r+t)^2 := by nlinarith [sq_nonneg (r-t)]
      have h2 : 4*((r+t)*u) ≤ (r+t+u)^2 := by nlinarith [sq_nonneg (r+t-u)]
      linarith only [mul_le_mul_of_nonneg_right h1 hu.le,
        mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ r+t),
        show 0 ≤ (r+t+u)^2*u by positivity]
    · linarith only [tri r t u hr ht hu,show 0 ≤ r*t*u by positivity]
  · refine tight_coeff _ _ _ _ _ _ _ _ (by positivity) le_rfl
      (by unfold pairSum; positivity) (sym_bounds _ _ _ _ hr ht hu hv).1 ?_ hb ha hx hy h
    unfold cubicSum pairSum
    linarith only [tri r t u hr ht hu,tri r t v hr ht hv,tri r u v hr hu hv,tri t u v ht hu hv]

theorem tight_local {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    6*f p ≤ R*f (p-1) ∧ 16*(-f (p+1)) ≤ R^2*f (p-1) ∧ 16*f (p+2) ≤ R^3*f (p-1) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*f (p-1) := by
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
    by_contra! hn
    let t : Finset ℕ := {m-1,p,q}
    have hn' : lev S l s (m-1+1) i j < 0 := by rw [Nat.sub_add_cancel hm]; exact hn
    have hneg (r) (hr : r ∈ t) : lev S l s (r+1) i j < 0 := by
      simp [t] at hr
      rcases hr with rfl|rfl|rfl <;> assumption
    have hi := lev_capacity ha hd hl hs i j t hneg (by simp [t])
    have hu : (univ.image l).card ≤ 6 := card_image_le.trans (by simp)
    have ht : t.card = 3 := by simp [t,show m-1 ≠ p by omega,hq.ne,show m-1 ≠ q by omega]
    omega
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 ≤ f (p+2) := by linarith only [hpos,mul_pos hs hx]
  refine tight_drop _ _ _ _ _ _ _ _ (hl a) (hl b) (hl c) (hl d)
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

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix

theorem cube_cost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    16*(A^3) i i ≤ (l a+l b+l c+l d)^3 := by
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  obtain ⟨h1,_,h3,_⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  have hfp : 0 < lev S l s p i j := pos_of_mul_pos_right
    (by linarith only [lev_pair hd hs p i j,hnp,powers_nn ha p i j] :
      0 < s*lev S l s p i j) hs.le
  have hb : 0 < lev S l s (p-1) i j := pos_of_mul_pos_right ((by linarith only [hfp] : 0 < 6*lev S l s p i j).trans_le h1) hr.le
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have he := lev_pair hd hs (p-2) i j
  rw [show p-2+1=p-1 by omega] at he
  have hy : lev S l s (p-1) i j ≤ (A^(p-2)) i j := by
    linarith only [he,mul_nonneg hs.le hn]
  have hh := single_le_sum (s := univ) (f := fun k => (A^3) i k * (A^(p-2)) k j)
    (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 3+(p-2)=p+1 by omega] at hh
  apply le_of_mul_le_mul_right _ hb
  linarith only [mul_le_mul_of_nonneg_left hy (powers_nn ha 3 i i),hh,h3,
    lev_pair hd hs (p+1) i j,mul_neg_of_pos_of_neg hs hnp]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

theorem highGap (R E F G b a x y z w h : ℝ) (hr : 0 < R)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (he' : 2*E ≤ R^2) (hf' : 16*F ≤ R^3) (hg' : 256*G ≤ R^4)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha' : 6*a ≤ R*b) (hj : 16*(y+R*x) ≤ R^3*b) (hx' : 16*x ≤ R^2*b) (hy' : 16*y ≤ R^3*b)
    (h1 : 0 < z-R*y-E*x-F*a → 0 < w-R*z+E*y+F*x+G*a)
    (h2 : 0 < w-R*z+E*y+F*x+G*a → 0 < h-R*w+E*z-F*y-G*x)
    (hn : w < 0 ∨ h < 0) :
    12*z ≤ R^4*b ∧ 12*w ≤ R^5*b := by
  have hz' : E*x ≤ R^4*b/32 := by
    linarith only [mul_le_mul he' hx' (by positivity) (sq_nonneg _)]
  have ht : 96*(F*a) ≤ R^4*b := by
    linarith only [mul_le_mul hf' ha' (by positivity) (pow_pos hr _).le]
  have hp : 12*(R*z) ≤ R^5*b → 12*z ≤ R^4*b := fun hl =>
    le_of_mul_le_mul_left (by linarith only [hl]) hr
  by_cases h3 : 0 < w-R*z+E*y+F*x+G*a
  · have hu : 24*(E*y+F*x+G*a) ≤ R^5*b := by
      linarith only [mul_le_mul he' hy' (by positivity) (sq_nonneg _),
        mul_le_mul hf' hx' (by positivity) (pow_pos hr _).le,
        mul_le_mul hg' ha' (by positivity) (pow_pos hr _).le,show 0 ≤ R^5*b by positivity]
    have hw : 2*(R*w) ≤ R^2*z := by
      rcases hn with hh|hh
      · linarith only [mul_neg_of_pos_of_neg hr hh,show 0 ≤ R^2*z by positivity]
      · linarith only [hh,h2 h3,mul_le_mul_of_nonneg_right he' hz,mul_nonneg hf hy,mul_nonneg hg hx]
    have hl : 12*(R*z) ≤ R^5*b := by
      apply le_of_mul_le_mul_left _ hr
      linarith only [hw,mul_le_mul_of_nonneg_left hu hr.le,mul_pos hr h3]
    refine ⟨hp hl,?_⟩
    apply le_of_mul_le_mul_left _ hr
    linarith only [hw,mul_le_mul_of_nonneg_left hl hr.le,show 0 ≤ R^6*b by positivity]
  · have h0 := le_of_not_gt (mt h1 h3)
    have hh : 12*z ≤ R^4*b := by
      linarith only [h0,ht,mul_le_mul_of_nonneg_right he' hx,
        mul_le_mul_of_nonneg_left hj hr.le,show 0 ≤ R^2*x by positivity,show 0 ≤ R^4*b by positivity]
    refine ⟨hh,?_⟩
    linarith only [le_of_not_gt h3,mul_nonneg he hy,mul_nonneg hf hx,
      mul_nonneg hg ha,mul_le_mul_of_nonneg_left hh hr.le]

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Matrix Finset

theorem lateFourTerms {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : q ≤ p+4) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    p+2<q → 12*f (p+3) ≤ R^4*f (p-1) ∧ 12*f (p+4) ≤ R^5*f (p-1) := by
  intro f R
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
  obtain ⟨h1,h2,h3,hj0⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  change 6*f p ≤ R*f (p-1) at h1
  change 16*(-f (p+1)) ≤ R^2*f (p-1) at h2
  change 16*f (p+2) ≤ R^3*f (p-1) at h3
  have hb0 : 0 < f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le
  intro eq
  have he : p+2 < q := by omega
  have hz : 0 ≤ f (p+3) :=
    no_third ha hd hl hs hnp hnq hq.ne (p+2) (by omega) (by omega)
  let E := pairSum (l a) (l b) (l c) (l d)
  let F := cubicSum (l a) (l b) (l c) (l d)
  let G := l a*l b*l c*l d
  have hi := diff4_step ha hd hl hs i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu
  change ∀ m, 0 < diff4 (l a) (l b) (l c) (l d) f m →
    0 < diff4 (l a) (l b) (l c) (l d) f (m+1) at hi
  have heu : 2*E ≤ R^2 := by
    unfold E R pairSum
    linarith only [sq_nonneg (l a),sq_nonneg (l b),sq_nonneg (l c),sq_nonneg (l d)]
  obtain ⟨hfu,hgu⟩ := sym_bounds _ _ _ _ ha' hb' hc' hd'
  have hgb : 0 ≤ G*f (p-1) := by unfold G; positivity
  have hj := highGap R E F G (f (p-1)) (f p) (-f (p+1)) (f (p+2)) (f (p+3)) (f (p+4)) (f (p+5))
    hr (by unfold E pairSum; positivity) (by unfold F cubicSum; positivity)
    (by unfold G; positivity) heu hfu hgu hb0.le (hpos p hnp).le hx.le hy.le hz h1 hj0 h2 h3
  suffices hh : 12*f (p+3) ≤ R^4*f (p-1) ∧ 12*f (p+4) ≤ R^5*f (p-1) from hh
  ·
    apply hj
    · have hh := hi (p-1)
      rw [show p-1+1=p by omega,diff4_apply,diff4_apply,show p-1+4=p+3 by omega,
        show p-1+3=p+2 by omega,show p-1+2=p+1 by omega,show p-1+1=p by omega] at hh
      unfold E F G R
      unfold G at hgb
      intro h
      linarith only [hh (by linarith only [h,hgb])]
    · have hh := hi p
      rw [diff4_apply,diff4_apply] at hh
      unfold E F G R
      intro h
      linarith only [hh (by linarith only [h])]
    · rcases (show q=p+3 ∨ q=p+4 by omega) with rfl|rfl
      · exact Or.inl hnq
      exact Or.inr hnq

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

theorem even_cost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    let R := l a+l b+l c+l d
    9*(A^2) i i ≤ R^2 ∧ (q=p+4 → 6*(A^4) i i ≤ R^4) := by
  intro R
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  obtain ⟨h1,_,h3,_⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  have hfp : 0 < lev S l s p i j := pos_of_mul_pos_right
    (by linarith only [lev_pair hd hs p i j,hnp,powers_nn ha p i j] :
      0 < s*lev S l s p i j) hs.le
  have hb : 0 < lev S l s (p-1) i j := pos_of_mul_pos_right ((by linarith only [hfp] : 0 < 6*lev S l s p i j).trans_le h1) hr.le
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have he := lev_pair hd hs (p-2) i j
  rw [show p-2+1=p-1 by omega] at he
  have hy : lev S l s (p-1) i j ≤ (A^(p-2)) i j := by
    linarith only [he,mul_nonneg hs.le hn]
  let B := lev S l s (p-1) i j
  have he' := lev_pair hd hs (p-1) i j
  rw [show p-1+1=p by omega] at he'
  have hy' : s*B ≤ (A^(p-1)) i j := by unfold B; linarith only [he',hfp]
  have push (m k : ℕ) (z : ℝ) (hz : z ≤ (A^m) i j) : (A^k) i i*z ≤ (A^(k+m)) i j := by
    rw [pow_add, Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_left hz (powers_nn ha _ _ _)).trans
      (single_le_sum (f := fun r => (A^k) i r*(A^m) r j)
        (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i))
  constructor
  · rcases le_total s (2*R/3) with h|h
    · have hh := push _ 2 B hy
      rw [show 2+(p-2)=p by omega] at hh
      apply le_of_mul_le_mul_right _ hb
      unfold B at hh
      unfold R at *
      linarith only [hh,lev_pair hd hs p i j,hnp,mul_le_mul_of_nonneg_right h hfp.le,
        mul_le_mul_of_nonneg_left h1 hr.le]
    · have hh := push _ 2 _ hy'
      rw [show 2+(p-1)=p+1 by omega] at hh
      apply le_of_mul_le_mul_right _ (mul_pos hr hb)
      have ht := mul_le_mul_of_nonneg_right h (mul_nonneg (powers_nn ha 2 i i) hb.le)
      unfold B at hh
      unfold R at *
      linarith only [hh,lev_pair hd hs (p+1) i j,mul_neg_of_pos_of_neg hs hnp,h3,ht,
        mul_nonneg (powers_nn ha 2 i i) (mul_pos hr hb).le]
  intro hq'
  obtain ⟨hz,hw⟩ := lateFourTerms ha hd hl hs i j hp hq (by omega) hnp hnq a b c d u
    hab hac had hbc hbd hcd hua hub huc hud hu (by omega)
  rcases le_total s R with h|h
  · have hh := push _ 4 B hy
    rw [show 4+(p-2)=p+2 by omega] at hh
    apply le_of_mul_le_mul_right _ hb
    unfold B at hh
    unfold R at *
    linarith only [hh,lev_pair hd hs (p+2) i j,hz,mul_le_mul_of_nonneg_left h3 hs.le,
      mul_le_mul_of_nonneg_right h (mul_nonneg (pow_pos hr 3).le hb.le),
      mul_nonneg (pow_pos hr 4).le hb.le]
  have hh := push _ 4 _ hy'
  rw [show 4+(p-1)=p+3 by omega] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hs hb)
  unfold B at hh
  unfold R at *
  linarith only [hh,lev_pair hd hs (p+3) i j,hw,mul_le_mul_of_nonneg_left hz hs.le,
    mul_le_mul_of_nonneg_right h (mul_nonneg (pow_pos hr 4).le hb.le)]

end NLA.Statements.MF15

namespace NLA.Statements.MF15

theorem four_sym (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a+b+c+d=1) :
    pairSum a b c d ≤ 3/8 ∧ (pairSum a b c d ≤ 1/3 ∨ 1/32 ≤ cubicSum a b c d) := by
  let E := pairSum a b c d
  let F := cubicSum a b c d
  let S := a^2+b^2+c^2+d^2
  have hs : S = 1-2*E := by
    unfold S E pairSum
    linarith only [congrArg (fun t => t^2) h]
  have he : E ≤ 3/8 := by
    unfold S at hs
    linarith only [hs,h,sq_nonneg (a-1/4),sq_nonneg (b-1/4),sq_nonneg (c-1/4),sq_nonneg (d-1/4)]
  refine ⟨he,?_⟩
  rcases le_or_gt E (1/3) with hh|hh
  · exact Or.inl hh
  right
  have h3 : a^3+b^3+c^3+d^3 = 1-3*E+3*F := by
    have hu : a^3+b^3+c^3+d^3 = (a+b+c+d)^3-3*E*(a+b+c+d)+3*F := by
      unfold E F pairSum cubicSum
      ring
    simpa only [h,one_pow,mul_one] using hu
  have h4 : S^2 ≤ a^3+b^3+c^3+d^3 := by
    have hx : 0 ≤ a*(a-S)^2+b*(b-S)^2+c*(c-S)^2+d*(d-S)^2 := by positivity
    have ht := congrArg (fun z => z*S^2) h
    unfold S at *
    linarith only [hx,ht]
  change 1/32 ≤ F
  rw [hs] at h4
  linarith only [h4,h3,sq_nonneg (E-1/3),hh]

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix
set_option maxHeartbeats 1000000 in
theorem lowerWindow (E F G b a x y z w h t v : ℝ)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) (he' : E ≤ 3/8)
    (hef : E ≤ 1/3 ∨ 1/32 ≤ F) (hf' : 16*F ≤ 1) (hg' : 256*G ≤ 1)
    (hb : 0 < b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (ha' : 6*a ≤ b) (hj : 16*(y+x) ≤ b)
    (h1 : 0 < z-y-E*x-F*a → 0 < w-z+E*y+F*x+G*a)
    (h2 : 0 < w-z+E*y+F*x+G*a → 0 < h-w+E*z-F*y-G*x)
    (h3 : 0 < h-w+E*z-F*y-G*x → 0 < t-h+E*w-F*z+G*y)
    (h4 : 0 < t-h+E*w-F*z+G*y → 0 < v-t+E*h-F*w+G*z)
    (hn : t < 0 ∨ v < 0) :
    10*z ≤ b ∧ 10*w ≤ b ∧ 10*h ≤ b ∧ 10*t ≤ b := by
  have h5 (ht : 0 < t-h+E*w-F*z+G*y) :
      t ≤ 3/8*h+z/256 := by
    rcases hn with hn|hn
    · linarith only [hn,hh,hz]
    linarith only [hn,h4 ht,mul_le_mul_of_nonneg_right he' hh,mul_nonneg hf hw,
      mul_le_mul_of_nonneg_right hg' hz]
  by_cases h6 : 0 < w-z+E*y+F*x+G*a
  · have h7 := h2 h6
    have h8 := h3 h7
    have h9 := h4 h8
    have hw' : z ≤ w+3/8*y+x/16+a/256 := by
      linarith only [h6,mul_le_mul_of_nonneg_right he' hy,mul_le_mul_of_nonneg_right hf' hx,
        mul_le_mul_of_nonneg_right hg' ha]
    have hhi : h+E*z ≥ w := by linarith only [h7,mul_nonneg hf hy,mul_nonneg hg hx]
    have hti : t+E*w+y/256 ≥ h+F*z := by linarith only [h8,mul_le_mul_of_nonneg_right hg' hy]
    rcases hn with hn|hn
    · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hw',hhi,hti,hn,mul_nonneg hf hz,hy,hx,ha',hj,
        mul_le_mul_of_nonneg_right he' hw,mul_le_mul_of_nonneg_right he' hz,hb]
    have hvi : t+F*w ≤ E*h+z/256 := by
      linarith only [hn,h9,mul_le_mul_of_nonneg_right hg' hz]
    rcases hef with hl|hl
    · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hw',hhi,hti,hvi,hy,hx,ha',hj,hb,
        mul_le_mul_of_nonneg_right hl hz,mul_le_mul_of_nonneg_right hl hw,
        mul_le_mul_of_nonneg_right hl hh,mul_nonneg hf hz,mul_nonneg hf hw]
    · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hw',hhi,hti,hvi,hy,hx,ha',hj,hb,
        mul_le_mul_of_nonneg_right he' hz,mul_le_mul_of_nonneg_right he' hw,
        mul_le_mul_of_nonneg_right he' hh,mul_le_mul_of_nonneg_right hl hz,
        mul_le_mul_of_nonneg_right hl hw]
  have hz' : 12*z ≤ b := by
    linarith only [le_of_not_gt (mt h1 h6),hj,hx,ha',hb,
      mul_le_mul_of_nonneg_right he' hx,mul_le_mul_of_nonneg_right hf' ha]
  have hw' : w ≤ z := by
    linarith only [le_of_not_gt h6,mul_nonneg he hy,mul_nonneg hf hx,mul_nonneg hg ha]
  have hhi : 11*h ≤ b := by
    by_cases h7 : 0 < h-w+E*z-F*y-G*x
    · linarith only [h3 h7,h5 (h3 h7),hw',hz',hj,hx,hb,mul_nonneg hf hz,
        mul_le_mul_of_nonneg_right he' hw,mul_le_mul_of_nonneg_right hg' hy]
    linarith only [le_of_not_gt h7,hw',hz',hj,hx,hb,mul_nonneg he hz,
      mul_le_mul_of_nonneg_right hf' hy,mul_le_mul_of_nonneg_right hg' hx]
  refine ⟨by linarith only [hz',hb],by linarith only [hz',hw',hb],by linarith only [hhi,hb],?_⟩
  by_cases ht : 0 < t-h+E*w-F*z+G*y
  · linarith only [h5 ht,hhi,hz',hb]
  linarith only [le_of_not_gt ht,hhi,hz',hb,mul_nonneg he hw,mul_nonneg hg hy,
    mul_le_mul_of_nonneg_right hf' hz]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 1300000 in
theorem recoveryWindow {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    let f := fun m => lev S l s m i j
    ∀ B : ℝ, 0 < B → 0 ≤ f (p-1) → 6*f p ≤ B → 16*(f (p+2)+ -f (p+1)) ≤ B →
      10*f (p+3) ≤ B ∧ 10*f (p+4) ≤ B ∧ 10*f (q-1) ≤ B ∧ 10*f q ≤ B := by
  intro f B hb0 h0 h1 hj0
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
  have hnn (n : ℕ) (hn : p < n) (hn' : n < q) : 0 ≤ f (n+1) :=
    no_third ha hd hl hs hnp hnq hq.ne n hn.ne hn'.ne'
  let E := pairSum (l a) (l b) (l c) (l d)
  let F := cubicSum (l a) (l b) (l c) (l d)
  let G := l a*l b*l c*l d
  have hi := diff4_step ha hd hl hs i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu
  change ∀ m, 0 < diff4 (l a) (l b) (l c) (l d) f m →
    0 < diff4 (l a) (l b) (l c) (l d) f (m+1) at hi
  have hi' (m) := hi m
  simp only [diff4_apply,hsum,one_mul] at hi'
  obtain ⟨he',hef⟩ := four_sym _ _ _ _ ha' hb' hc' hd' hsum
  obtain ⟨hfu,hgu⟩ := sym_bounds _ _ _ _ ha' hb' hc' hd'
  rw [hsum,one_pow] at hfu hgu
  have hgb : 0 ≤ G*f (p-1) := by unfold G; positivity
  have hw : 10*f (p+3) ≤ B ∧ 10*f (p+4) ≤ B ∧ 10*f (q-1) ≤ B ∧ 10*f q ≤ B := by
   by_cases hq4 : q ≤ p+4
   · have hz := hnn (p+2) (by omega) (by omega)
     have hj := highGap 1 E F G (B) (f p) (-f (p+1)) (f (p+2)) (f (p+3)) (f (p+4)) (f (p+5))
       (by norm_num) (by unfold E pairSum; positivity) (by unfold F cubicSum; positivity)
       (by unfold G; positivity) (by change E ≤ 3/8 at he'; linarith only [he'])
       (by simpa using hfu) (by simpa only [one_pow] using hgu)
       hb0.le (hpos p hnp).le hx.le hy.le hz (by simpa only [one_mul] using h1)
       (by simpa only [one_pow,one_mul] using hj0)
       (by rw [one_pow,one_mul];linarith only [hj0,hy])
       (by rw [one_pow,one_mul];linarith only [hj0,hx])
     simp only [one_pow,one_mul] at hj
     have hh := hi' (p-1)
     rw [show p-1+4=p+3 by omega,show p-1+3=p+2 by omega,
         show p-1+2=p+1 by omega,show p-1+1=p by omega] at hh
     have hg := hj (by
        unfold E F G at *
        intro h
        linarith only [hh (by linarith only [h,hgb])]) (by
        unfold E F G
        intro h
        linarith only [hi' p (by linarith only [h])]) (by
        rcases (show q=p+3 ∨ q=p+4 by omega) with rfl|rfl
        · exact Or.inl hnq
        exact Or.inr hnq)
     rcases (show q=p+3 ∨ q=p+4 by omega) with rfl|rfl
     · rw [show p+3-1=p+2 by omega]
       refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hg.1,hg.2,hj0,hx,hb0]
     rw [show p+4-1=p+3 by omega]
     refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hg.1,hg.2,hb0]
   have heq : q=p+5 ∨ q=p+6 := by omega
   have hj := lowerWindow E F G (B) (f p) (-f (p+1)) (f (p+2)) (f (p+3)) (f (p+4)) (f (p+5))
     (f (p+6)) (f (p+7)) (by unfold E pairSum; positivity) (by unfold F cubicSum; positivity)
     (by unfold G; positivity) he' hef hfu hgu hb0 (hpos p hnp).le hx.le hy.le
     (hnn (p+2) (by omega) (by omega)) (hnn (p+3) (by omega) (by omega))
     (hnn (p+4) (by omega) (by omega)) h1 hj0
   suffices hh : 10*f (p+3) ≤ B ∧ 10*f (p+4) ≤ B ∧ 10*f (p+5) ≤ B ∧ 10*f (p+6) ≤ B by
       refine ⟨hh.1,hh.2.1,?_⟩
       rcases heq with rfl|rfl
       · exact ⟨hh.2.1,hh.2.2.1⟩
       · exact hh.2.2
   apply hj
   · have hh := hi' (p-1)
     rw [show p-1+4=p+3 by omega,show p-1+3=p+2 by omega,
       show p-1+2=p+1 by omega,show p-1+1=p by omega] at hh
     unfold E F G
     unfold G at hgb
     intro h
     linarith only [hh (by linarith only [h,hgb])]
   · have hh := hi' p
     unfold E F G
     intro h
     linarith only [hh (by linarith only [h])]
   · have hh := hi' (p+1)
     unfold E F G
     intro h
     linarith only [hh (by linarith only [h])]
   · exact hi' (p+2)
   · rcases heq with rfl|rfl
     · exact Or.inl hnq
     · exact Or.inr hnq
  exact hw

end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 700000 in
theorem lowerFarUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : q=p+5 ∨ q=p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    5*(A^(q-p)) i i ≤ 1 := by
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
  obtain ⟨h1,h2,h3,hj0⟩ := tight_local ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd
  change 6*f p ≤ R*f (p-1) at h1
  change 16*(-f (p+1)) ≤ R^2*f (p-1) at h2
  change 16*f (p+2) ≤ R^3*f (p-1) at h3
  have hb0 : 0 < f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*f (p-1) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  obtain ⟨hz,hw,hq1,hq2⟩ := recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p)
    hq ⟨by omega,by omega⟩ hnp hnq a b c d u hab hac had hbc hbd hcd hua hub huc hud hu
    hsum _ hb0 hb0.le h1 hj0
  have hqm : 10*f (q-2) ≤ f (p-1) := by
    rcases (show q-2=p+3 ∨ q-2=p+4 by omega) with e|e
    · rw [e]; exact hz
    rw [e]; exact hw
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₁ := pair (p-2)
  have he₂ := pair (p-1)
  have he₃ := pair (q-2)
  have he₄ := pair (q-1)
  rw [show p-2+1=p-1 by omega] at he₁
  rw [show p-1+1=p by omega] at he₂
  rw [show q-2+1=q-1 by omega] at he₃
  rw [show q-1+1=q by omega] at he₄
  change 0 ≤ f (p-2) at hn
  have push (k : ℕ) (hk : k ≤ p) :
      (A^(q-p)) i i * (A^(p-k)) i j ≤ (A^(q-k)) i j := by
    rw [show q-k=(q-p)+(p-k) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^(q-p)) i r*(A^(p-k)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  rcases le_total s 1 with hl'|hl'
  · have hy' : f (p-1) ≤ (A^(p-2)) i j := by linarith only [he₁,mul_nonneg hs.le hn]
    apply le_of_mul_le_mul_right _ hb0
    linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push 2 (by omega),
      he₃,hq1,mul_le_mul_of_nonneg_left hqm hs.le,mul_le_mul_of_nonneg_right hl' hb0.le]
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  apply le_of_mul_le_mul_right _ (mul_pos hs hb0)
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha (q-p) i i),push 1 (by omega),
    he₄,hq2,mul_le_mul_of_nonneg_left hq1 hs.le,mul_le_mul_of_nonneg_right hl' hb0.le]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
theorem lowerFar {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : q=p+5 ∨ q=p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    5*(A^(q-p)) i i ≤ (l a+l b+l c+l d)^(q-p) := by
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
  have hw := lowerFarUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change 5*((r • A)^(q-p)) i i ≤ 1 at hw
  rw [smul_pow, Matrix.smul_apply,smul_eq_mul] at hw
  unfold r at hw
  rw [inv_pow,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (pow_pos hr _)] at hw
  change 5*(A^(q-p)) i i ≤ R^(q-p)
  linarith only [hw,pow_pos hr (q-p)]
end NLA.Statements.MF15
namespace NLA.Statements.MF15
open Finset Matrix
theorem far_cost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : q=p+5 ∨ q=p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    4*(A^(q-p)) i i ≤ (l a+l b+l c+l d)^(q-p) := by
  have h := lowerFar ha hd hl hs i j hp hq huq hnp hnq a b c d u
    hab hac had hbc hbd hcd hua hub huc hud hu
  linarith only [h,powers_nn ha (q-p) i i]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix

theorem pair_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (a b : ι) (h : a ≠ b) (hn : ∀ k, k ≠ a → k ≠ b → 0 ≤ f k) :
    f a + f b ≤ ∑ k, f k := by
  rw [← sum_pair h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
    intro k _ hk
    simp at hk
    exact hn _ hk.1 hk.2)

end NLA.Statements.MF15
