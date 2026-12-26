import MF15Proof.ReturnMoments

/-! Reduce long returns to inequalities for successive differences.
Bound the contribution of omitted rows in a compressed recurrence. -/

namespace NLA.Statements.MF15
set_option maxHeartbeats 1600000 in
lemma returnCoeff8 {a b c d σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < σ) :
    let R := a+b+c+d
    let E := a*b+a*c+a*d+b*c+b*d+c*d
    let F := a*b*c+a*b*d+a*c*d+b*c*d
    let G := a*b*c*d
    let A := R+σ
    let B := E+σ*R
    let C := F+σ*E
    let D := G+σ*F
    A*C ≤ B^2 ∧ A*D ≤ B*C := by
  dsimp only
  constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

lemma returnPoly8 {R σ E F G : ℝ} (hr : 0 < R) (hs : 0 < σ) (hsr : R/4 ≤ σ)
    (he : E ≤ 3*R^2/8) (hf : F ≤ R^3/16) (hg : G ≤ R^4/256)
    (_he0 : 0 ≤ E) (hf0 : 0 ≤ F) (hg0 : 0 ≤ G) :
    0 < (R+σ)^2-2*(E+σ*R) ∧
    12*(E+σ*R)*(G+σ*F) ≤ ((R+σ)^2-2*(E+σ*R))*R^4 ∧
    R^4+12*(G+σ*F) ≤ (R+σ)*R^3 := by
  have hh : G+σ*F ≤ R^4/256+σ*(R^3/16) :=
    add_le_add hg (mul_le_mul_of_nonneg_left hf hs.le)
  have h1 : R^2/4+σ^2 ≤ (R+σ)^2-2*(E+σ*R) := by linarith only [he]
  refine ⟨lt_of_lt_of_le (by positivity) h1,?_,?_⟩
  · have h2 := mul_le_mul (add_le_add_left he (σ*R)) hh (by positivity) (by positivity)
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le 4),
      mul_nonneg (sq_nonneg (32*σ-21*R)) (pow_nonneg hr.le 4),pow_pos hr 6]
  linarith only [hh,mul_le_mul_of_nonneg_right hsr (pow_nonneg hr.le 3),pow_pos hr 4,mul_pos hs (pow_pos hr 3)]
end NLA.Statements.MF15

namespace NLA.Statements.MF15
lemma returnSteps8 {a b c d x y z v w u l m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : v < 0) (hw : 0 ≤ w)
    (hu : u < 0 ∨ l < 0 ∨ m < 0)
    {e : ℝ} (he : 0 ≤ e)
    (h1 : 0 ≤ u-a*w+b*v-c*z+d*y-e*x)
    (h2 : 0 ≤ l-a*u+b*w-c*v+d*z-e*y)
    (h3 : 0 ≤ m-a*l+b*u-c*w+d*v-e*z)
    (hB : a*c ≤ b^2) (hC : a*d ≤ b*c)
    {R : ℝ} (hr : 0 < R) (ht : 0 < a^2-2*b)
    (hbd : 12*b*d ≤ (a^2-2*b)*R^4)
    (hf : R^4+12*d ≤ a*R^3) :
    12*u ≤ R^4*y ∧ 12*w ≤ R^3*y := by
  have h4 : a*w ≤ u+b*v-c*z+d*y := by linarith only [h1,mul_nonneg he hx]
  have h5 : 12*u ≤ R^4*y := by
    rcases lt_or_ge u 0 with hn|hn
    · exact (show 12*u ≤ 0 by linarith only [hn]).trans (by positivity)
    have h6 : a*l ≤ b*u := by
      rcases hu with h|h|h
      · exact False.elim (h.not_ge hn)
      · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h.le).trans (mul_nonneg hb.le hn)
      linarith only [h3,h,mul_nonneg hc.le hw,mul_neg_of_pos_of_neg hd hv,mul_nonneg he hz]
    have h7 : a*u ≤ l+b*w-c*v+d*z := by linarith only [h2,mul_nonneg he hy]
    have h8 : (a^2-2*b)*u ≤ b*d*y := by
      linarith only [mul_le_mul_of_nonneg_left h4 hb.le,mul_le_mul_of_nonneg_left h7 ha.le,
        h6,mul_le_mul_of_nonpos_right hB hv.le,mul_le_mul_of_nonneg_right hC hz]
    apply le_of_mul_le_mul_left _ ht
    linarith only [h8,mul_le_mul_of_nonneg_right hbd hy]
  refine ⟨h5,le_of_mul_le_mul_left ?_ ha⟩
  linarith only [h4,h5,mul_neg_of_pos_of_neg hb hv,mul_nonneg hc.le hz,
    mul_le_mul_of_nonneg_right hf hy]
end NLA.Statements.MF15

namespace NLA.Statements.MF15
lemma returnExpand8 {R σ a b c d : ℝ} {f : ℕ → ℝ} (hR : R = a+b+c+d)
    (n : ℕ) (h5 : 0 ≤ diff4 a b c d f (n+1) - σ * diff4 a b c d f n) :
    0 ≤ f (n+5)-(R+σ)*f (n+4)+(a*b+a*c+a*d+b*c+b*d+c*d+σ*R)*f (n+3)-
      (a*b*c+a*b*d+a*c*d+b*c*d+σ*(a*b+a*c+a*d+b*c+b*d+c*d))*f (n+2)+
      (a*b*c*d+σ*(a*b*c+a*b*d+a*c*d+b*c*d))*f (n+1)-σ*(a*b*c*d)*f n := by
  rw [hR]
  unfold diff4 dropTerm at h5
  linear_combination h5

set_option maxHeartbeats 1000000 in
lemma returnCombined8 {R σ a b c d : ℝ} {f : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hR : R = a+b+c+d) (hσ : R/4 ≤ σ) (n : ℕ)
    (h5 : ∀ k, 0 ≤ diff4 a b c d f (k+1) - σ * diff4 a b c d f k)
    (hn : 0 ≤ f n) (h1 : 0 ≤ f (n+1)) (h2 : 0 ≤ f (n+2))
    (h3 : f (n+3) < 0) (h4 : 0 ≤ f (n+4))
    (hret : f (n+5) < 0 ∨ f (n+6) < 0 ∨ f (n+7) < 0) :
    12*f (n+5) ≤ R^4*f (n+1) ∧ 12*f (n+4) ≤ R^3*f (n+1) := by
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
  obtain ⟨ht,hbd,hf⟩ := returnPoly8 hr hs hσ he hF hG he0 hf0 hg0
  obtain ⟨hB,hC⟩ := returnCoeff8 ha hb hc hd hs
  rw [← hR] at hB hC
  exact returnSteps8 (add_pos hr hs) (show 0 < E+σ*R by positivity)
    (show 0 < F+σ*E by unfold E; positivity)
    (show 0 < G+σ*F by unfold F; positivity)
    hn h1 h2 h3 h4 hret (mul_nonneg hs.le hg0)
    (returnExpand8 hR n (h5 n)) (returnExpand8 hR (n+1) (h5 (n+1)))
    (returnExpand8 hR (n+2) (h5 (n+2))) hB hC hr ht hbd hf
end NLA.Statements.MF15

namespace NLA.Statements.MF15

lemma quintMoment8 {a b c d : ℝ} (ha : 0 < a)
    (hx : 5*b ≤ 2*a^2) (hy : a*b-8/25*a^3 ≤ c) (hz : 4*d ≤ a*c) :
    b*(a^2-b)-a*c+d ≤ 2*(a*(a*(a^2-b)-a*b+c)-(b*(a^2-b)-a*c+d)) := by
  linarith only [hz,mul_le_mul_of_nonneg_left hy ha.le,
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*a^2-5*b from sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hx (sq_nonneg a),pow_pos ha 4]

set_option maxHeartbeats 1800000 in
lemma quintBounds8 {p q r t u : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    let a := p+q+r+t+u
    let b := p*q+p*r+p*t+q*r+q*t+r*t+u*(p+q+r+t)
    let c := p*q*r+p*q*t+p*r*t+q*r*t+u*(p*q+p*r+p*t+q*r+q*t+r*t)
    let d := p*q*r*t+u*(p*q*r+p*q*t+p*r*t+q*r*t)
    let e := u*(p*q*r*t)
    5*b ≤ 2*a^2 ∧ a*b-8/25*a^3 ≤ c ∧ 4*d ≤ a*c ∧ e ≤ a*d ∧
    0 ≤ b*(a^2-b)-a*c+d ∧ 0 ≤ 2*(a*(a^2-b)-a*b+c)-(a*b-c) := by
  intro a b c d e
  have hh {x : ℝ} (hx : 0 < x) : 0 ≤ (x-a/5)^2*(x+2*a/5) := by
    have ha : 0 < a := by unfold a; positivity
    positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold a b
    linarith only [sq_nonneg (p-q),sq_nonneg (p-r),sq_nonneg (p-t),sq_nonneg (p-u),
      sq_nonneg (q-r),sq_nonneg (q-t),sq_nonneg (q-u),sq_nonneg (r-t),sq_nonneg (r-u),sq_nonneg (t-u)]
  · have hh' := add_nonneg (add_nonneg (add_nonneg (add_nonneg (hh hp) (hh hq)) (hh hr)) (hh ht)) (hh hu)
    unfold a b c
    unfold a at hh'
    linarith only [hh']
  all_goals
    rw [← sub_nonneg]; dsimp only [a,b,c,d,e]; ring_nf; positivity

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma quintSigns8 {p q r t u : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    let a := p+q+r+t+u
    let b := p*q+p*r+p*t+q*r+q*t+r*t+u*(p+q+r+t)
    let c := p*q*r+p*q*t+p*r*t+q*r*t+u*(p*q+p*r+p*t+q*r+q*t+r*t)
    let d := p*q*r*t+u*(p*q*r+p*q*t+p*r*t+q*r*t)
    let e := u*(p*q*r*t)
    let n := b*(a^2-b)-a*c+d
    0 ≤ n*b+a*(a*d-e-(a^2-b)*c) ∧ a*((a^2-b)*d-a*e) ≤ n*c ∧
    0 ≤ (a*b-c)*b+a*d-a^2*c ∧ a^2*d ≤ (a*b-c)*c := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · ring_nf; positivity
  · rw [← sub_nonneg]; ring_nf; positivity
  · ring_nf; positivity
  rw [← sub_nonneg]
  ring_nf
  positivity
end NLA.Statements.MF15

namespace NLA.Statements.MF15

set_option maxHeartbeats 1000000 in
lemma quintSteps8 {a b c d e x y z v w u l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : v < 0) (hw : 0 ≤ w)
    (hu : 0 ≤ u)
    (h1 : 0 ≤ u-a*w+b*v-c*z+d*y-e*x)
    (h2 : 0 ≤ l-a*u+b*w-c*v+d*z-e*y)
    (h3 : 0 ≤ m-a*l+b*u-c*w+d*v-e*z)
    (h4 : 0 ≤ n-a*m+b*l-c*u+d*w-e*v)
    (hB : a*c ≤ b^2)
    (hD : 5*b ≤ 2*a^2) (hE : 4*d ≤ a*c) (hF : e ≤ a*d)
    (hN : 0 ≤ b*(a^2-b)-a*c+d)
    (hJ : 0 ≤ 2*(a*(a^2-b)-a*b+c)-(a*b-c))
    (hK : b*(a^2-b)-a*c+d ≤ 2*(a*(a*(a^2-b)-a*b+c)-(b*(a^2-b)-a*c+d)))
    (hV : 0 ≤ (b*(a^2-b)-a*c+d)*b+a*(a*d-e-(a^2-b)*c))
    (hZ : a*((a^2-b)*d-a*e) ≤ (b*(a^2-b)-a*c+d)*c)
    (hv7 : 0 ≤ (a*b-c)*b+a*d-a^2*c) (hz7 : a^2*d ≤ (a*b-c)*c) :
    (l < 0 → 3*a*w ≤ 5*d*y) ∧
    (m < 0 ∨ n < 0 → u ≤ 2*d*y ∧ a*w ≤ 3*d*y) ∧
    (n < 0 → 3*l ≤ 2*a*u) := by
  have hw' : a*w ≤ u+b*v-c*z+d*y := by linarith only [h1,mul_nonneg he.le hx]
  have hu' : a*u ≤ l+b*w-c*v+d*z := by linarith only [h2,mul_nonneg he.le hy]
  have hl' : a*l ≤ m+b*u-c*w+d*v := by linarith only [h3,mul_nonneg he.le hz]
  have hab : c ≤ a*b := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hB,mul_le_mul_of_nonneg_left hD hb.le,sq_nonneg b]
  have hH : 0 < a^2-b := by linarith only [hD,hb]
  have hj : 0 < a*(a^2-b)-a*b+c := by
    linarith only [mul_le_mul_of_nonneg_left hD ha.le,mul_pos ha hb,hc]
  have hl (hn : n < 0) :
      (a^2-b)*l ≤ (a*b-c)*u-(a*c-d)*w+(a*d-e)*v-a*e*z := by
    linarith only [h4,hn,mul_nonneg he.le hz, mul_nonneg ha.le (show 0 ≤ m-a*l+b*u-c*w+d*v-e*z from h3)]
  refine ⟨?_,?_,?_⟩
  · intro h
    have H : (a^2-b)*w ≤ a*d*y := by
      linarith only [mul_le_mul_of_nonneg_left hw' ha.le,hu',h,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hv.le,
        mul_nonneg (show 0 ≤ a*c-d by linarith only [hE,hd]) hz]
    apply le_of_mul_le_mul_left _ ha
    linarith only [H,mul_le_mul_of_nonneg_right hD hw]
  · intro hup
    suffices hs : u ≤ 2*d*y from ⟨hs,by linarith only [hs,hw',mul_neg_of_pos_of_neg hb hv,mul_nonneg hc.le hz]⟩
    rcases hup with hm|hn
    · have H : (a*(a^2-b)-a*b+c)*u ≤ (a*b-c)*d*y := by
        linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg a),
          mul_le_mul_of_nonneg_left hl' ha.le,mul_neg_of_pos_of_neg ha hm,
          mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hab),
          mul_nonpos_of_nonneg_of_nonpos hv7 hv.le,mul_le_mul_of_nonneg_right hz7 hz]
      apply le_of_mul_le_mul_left _ hj
      linarith only [H,mul_nonneg hJ (mul_nonneg hd.le hy)]
    have hk : 0 < a*(a*(a^2-b)-a*b+c)-(b*(a^2-b)-a*c+d) := by
      linarith only [hK,mul_pos ha hj]
    have H : (a*(a*(a^2-b)-a*b+c)-(b*(a^2-b)-a*c+d))*u ≤
        (b*(a^2-b)-a*c+d)*d*y := by
      linarith only [mul_le_mul_of_nonneg_left (hl hn) ha.le,
        mul_le_mul_of_nonneg_left hu' (mul_pos ha hH).le,
        mul_le_mul_of_nonneg_left hw' hN,mul_nonpos_of_nonneg_of_nonpos hV hv.le,
        mul_le_mul_of_nonneg_right hZ hz]
    apply le_of_mul_le_mul_left _ hk
    linarith only [H,mul_le_mul_of_nonneg_right hK (mul_nonneg hd.le hy)]
  intro hn
  apply le_of_mul_le_mul_left _ hH
  linarith only [hl hn,mul_nonneg (mul_pos ha he).le hz,mul_nonneg (show 0 ≤ a*c-d by linarith only [hE,hd]) hw,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hF) hv.le,mul_nonneg hc.le hu,
    mul_le_mul_of_nonneg_right hD (mul_nonneg ha.le hu)]
end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}

theorem dipLoopDiff8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) {s : ℝ} (hs : 0 < s) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (v : Fin 6) (hv' : ((((univ.erase a).erase b).erase c).erase d).erase u = {v})
    (m : ℕ) :
    let g := diff4 (l a) (l b) (l c) (l d) (fun k => lev S l s (k+1) i j)
    0 ≤ g (m+1) - l v * g m := by
  let f := fun k => lev S l s (k+1) i j
  let z := fun r => (S i r * S⁻¹ r j) * (l r / (s+l r))
  have hf (k : ℕ) : f k = ∑ r ∈ univ, z r*l r^k := by
    unfold f lev z
    rw [spec_apply]
    apply sum_congr rfl
    intro r _
    ring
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
    · have hz : 0 ≤ z u := mul_nonneg (lead_pos ha hd hl i j u hm)
        (div_nonneg (hl u).le (add_pos hs (hl u)).le)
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
open Matrix Finset

lemma omittedStep (W : Eight) {R ρ : ℝ} (h : W.Spectral R ρ)
    (P : Finset (Fin 6)) {k : ℕ} (hk : 2 ≤ k)
    (hr : ∀ j ∈ W.N k, j ∉ P → ∃ q, k < q ∧ j ∈ W.N q)
    (i : Fin 6) :
    16*W.s*(∑ j ∈ P, W.A i j * lev W.S W.l W.s (k+1) j W.j) ≤
      16*W.s*lev W.S W.l W.s (k+2) i W.j +
        R^2*(∑ j ∈ Pᶜ, W.A i j * (W.A^(k-1)) j W.j) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have cost (j : Fin 6) (hj : j ∈ Pᶜ) :
      16*W.s*(-lev W.S W.l W.s (k+1) j W.j) ≤ R^2*(W.A^(k-1)) j W.j := by
    by_cases hn : j ∈ W.N k
    · obtain ⟨q,hq,hj'⟩ := hr j hn (mem_compl.mp hj)
      rw [hR]
      exact small_loss W.ha W.hd W.hl W.hs j W.j hk hq (W.inN.mp hn) (W.inN.mp hj')
        a b c d hab hac had hbc hbd hcd
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity [W.hs.le])
      (neg_nonpos.mpr (le_of_not_gt fun he => hn (W.inN.mpr he))))
      (mul_nonneg (sq_nonneg _) (powers_nn W.ha _ _ _))
  have hh := sum_le_sum (s:=Pᶜ) fun j hj =>
    mul_le_mul_of_nonneg_left (cost j hj) (W.ha i j)
  simp_rw [mul_left_comm (W.A i _) (16*W.s),mul_left_comm (W.A i _) (R^2),mul_neg,
    sum_neg_distrib,← mul_sum] at hh
  rw [lev_next W.hd W.s (k+1),Matrix.mul_apply,← sum_add_sum_compl P]
  linarith only [hh]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma coupledGain {R ρ D : ℝ} (h : W.Spectral R ρ) {m : ℕ} {v x : Fin 6}
    (hv : v ∈ W.N (m+1)) (h1 : (W.N (m+1)).card ≤ 1)
    (hx : x ≠ v) (hd : ρ+D ≤ W.A x x+W.A v v) (hbD : R/4 ≤ D)
    (hall : ∀ r ∈ W.N (m+2), r ≠ x → ∃ q, m+2 < q ∧ r ∈ W.N q) :
    D*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+3) v := by
  have hD : 0 ≤ D := by linarith only [hbD,h.pos]
  let a := W.A x x
  let b := W.A v v
  let V := -W.col8 (m+1) v
  have hp : 0 < V := neg_pos.mpr (W.inN.mp hv)
  have ha : 0 ≤ a := W.ha _ _
  have hb : 0 ≤ b := W.ha _ _
  have hsp := W.hs
  have hc : W.A v x*W.A x v ≤ a*(b-D) := by
    unfold a b
    linarith only [W.two_sum h hx,mul_le_mul_of_nonneg_left hd (by linarith only [h.rho] : 0 ≤ ρ),mul_le_mul_of_nonneg_right (h.diag x) hD]
  have hlow : a*W.col8 (m+1) x-W.A x v*V ≤ W.col8 (m+2) x := by
    rw [sub_eq_add_neg,← mul_neg,show -V = W.col8 (m+1) v from neg_neg _]
    exact W.only_lower hv h1 hx
  have hpair (r) : W.col8 (m+2) r + W.s*W.col8 (m+1) r = (W.A^(m+2)) r W.j :=
    lev_pair W.hd W.hs (m+2) r W.j
  have hl : -((b-D)*W.s*V) ≤ W.A v x*W.col8 (m+2) x := by
    have hz : -(W.s*W.A x v*V) ≤ (a+W.s)*W.col8 (m+2) x := by
      linarith only [mul_le_mul_of_nonneg_left hlow hsp.le,
        congrArg (fun z => a*z) (hpair x),mul_nonneg ha (powers_nn W.ha (m+2) x W.j)]
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hsp)
    linarith only [mul_le_mul_of_nonneg_left hz (W.ha v x),
      mul_le_mul_of_nonneg_right hc (mul_pos hsp hp).le,mul_nonneg (mul_nonneg (by unfold b; linarith only [hd,h.diag x] : 0 ≤ b-D) (sq_nonneg W.s)) hp.le]
  let F := fun r => W.A v r*(W.col8 (m+2) r+b*(W.A^(m+1)) r W.j)
  have hsum : F v+F x ≤ ∑ r, F r := by
    refine pair_lower F v x hx.symm fun r _ hr => mul_nonneg (W.ha _ _) ?_
    by_cases hn : r ∈ W.N (m+2)
    · obtain ⟨q,hq,hq'⟩ := hall r hn hr
      have hr0 : r ∉ W.N m := fun hm => (W.inN.mp hm).not_ge
        (no_third W.ha W.hd W.hl W.hs (W.inN.mp hn) (W.inN.mp hq') hq.ne m (by omega) (by omega))
      exact W.highBackLoss h hb hn hr0 (.inr ⟨by unfold b; linarith only [hd,h.diag x,hbD],q,hq,hq'⟩)
    exact add_nonneg (le_of_not_gt fun ht => hn (W.inN.mpr ht))
      (mul_nonneg hb (powers_nn W.ha _ _ _))
  have he : ∑ r, F r = W.col8 (m+3) v+b*(W.A^(m+2)) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) b,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  unfold F at hsum
  change b*(_+_)+_ ≤ _ at hsum
  have he' : W.col8 (m+2) v = (W.A^(m+2)) v W.j + W.s*V := by
    unfold V
    linarith only [hpair v]
  change D*(W.s*V) ≤ _
  linarith only [hsum,hl,congrArg (fun z => b*z) he',
    mul_nonneg (sq_nonneg b) (powers_nn W.ha (m+1) v W.j),
    mul_nonneg (W.ha v x) (mul_nonneg hb (powers_nn W.ha (m+1) x W.j))]

lemma growEdge {i u : Fin 6} {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ W.A u u) (k : ℕ) :
    W.A i u*d^k ≤ (W.A^(k+1)) i u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ d,← mul_assoc,pow_succ W.A (k+1),Matrix.mul_apply]
    exact (mul_le_mul ih hu hd (powers_nn W.ha _ _ _)).trans
      (single_le_sum (f:=fun j => (W.A^(k+1)) i j*W.A j u)
        (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u))

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

lemma closeWindow (E F G b a x y z w h t : ℝ)
    (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) (he' : E ≤ 3/8)
    (hf' : 16*F ≤ 1) (hg' : 256*G ≤ 1)
    (hb : 0 < b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ha' : 6*a ≤ b) (hj : 16*(y+x) ≤ b)
    (h1 : 0 < z-y-E*x-F*a → 0 < w-z+E*y+F*x+G*a)
    (h2 : 0 < w-z+E*y+F*x+G*a → 0 < h-w+E*z-F*y-G*x)
    (h3 : 0 < h-w+E*z-F*y-G*x → 0 < t-h+E*w-F*z+G*y)
    (hn : h < 0 ∨ t < 0) : z ≤ 8/100*b ∧ w ≤ 8/100*b := by
  by_cases h6 : 0 < w-z+E*y+F*x+G*a
  · have h7 := h2 h6
    have hz' : z ≤ w+3/8*y+x/16+a/256 := by
      linarith only [h6,mul_le_mul_of_nonneg_right he' hy,
        mul_le_mul_of_nonneg_right hf' hx,mul_le_mul_of_nonneg_right hg' ha]
    have hw' : 5/8*w ≤ 3/8*z+y/256 := by
      have hhi : w ≤ h+3/8*z := by
        linarith only [h7,mul_nonneg hf hy,mul_nonneg hg hx,mul_le_mul_of_nonneg_right he' hz]
      rcases hn with hn|hn
      · linarith only [hn,hhi,hw,hy]
      linarith only [hn,h3 h7,hhi,mul_nonneg hf hz,mul_le_mul_of_nonneg_right he' hw,
        mul_le_mul_of_nonneg_right hg' hy]
    constructor <;> linarith only [hz',hw',ha',hj,hx,hb]
  have hz' : z ≤ 8/100*b := by
    linarith only [le_of_not_gt (mt h1 h6),hj,hx,ha',hb,
      mul_le_mul_of_nonneg_right he' hx,mul_le_mul_of_nonneg_right hf' ha]
  exact ⟨hz',by linarith only [le_of_not_gt h6,hz',mul_nonneg he hy,mul_nonneg hf hx,mul_nonneg hg ha]⟩

set_option maxHeartbeats 1300000 in
theorem uniformEntryUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    (A^(q-2)) i j ≤ 8/100*(1+s)*(A^(p-2)) i j := by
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
  change 6*f p ≤ R*(f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(f (p-1)) at h3
  have hb0 : 0 < f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have hnn (n : ℕ) (hn : p < n) (hn' : n < q) : 0 ≤ f (n+1) :=
    no_third ha hd hl hs hnp hnq hq.ne n hn.ne hn'.ne'
  let E := pairSum (l a) (l b) (l c) (l d)
  let F := cubicSum (l a) (l b) (l c) (l d)
  let G := l a*l b*l c*l d
  have hi := diff4_step ha hd hl hs i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu
  change ∀ m, 0 < diff4 (l a) (l b) (l c) (l d) f m →
    0 < diff4 (l a) (l b) (l c) (l d) f (m+1) at hi
  have hi' (m) := hi m
  unfold R at hsum
  simp only [diff4_apply,hsum,one_mul] at hi'
  obtain ⟨he',hef⟩ := four_sym _ _ _ _ ha' hb' hc' hd' hsum
  obtain ⟨hfu,hgu⟩ := sym_bounds _ _ _ _ ha' hb' hc' hd'
  rw [hsum,one_pow] at hfu hgu
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hgb : 0 ≤ G*f (p-1) := by unfold G; positivity

  have hw : f (p+3) ≤ 8/100*f (p-1) ∧ f (p+4) ≤ 8/100*f (p-1) := by
   apply closeWindow E F G _ (f p) (-f (p+1)) (f (p+2)) _ _ (f (p+5)) (f (p+6))
     (by unfold E pairSum; positivity) (by unfold F cubicSum; positivity)
     (by unfold G; positivity) he' hfu hgu hb0 (hpos p hnp).le hx.le hy.le
     (hnn (p+2) (by omega) (by omega)) (hnn (p+3) (by omega) (by omega)) h1 hj0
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

   · rcases (show q=p+4 ∨ q=p+5 by omega) with rfl|rfl
     · exact Or.inl hnq
     · exact Or.inr hnq
  have hqm : f (q-2) ≤ 8/100*f (p-1) := by
    rcases (show q-2=p+2 ∨ q-2=p+3 by omega) with e|e
    · rw [e]; linarith only [hj0,hx,hy]
    rw [e]; exact hw.1
  have hqm' : f (q-1) ≤ 8/100*f (p-1) := by
    rcases (show q-1=p+3 ∨ q-1=p+4 by omega) with e|e
    · rw [e]; exact hw.1
    rw [e]; exact hw.2
  have hn := no_third ha hd hl hs hnp hnq hq.ne (p-3) (by omega) (by omega)
  rw [show p-3+1=p-2 by omega] at hn
  have pair (m : ℕ) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₁ := pair (p-2)
  have he₃ := pair (q-2)
  rw [show p-2+1=p-1 by omega] at he₁
  rw [show q-2+1=q-1 by omega] at he₃
  change 0 ≤ f (p-2) at hn
  have hy' : f (p-1) ≤ (A^(p-2)) i j := by linarith only [he₁,mul_nonneg hs.le hn]
  linarith only [he₃, hqm', mul_le_mul_of_nonneg_left hqm hs.le,
    mul_le_mul_of_nonneg_left hy' (show 0 ≤ 8/100*(1+s) by positivity)]

theorem uniformEntry {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 3 ≤ p) (hq : p < q)
    (huq : p+4 ≤ q ∧ q ≤ p+5) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    let R := l a+l b+l c+l d
    (A^(q-2)) i j ≤ 8/100*(R+s)*R^(q-p-1)*(A^(p-2)) i j := by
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
  have hw := uniformEntryUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change ((r • A)^(q-2)) i j ≤ 8/100*(1+r*s)*((r • A)^(p-2)) i j at hw
  simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,r,inv_pow,← div_eq_inv_mul] at hw
  refine ((div_le_iff₀ (pow_pos hr _)).mp hw).trans_eq ?_
  rw [show q-2=(p-2)+(q-p-1)+1 by omega,pow_succ,pow_add]
  field_simp; ring

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma freshOne {m k : ℕ} {v : Fin 6} (hv : W.N m = {v}) (i : Fin 6) :
    -W.col8 (m+k) i ≤ (W.A^k) i v*(-W.col8 m v) := by
  let F := fun j => (W.A^k) i j*W.col8 m j
  have hh : F v ≤ ∑ j, F j := by
    rw [← sum_singleton (f:=F) v]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hn => hj ?_)
    rw [← hv]
    exact W.inN.mpr hn
  unfold F at hh
  rw [W.mixSum] at hh
  linarith only [hh]

lemma freshKeep {m k : ℕ} {v i t : Fin 6} (hv : W.N m = {v})
    (hi : i ∈ W.N (m+k)) (ht : t ≠ v) :
    (W.A^k) i t*W.col8 m t < (W.A^k) i v*(-W.col8 m v) := by
  have hh := pair_lower (fun j => (W.A^k) i j*W.col8 m j) t v ht (by
    intro j _ hj
    refine mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hn => hj ?_)
    have hm := W.inN.mpr hn
    rwa [hv,mem_singleton] at hm)
  rw [W.mixSum] at hh
  have hneg : W.col8 (m+k) i < 0 := W.inN.mp hi
  linarith only [hh,hneg]

end NLA.Statements.MF15.Eight
