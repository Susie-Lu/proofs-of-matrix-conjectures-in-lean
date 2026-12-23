import IE24Planar.Run
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric

/-- Incoming minus outgoing face mass. -/
def imbalance (p : Pt h Ω) := a h Ω p - 2*outMass p

/-- Sum over predecessors of the incoming weight times the fraction going to other successors. -/
def injected (p : Pt h Ω) :=
  ∑ q, forward q p * (outMass q-forward q p) / outMass q

/-- Positive directed edges have physical length h in the sup metric. -/
lemma forward_dist (hh : 0 < h) {q p : Pt h Ω} (hw : 0 < forward q p) :
    dist (posn h q.val) (posn h p.val) = h := by
  have ht : 0 < w h Ω q.val p.val := by
    rw [← forward_add_reverse]; exact add_pos_of_pos_of_nonneg hw (forward_nonneg hh _ _)
  have h1 (z : ℤ × ℤ) : dist (posn h z) (posn h (z+(1,0))) = h := by
    simp [posn,Prod.dist_eq,add_mul,abs_of_pos hh,hh.le]
  have h2 (z : ℤ × ℤ) : dist (posn h z) (posn h (z+(0,1))) = h := by
    simp [posn,Prod.dist_eq,add_mul,abs_of_pos hh,hh.le]
  unfold w at ht
  split_ifs at ht with h3 h4 h5 h6
  · rw [h3]; exact h1 _
  · rw [h4,dist_comm]; exact h1 _
  · rw [h5]; exact h2 _
  · rw [h6,dist_comm]; exact h2 _
  · exact False.elim (lt_irrefl _ ht)

/-- A predecessor surplus of at least vs gives (1+v)J ≥ vw + rw(s−w)/s on a positive edge. -/
lemma barrier_atom {s w e v : ℝ} (hw : 0 < w) (hs : w ≤ s) (he : 0 < e)
    (hk : v*s ≤ e-s) (hr : r < 1) :
    v*w + r*(w*(s-w)/s) ≤ (1+v)*(w/e*(e-s+r*(s-w))) := by
  have hs' := hw.trans_le hs
  have hl : 0 ≤ s-r*(s-w) := by linarith [mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr hs)]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hk) hl,
    mul_nonneg hw.le (mul_nonneg (sub_nonneg.mpr hk) hl)]

/-- Under the imbalance and injection bounds a common surplus ratio v grows by r/24 if v² ≤ r/12. -/
lemma Run.increase (g : Run h Ω r e) (p : Pt h Ω) (hd : 0 ≤ imbalance p)
    (hb : outMass p ≤ 6 * injected p) {v : ℝ} (hv : 0 ≤ v) (hv' : v^2 ≤ r/12)
    (ih : ∀ q, 0 < forward q p → v*outMass q ≤ e q - outMass q) :
    (v+r/24)*outMass p ≤ e p-outMass p := by
  have ht (q) : v * forward q p + r*(forward q p*(outMass q-forward q p)/outMass q) ≤
      (1+v)*injTerm r e q p := by
    rcases (forward_nonneg g.mesh q p).eq_or_lt with hz|hw
    · simp [injTerm,← hz]
    exact barrier_atom hw (forward_le_outMass g.mesh q p) (g.pivot_positive q) (ih q hw) g.small
  have hi := sum_le_sum (s := univ) fun q _ => ht q
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hi
  have hi' : v*(∑ q,forward q p) + r*injected p ≤ (1+v)*(e p-outMass p) :=
    hi.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr
      (surplus_step g.mesh g.pos (.inl g.scheme) p (fun q _ => g.outMass_le_pivot q))) (by positivity))
  rw [imbalance,a_eq] at hd
  have hw : v ≤ 1 := by nlinarith [g.small]
  have hx : (1+v)*(v+r/24) ≤ v+r/6 := by linarith [mul_le_mul_of_nonneg_left hw g.pos.le,g.pos]
  apply le_of_mul_le_mul_left _ (show 0 < 1+v by positivity)
  linarith only [hi',mul_le_mul_of_nonneg_right hx (outMass_nonneg g.mesh p),
    mul_le_mul_of_nonneg_left hb g.pos.le,mul_nonneg hv hd]

/-- On a good ball of radius nh the surplus is at least nr/24 times the outgoing mass within the
square bound. -/
lemma Run.iterate (g : Run h Ω r e) (n : ℕ) (p : Pt h Ω)
    (hn : ((n:ℝ)*r/24)^2 ≤ r/12)
    (good : ∀ q : Pt h Ω, dist (posn h q.val) (posn h p.val) ≤ n*h →
      0 ≤ imbalance q ∧ outMass q ≤ 6*injected q) :
    (n:ℝ)*r/24*outMass p ≤ e p-outMass p := by
  induction n generalizing p with
  | zero => simpa using sub_nonneg.mpr (g.outMass_le_pivot p)
  | succ n ih =>
    have hp := good p (by have := g.mesh; rw [dist_self]; positivity)
    push_cast at hn good ⊢
    have hn' : ((n:ℝ)*r/24)^2 ≤ r/12 := by
      have hr := g.pos
      exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn
    rw [show ((n:ℝ)+1)*r/24 = n*r/24+r/24 by ring]
    apply g.increase p hp.1 hp.2 (by have := g.pos; positivity) hn'
    intro q hq
    apply ih q hn'
    intro u hu
    apply good
    linarith [forward_dist g.mesh hq,dist_triangle (posn h u.val) (posn h q.val) (posn h p.val)]

/-- Radius shortened so the iterated surplus ratio stays below the square-root threshold. -/
def barrierRadius (c R : ℝ) := min R (24/Real.sqrt (12*c))

/-- Good backward neighborhoods force surplus divided by pivot to be at least c times the shortened
radius times h/96. -/
lemma barrier (c R : ℝ) (hc : 0 < c) (hR : 0 < R) (g : Run h Ω (c*h^2) e)
    (ht : h < barrierRadius c R / 2) (p : Pt h Ω)
    (good : ∀ q : Pt h Ω, dist (posn h q.val) (posn h p.val) ≤ R →
      0 ≤ imbalance q ∧ outMass q ≤ 6*injected q) :
    c * barrierRadius c R / 96 * h ≤ (e p-outMass p)/e p := by
  have hh := g.mesh
  let m := ⌊barrierRadius c R/h⌋₊
  have hrad : 0 < barrierRadius c R := by unfold barrierRadius; positivity
  have hm : m*h ≤ barrierRadius c R := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have hm' : barrierRadius c R/2 ≤ m*h := by
    have ht' : barrierRadius c R/h < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hh).mp ht']
  have hsq : (m*h)^2 * (12*c) ≤ (24:ℝ)^2 := by
    have hle := (le_div_iff₀ (by positivity : 0 < Real.sqrt (12*c))).mp
      (hm.trans (min_le_right _ _))
    have hle' := pow_le_pow_left₀ (by positivity) hle 2
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at hle'
  let v := (m:ℝ)*(c*h^2)/24
  have hv : v^2 ≤ c*h^2/12 := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ c*h^2)]
  have hk := g.iterate m p hv (fun q hq => good q (hq.trans (hm.trans (min_le_left _ _))))
  have hv1 : v ≤ 1 := by nlinarith [g.small]
  have hlow : c*barrierRadius c R/96*h ≤ v/2 := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ c*h)]
  apply hlow.trans
  rw [le_div_iff₀ (g.pivot_positive p)]
  change v*outMass p ≤ _ at hk
  linarith only [hk,mul_le_mul_of_nonneg_right hv1 (sub_nonneg.mpr (g.outMass_le_pivot p))]
end NLA.Statements.IE24Planar
end
