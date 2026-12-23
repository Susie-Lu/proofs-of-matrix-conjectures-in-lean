import IE25ThreeD.Transfer
/-! # Nonlinear comparison for the inflow supersolution -/

noncomputable section
namespace NLA.Statements.IE25ThreeD

/-- For t between zero and one quarter, 192t⁴ and 10t² are at most one. -/
lemma tiny_pow {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    192*t^4 ≤ 1 ∧ 10*t^2 ≤ 1 := by
  constructor
  · linarith [pow_le_pow_left₀ ht hu 4]
  · linarith [pow_le_pow_left₀ ht hu 2]

/-- The cubic drift error 192x³t¹⁴ is bounded by x⁴ + t⁴⁰. -/
lemma damp_linear {t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) (hx : 0 ≤ x) :
    192*x^3*t^14 ≤ x^4+(t^20)^2 := by
  have ha : 192*t^14 ≤ t^10 := by
    linarith only [mul_le_mul_of_nonneg_right (tiny_pow ht hu).1 (show 0 ≤ t^10 by positivity)]
  rcases le_total x (t^10) with hs|hs
  · have hm := mul_le_mul ha (pow_le_pow_left₀ hx hs 3) (by positivity) (by positivity)
    linarith only [hm,show 0 ≤ x^4 by positivity]
  · linarith only [mul_le_mul_of_nonneg_right (ha.trans hs) (show 0 ≤ x^3 by positivity),sq_nonneg (t^20)]

/-- At step t¹⁶ the fourth-power remainder fits within x⁸ + 15t⁴⁰. -/
lemma damp_quadratic {t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) (hx : 0 ≤ x) :
    err4 x (t^16) ≤ x^8 + 15*(t^20)^2 := by
  have ht1 : t ≤ 1 := by linarith
  have hr : t^64 ≤ t^40 := pow_le_pow_of_le_one ht ht1 (by decide)
  unfold err4
  rcases le_total x (t^5) with hs|hs
  · have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hs 2)
      (show 0 ≤ t^32 by positivity)
    have hn : t^42 ≤ t^40 := pow_le_pow_of_le_one ht ht1 (by decide)
    linarith only [hm,hn,hr,show 0 ≤ x^8 by positivity]
  · have hm : 10*t^32 ≤ x^6 := by
      linarith only [pow_le_pow_left₀ (by positivity) hs 6,
        mul_le_mul_of_nonneg_right (tiny_pow ht hu).2 (show 0 ≤ t^30 by positivity)]
    linarith only [hr,mul_le_mul_of_nonneg_right hm (sq_nonneg x),sq_nonneg (t^20)]

/-- Injection, predecessor ramp and both errors fit within outgoing mass times the barrier plus its square.
-/
lemma damp_bound {h c s i T x : ℝ}
    (hc : 0 < c) (hi : 0 ≤ i) (his : i ≤ s) (hT : (30+2*c)*h^2 ≤ T) :
    2*c*h^2*s+i*(T-(30+2*c)*h^2+x^4)+(s-i)*(x^4+h^2)+s*(x^8+15*h^2)
      ≤ s*((T+x^4)+(T+x^4)^2) := by
  have ht : 0 ≤ T := le_trans (by positivity) hT
  have hs := hi.trans his
  have hu : x^8 ≤ (T+x^4)^2 := by nlinarith [mul_nonneg ht (by positivity : 0 ≤ x^4)]
  linarith only [mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr his),
    mul_nonneg (sub_nonneg.mpr his) (sq_nonneg h),mul_nonneg hs (sq_nonneg h),
    mul_nonneg hi (sq_nonneg h)]

/-- A nonnegative surplus k bounded by s(b+b²) has normalized value at most b for b nonnegative. -/
lemma damp_conclude {s k b : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (he : 0 < s+k)
    (hu : k ≤ s*(b+b^2)) : k/(s+k) ≤ b := by
  rw [div_le_iff₀ he]
  by_contra! hn
  have h1 : s*b ≤ k := by nlinarith
  linarith only [hn,hu,mul_le_mul_of_nonneg_right h1 hb]

open Finset
variable {h c : ℝ}

/-- Summing the predecessor comparison gives a ramp term, a first difference and a fourth-power remainder.
-/
lemma predecessor_bound {p : Pt h} (e f T : Pt h → ℝ)
    (hn : ∀ q, 0 ≤ forward q p)
    (hTin : ∀ q, 0 < forward q p → T q = T p - (30+2*c)*h^2)
    (hstep : ∀ q, 0 < forward q p → |f q - f p| ≤ root20 h^16)
    (ih : ∀ q, 0 < forward q p → normZ e q ≤ T q + fourth (f q)) :
    let x := max (f p) 0
    let i := ∑ q, forward q p
    let R := root20 h^16
    (∑ q, forward q p * normZ e q) ≤
      i*(T p-(30+2*c)*h^2+x^4) + 4*x^3*(∑ q, forward q p * (f q-f p)) + i*err4 x R := by
    intro x i R
    unfold i
    rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rcases (hn q).eq_or_lt with hz|hz
    · simp [← hz]
    have hb := ih q hz
    rw [hTin q hz] at hb
    have hfour := fourth_inc (hstep q hz)
    change fourth (f q)-x^4 ≤ 4*x^3*(f q-f p)+err4 x R at hfour
    rw [mul_left_comm (4*x^3), ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hb.trans (by linarith only [hfour])) hz.le

/-- The polynomial remainder bound is nonnegative. -/
lemma err4_nonneg (x R : ℝ) : 0 ≤ err4 x R := by unfold err4; positivity

/-- A linear ramp plus the fourth power of positive escape propagates across a row satisfying the drift
bound. -/
lemma damp_step {p : Pt h} (e : Pt h → ℝ) (f T : Pt h → ℝ)
    (hc : 0 < c) (hn : ∀ q, 0 ≤ forward q p)
    (he : 0 < e p) (hs : outMass p ≤ e p)
    (hk : surplusK e p = inj (c*h^2) p + ∑ q, forward q p * normZ e q)
    (ha : a h p = outMass p + ∑ q, forward q p)
    (hi : (∑ q, forward q p) ≤ outMass p)
    (hT : (30+2*c)*h^2 ≤ T p)
    (hTin : ∀ q, 0 < forward q p → T q = T p - (30+2*c)*h^2)
    (hstep : ∀ q, 0 < forward q p → |f q - f p| ≤ root20 h^16)
    (hdrift : (∑ q, forward q p * (f q - f p)) ≤
      48*(outMass p - ∑ q, forward q p)*root20 h^14)
    (ht : 0 ≤ root20 h) (hu : root20 h ≤ 1/4) (ht20 : root20 h^20 = h)
    (ih : ∀ q, 0 < forward q p → normZ e q ≤ T q + fourth (f q)) :
    normZ e p ≤ T p + fourth (f p) := by
  let x := max (f p) 0
  let i := ∑ q, forward q p
  let s := outMass p
  let R := root20 h^16
  have hx : 0 ≤ x := le_max_right _ _
  have hi0 : 0 ≤ i := sum_nonneg fun q _ => hn q
  have hg : 0 ≤ s-i := sub_nonneg.mpr hi
  have hs0 : 0 ≤ s := hi0.trans hi
  have hj : inj (c*h^2) p ≤ 2*c*h^2*s := by
    unfold inj
    split
    · positivity
    · have hu' : a h p ≤ 2*s := by unfold s; rw [ha]; exact (add_le_add le_rfl hi).trans_eq (two_mul _).symm
      linarith only [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ c*h^2)]
  have hlin : 4*x^3*(∑ q, forward q p * (f q-f p)) ≤ (s-i)*(x^4+h^2) := by
    have hl := damp_linear ht hu hx
    rw [ht20] at hl
    change _ ≤ 48*(s-i)*root20 h^14 at hdrift
    linarith only [mul_le_mul_of_nonneg_left hl hg,
      mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ x^3)]
  have hquad : i*err4 x R ≤ s*(x^8+15*h^2) := by
    have hq := damp_quadratic ht hu hx
    rw [ht20] at hq
    exact mul_le_mul hi hq (err4_nonneg x R) hs0
  have hrow := predecessor_bound e f T hn hTin hstep ih
  have hmain : surplusK e p ≤ s*((T p+x^4)+(T p+x^4)^2) := by
    apply le_trans _ (damp_bound (x:=x) hc hi0 hi hT)
    rw [hk]
    exact (add_le_add hj (hrow.trans (add_le_add (add_le_add le_rfl hlin) hquad))).trans_eq
      (by simp only [s,i,x,add_assoc])
  have hid : s+surplusK e p = e p := by unfold s surplusK; rw [add_comm, sub_add_cancel]
  have hb : 0 ≤ T p+x^4 := add_nonneg (le_trans (by positivity) hT) (pow_nonneg hx _)
  have he' : 0 < s+surplusK e p := by rw [hid]; exact he
  have hz := damp_conclude hb (show 0 ≤ surplusK e p from sub_nonneg.mpr hs) he' hmain
  rw [hid] at hz
  exact hz

end NLA.Statements.IE25ThreeD
end
