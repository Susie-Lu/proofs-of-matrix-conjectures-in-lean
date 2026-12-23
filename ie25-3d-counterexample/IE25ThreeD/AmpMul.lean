import IE25ThreeD.AmpExp
import IE25ThreeD.AmpCut
/-! # Multiplying cutoff and truncated exponential expansions -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real
variable {t a b x y X Y U V R m d : ℝ}

/-- Truncation preserves the first-order exponential expansion up to 20000000t¹⁸ times the envelope bound.
-/
lemma amp_chopped (ht : 0 < t) (hu : t ≤ 1) (hR : 0 < R)
    (he : exp (x/2) ≤ R) (hf : exp x ≤ R) (hg : |x| *exp x ≤ 200*R)
    (hd : |y-x| ≤ 40*t^12) (hd' : |y-x| ≤ 1)
    (hr : |y-x-m| ≤ t^18*(1+|y|)) (hm : |m| ≤ t^12)
    (hX : X = 0 ∨ X = exp x) (hY : Y = 0 ∨ Y = exp y)
    (hc : X = exp x ∧ Y = exp y ∨ x ≤ -(1/(4*t^4))) :
    |X| ≤ R ∧ |Y| ≤ 3*R ∧ |Y-X-X*m| ≤ 20000000*t^18*R := by
  have hh := amp_exp_linear ht hu hf hg hd hd' hr
  have hx : |X| ≤ exp x := by rcases hX with h|h <;> rw [h] <;> simp [le_of_lt (exp_pos x)]
  have hy : |Y| ≤ exp y := by rcases hY with h|h <;> rw [h] <;> simp [le_of_lt (exp_pos y)]
  refine ⟨hx.trans hf,by linarith [hh.1],?_⟩
  rcases hc with ⟨rfl,rfl⟩|hc
  · apply hh.2.trans
    gcongr; norm_num
  have h1 := amp_exp_tail ht hu hc he
  have h2 : |X*m| ≤ exp x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm.trans (pow_le_one₀ ht.le hu))).trans hx
  apply (abs_sub _ _).trans
  linarith only [abs_sub Y X,hx,hy,h1,h2,hh.1]

/-- The product cutoff has first-order error at most 28t¹⁸. -/
lemma amp_cut_diff (ht : 0 < t) (hu : t ≤ 1) (ha : |b-a| ≤ t^18)
    (hx : |x| ≤ 2) (hy : |y-x| ≤ t^15) :
    |tent a*bump x| ≤ 1 ∧ |tent a*slopeB x*(y-x)| ≤ 8*t^12 ∧
    |tent b*bump y-tent a*bump x-tent a*slopeB x*(y-x)| ≤ 28*t^18 := by
  obtain ⟨h1,h2⟩ := bump_change ht hu hx hy
  have hb : |tent a| ≤ 1 := by rw [abs_of_nonneg (tent_bounds _).1]; exact (tent_bounds _).2
  have hc (z : ℝ) : |bump z| ≤ 1 := by rw [abs_of_nonneg (bump_bounds _).1]; exact (bump_bounds _).2
  refine ⟨by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hc x),?_,?_⟩
  · rw [mul_assoc,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans h1
  have h3 : |(tent b-tent a)*bump y| ≤ t^18 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc y)).trans ((tent_diff _ _).trans ha)
  have h4 := mul_le_mul hb h2 (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h4
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2]

/-- Multiplying the two expansions gives variation of order t¹² and remainder of order t¹⁸. -/
lemma amp_combine (ht : 0 < t) (hu : t ≤ 1) (hR : 0 < R)
    (hX : |X| ≤ R) (hY : |Y| ≤ 3*R) (he : |Y-X-X*m| ≤ 20000000*t^18*R)
    (hm : |m| ≤ t^12) (hU : |U| ≤ 1) (hd : |d| ≤ 8*t^12)
    (hr : |V-U-d| ≤ 28*t^18) :
    |V*Y-U*X| ≤ 200000000*t^12*R ∧
    |V*Y-U*X-(U*X*m+d*X)| ≤ 200000000*t^18*R := by
  have h1 := mul_le_mul hX hm (abs_nonneg _) hR.le
  rw [← abs_mul] at h1
  have h2 : |Y-X| ≤ 20000001*t^12*R := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hu
      (show (12:ℕ) ≤ 18 by decide)) hR.le
    rw [abs_le] at he h1 ⊢
    constructor <;> linarith only [he.1,he.2,h1.1,h1.2,hp]
  have h3 := mul_le_mul hd h2 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul hr hY (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul hU he (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h3 h4 h5
  have h6 : |V*Y-U*X-(U*X*m+d*X)| ≤ 190000000*t^18*R := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hu
      (show (18:ℕ) ≤ 24 by decide)) hR.le
    rw [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,hp,show 0 ≤ t^18*R by positivity]
  refine ⟨?_,h6.trans (by gcongr; norm_num)⟩
  have h7 := mul_le_mul hU h1 (abs_nonneg _) zero_le_one
  have h8 := mul_le_mul hd hX (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h7 h8
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hu
    (show (12:ℕ) ≤ 18 by decide)) hR.le
  rw [abs_le] at h6 h7 h8 ⊢
  constructor <;> linarith only [h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,hp,show 0 ≤ t^12*R by positivity]

end NLA.Statements.IE25ThreeD
end
