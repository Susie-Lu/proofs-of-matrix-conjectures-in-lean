import IE25ThreeD.Parts
/-! # Elementary inequalities for the two compact cutoffs -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
variable {a b x y t : ℝ}

/-- The tent takes values between zero and one. -/
lemma tent_bounds (a : ℝ) : 0 ≤ tent a ∧ tent a ≤ 1 := by
  unfold tent
  exact ⟨le_max_left _ _,max_le (by norm_num)
    (by rcases le_total a 3 with h|h
        · exact min_le_of_left_le (by linarith)
        · exact min_le_of_right_le (by linarith))⟩

/-- The tent is one-Lipschitz. -/
lemma tent_diff (a b : ℝ) : |tent b-tent a| ≤ |b-a| := by
  have h : ∀ u v : ℝ, tent u-tent v ≤ |u-v| := by
    intro u v
    rw [sub_le_iff_le_add]
    apply max_le (add_nonneg (abs_nonneg _) (tent_bounds _).1)
    unfold tent
    apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    rw [add_min]
    exact le_min (min_le_of_left_le (by linarith [le_abs_self (u-v)]))
      (min_le_of_right_le (by linarith [neg_le_abs (u-v)]))
  exact abs_sub_le_iff.mpr ⟨h b a,by rw [abs_sub_comm b]; exact h a b⟩

/-- The clipped polynomial takes values between zero and one. -/
lemma bump_bounds (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (by nlinarith))⟩

/-- The squared positive part has tangent error bounded by the squared step. -/
lemma positive_sq_diff (x y : ℝ) :
    |(max 0 y)^2-(max 0 x)^2-2*max 0 x*(y-x)| ≤ (y-x)^2 := by
  rw [abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy]
    constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_right hy]
    constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_left hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]

/-- A transverse step of at most t¹⁵ gives a linear term bounded by 8t¹² and error at most 27t¹⁸. -/
lemma bump_change (ht : 0 < t) (hu : t ≤ 1) (hx : |x| ≤ 2) (hy : |y-x| ≤ t^15) :
    |slopeB x*(y-x)| ≤ 8*t^12 ∧
    |bump y-bump x-slopeB x*(y-x)| ≤ 27*t^18 := by
  have hm : |max 0 (1-x^2)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by nlinarith)
  have hu' := pow_le_one₀ ht.le hu (n:=15)
  constructor
  · rw [slopeB,abs_mul,abs_mul,abs_mul]
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg (-4:ℝ))) hm
      (abs_nonneg _) (by positivity)) hy (abs_nonneg _) (by positivity)).trans
    rw [show |(-4:ℝ)| = 4 by norm_num]
    linarith only [pow_le_pow_of_le_one ht.le hu (by decide : (12:ℕ) ≤ 15)]
  have hs : |y+x| ≤ 5 := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have hr : |(1-y^2)-(1-x^2)| ≤ 5*t^15 := by
    rw [show (1-y^2)-(1-x^2) = -(y+x)*(y-x) by ring,abs_mul,abs_neg]
    exact mul_le_mul hs hy (abs_nonneg _) (by norm_num)
  have hd := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hd
  have he := (positive_sq_diff (1-x^2) (1-y^2)).trans hd
  have hg := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hg
  have hp := mul_le_mul hm hg (sq_nonneg _) (by norm_num)
  rw [abs_of_nonneg (le_max_left _ _)] at hp
  unfold bump slopeB
  rw [abs_le] at he ⊢
  have h3 : t^30 ≤ t^18 := pow_le_pow_of_le_one ht.le hu (by decide)
  constructor <;> linarith only [he.1,he.2,hp,h3,
    mul_nonneg (le_max_left 0 (1-x^2)) (sq_nonneg (y-x))]

end NLA.Statements.IE25ThreeD
end
