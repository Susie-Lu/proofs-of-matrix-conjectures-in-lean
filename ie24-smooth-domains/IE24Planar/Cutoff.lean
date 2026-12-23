import IE24Planar.Barrier
import IE24Planar.Mass
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric

/-- RILU energy plus h² times the degree mass. -/
def total (e x : Pt h Ω → ℝ) := x ⬝ᵥ (M h Ω e *ᵥ x) + h^2 * mass x

/-- The degree mass is nonnegative. -/
lemma mass_nn (hh : 0 < h) (x : Pt h Ω → ℝ) : 0 ≤ mass x :=
  sum_nonneg fun p _ => mul_nonneg (diag_nn hh p) (sq_nonneg _)

/-- The augmented energy dominates M. -/
lemma Run.M_le (g : Run h Ω r e) (x : Pt h Ω → ℝ) :
    x ⬝ᵥ (M h Ω e *ᵥ x) ≤ total e x :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mass_nn g.mesh x))

/-- The augmented energy is nonnegative. -/
lemma Run.total_nn (g : Run h Ω r e) (x : Pt h Ω → ℝ) : 0 ≤ total e x :=
  (g.M_nn x).trans (g.M_le x)

/-- The square of the successor sum is at most the pivot times the weighted successor squares. -/
lemma Run.mean_sq (g : Run h Ω r e) (z : Pt h Ω → ℝ) (p) :
    neighborSum z p ^ 2 ≤ neighborSquares z p * e p := by
  have ht := variance_nonneg g.mesh z p
  rw [variance,Q_expand,drift] at ht
  have hn : 0 ≤ neighborSquares z p :=
    sum_nonneg fun q _ => mul_nonneg (forward_nonneg g.mesh p q) (sq_nonneg _)
  linarith only [ht,mul_le_mul_of_nonneg_left (g.outMass_le_pivot p) hn]

variable {D : ℝ} {φ : Pt h Ω → ℝ}

/-- A bounded cutoff with edge variation ≤ Dh costs at most twice the factor square plus a local
mass error. -/
lemma Run.cut_row (g : Run h Ω r e) (hp : ∀ p, φ p ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ p q, 0 < forward p q → |φ p-φ q| ≤ D*h)
    (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    (e p * (φ p * x p) - neighborSum (φ*x) p)^2 / e p ≤
      2*((e p*x p-neighborSum x p)^2/e p) +
      2*(D*h)^2 * ∑ q, weight p q * x q^2 := by
  let z (q : Pt h Ω) := (φ p-φ q)*x q
  have he : e p*(φ p*x p)-neighborSum (φ*x) p =
      φ p*(e p*x p-neighborSum x p)+neighborSum z p := by
    have hz : neighborSum z p = φ p*neighborSum x p - neighborSum (φ*x) p := by
      simp only [neighborSum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [Pi.mul_apply]; unfold z; ring
    rw [hz]; ring
  have h2 : neighborSquares z p ≤ (D*h)^2 * ∑ q, weight p q * x q^2 := by
    rw [neighborSquares,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rcases (forward_nonneg g.mesh p q).eq_or_lt with h0|hw
    · rw [← h0,zero_mul]; exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (weight_nn g.mesh _ _) (sq_nonneg _))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hl p q hw) 2
    rw [sq_abs] at hsq
    have hw' : forward p q ≤ weight p q := by
      rw [weight,← forward_add_reverse]; exact le_add_of_nonneg_right (forward_nonneg g.mesh q p)
    unfold z
    rw [mul_pow,← mul_assoc,← mul_assoc,mul_comm ((D*h)^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hw' hsq (sq_nonneg _) (weight_nn g.mesh _ _)) (sq_nonneg _)
  have h1 : φ p ^ 2 ≤ 1 := by nlinarith [(hp p).1,(hp p).2]
  rw [he,div_le_iff₀ (g.pivot_positive p),add_mul,mul_assoc 2 (_ / _) (e p),div_mul_cancel₀ _ (g.pivot_positive p).ne']
  linarith only [sq_nonneg (φ p*(e p*x p-neighborSum x p)-neighborSum z p),
    g.mean_sq z p,mul_le_mul_of_nonneg_right h2 (g.pivot_positive p).le,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (e p*x p-neighborSum x p))]

/-- Multiplication by a cutoff in [0,1] with edge variation ≤ Dh gives M[φx] ≤ 2M[x] + 2D²h²
mass[x]. -/
lemma Run.cutoff (g : Run h Ω r e) (hp : ∀ p, φ p ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ p q, 0 < forward p q → |φ p-φ q| ≤ D*h) (x : Pt h Ω → ℝ) :
    (φ*x) ⬝ᵥ (M h Ω e *ᵥ (φ*x)) ≤ 2*(x ⬝ᵥ (M h Ω e *ᵥ x)) + 2*(D*h)^2 * mass x ∧
    mass (φ*x) ≤ mass x := by
  constructor
  · have ht := sum_le_sum (s := univ) fun p _ => g.cut_row hp hl x p
    rw [sum_add_distrib,← mul_sum,← mul_sum,collect_mass] at ht
    rw [M_energy,M_energy]
    exact ht
  · refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (diag_nn g.mesh p)
    rw [Pi.mul_apply,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hp p).1,(hp p).2])

/-- The same cutoff increases the augmented energy by at most a factor 3+2D². -/
lemma Run.cut_total (g : Run h Ω r e) (hp : ∀ p, φ p ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ p q, 0 < forward p q → |φ p-φ q| ≤ D*h) (x : Pt h Ω → ℝ) :
    total e (φ*x) ≤ (3+2*D^2)*total e x := by
  obtain ⟨h1,h2⟩ := g.cutoff hp hl x
  unfold total
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg h),g.M_nn x,
    mul_nonneg (sq_nonneg D) (g.M_nn x),mul_nonneg (sq_nonneg h) (mass_nn g.mesh x)]

/-- Radial cutoff equal to one up to radius d and declining linearly to zero at 2d. -/
def plateau (z : ℝ × ℝ) (d : ℝ) (p : Pt h Ω) :=
  max 0 (min 1 (2-dist (posn h p.val) z/d))

/-- The plateau values lie in the unit interval. -/
lemma plateau_ok (z : ℝ × ℝ) (d : ℝ) (p : Pt h Ω) :
    plateau z d p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

/-- Within distance d the plateau is one. -/
lemma plateau_one {z : ℝ × ℝ} {d : ℝ} (hd : 0 < d) {p : Pt h Ω}
    (hp : dist (posn h p.val) z ≤ d) : plateau z d p = 1 := by
  have ht := (div_le_one hd).mpr hp
  rw [plateau,min_eq_left (by linarith),max_eq_right zero_le_one]

/-- At distances at least 2d the plateau vanishes. -/
lemma plateau_zero {z : ℝ × ℝ} {d : ℝ} (hd : 0 < d) {p : Pt h Ω}
    (hp : 2*d ≤ dist (posn h p.val) z) : plateau z d p = 0 := by
  have ht := (le_div_iff₀ hd).mpr hp
  rw [plateau,max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- The plateau varies by at most h/d across each positive edge. -/
lemma plateau_diff (hh : 0 < h) (z : ℝ × ℝ) {d : ℝ} (hd : 0 < d)
    (p q : Pt h Ω) (hw : 0 < forward p q) : |plateau z d p-plateau z d q| ≤ (1/d)*h := by
  have ht := abs_dist_sub_le (posn h p.val) (posn h q.val) z
  rw [forward_dist hh hw] at ht
  have aux (x y t : ℝ) (hx : |x-y| ≤ t) :
      |max 0 (min 1 x)-max 0 (min 1 y)| ≤ t := by
    rw [abs_le] at hx ⊢
    obtain ⟨_,_⟩ := hx
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  unfold plateau
  apply aux
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hd,one_div,inv_mul_eq_div,abs_sub_comm]
  exact div_le_div_of_nonneg_right ht hd.le
end NLA.Statements.IE24Planar
end
