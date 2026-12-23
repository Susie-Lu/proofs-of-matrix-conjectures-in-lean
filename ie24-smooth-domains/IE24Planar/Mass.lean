import IE24Planar.Run
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}

/-- Restrict the array to cells within n admissible steps of the core, extending by zero. -/
def clipped (n : ℕ) (x : Pt h Ω → ℝ) (p : Pt h Ω) := if Reach n p then x p else 0

/-- One more step costs at most thirteen times the previous mass plus twenty-four times A. -/
lemma step_mass (hh : 0 < h) (n : ℕ) (x : Pt h Ω → ℝ) :
    mass (clipped (n+1) x) ≤ 13*mass (clipped n x) + 24*(x ⬝ᵥ (A h Ω *ᵥ x)) := by
  let y := clipped n x
  have step (p : Pt h Ω) : a h Ω p * clipped (n+1) x p ^ 2 ≤ a h Ω p * y p ^ 2 +
      12*((∑ q, weight p q * (x p-x q)^2) + ∑ q, weight p q * y q ^ 2) := by
    have h0 := mul_nonneg (diag_nn hh p) (sq_nonneg (y p))
    have h1 (q) := mul_nonneg (weight_nn hh p q) (sq_nonneg (x p-x q))
    have h2 (q) := mul_nonneg (weight_nn hh p q) (sq_nonneg (y q))
    have hn := add_nonneg (sum_nonneg (s := univ) fun q _ => h1 q)
      (sum_nonneg (s := univ) fun q _ => h2 q)
    by_cases hp : Reach (n+1) p
    · rw [clipped,ite_eq_left hp]
      rw [Reach] at hp
      rcases hp with hp|⟨q,hq,hr⟩
      · rw [show y p = x p from ite_eq_left hp]
        exact le_add_of_nonneg_right (by positivity)
      · have ht := single_le_sum (f := fun q => weight p q * (x p-x q)^2)
          (fun q _ => h1 q) (mem_univ q)
        have hu := single_le_sum (f := fun q => weight p q * y q^2)
          (fun q _ => h2 q) (mem_univ q)
        rw [show y q = x q from ite_eq_left hr] at hu
        change a h Ω p ≤ 6 * weight p q at hq
        linarith only [h0,ht,hu,mul_le_mul_of_nonneg_right hq (sq_nonneg (x p)),
          mul_nonneg (weight_nn hh p q) (sq_nonneg (x p-2*x q))]
    · rw [clipped,ite_eq_right hp]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      linarith
  have hsum := sum_le_sum (s := univ) fun p _ => step p
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,double_energy,collect_mass] at hsum
  change mass (clipped (n+1) x) ≤ mass y + 12*(2*(x ⬝ᵥ (A h Ω *ᵥ x)) + mass y) at hsum
  change _ ≤ 13*mass y + _
  linarith

/-- On cells within n steps of the core, r times the mass is at most 64^(n+1) times M. -/
lemma Run.clipped_bound (g : Run h Ω r e) (x : Pt h Ω → ℝ) (n : ℕ) :
    r*mass (clipped n x) ≤ 64^(n+1)*(x ⬝ᵥ (M h Ω e *ᵥ x)) := by
  induction n with
  | zero =>
    have hn := g.M_nn x
    apply le_trans _ (show 16*(∑ p, residual e p * x p^2) ≤
      64^(0+1)*(x ⬝ᵥ (M h Ω e *ᵥ x)) by norm_num only; linarith [g.residual_le x])
    rw [mass,mul_sum,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_assoc,← mul_assoc,clipped]
    split_ifs with hp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith [g.core_residual p hp,mul_le_mul_of_nonneg_left (degree_bound g.domain g.mesh p) g.pos.le]
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (g.residual_nonneg p)) (sq_nonneg _)
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (step_mass g.mesh n x) g.pos.le
    have ht := elementary_rilu g.mesh g.graph g.pos g.small g.scheme x
    have hm := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1:ℝ) ≤ 64 by norm_num) (n := n+1)) (g.M_nn x)
    rw [pow_succ _ (n+1)]
    linarith only [h,ht,hm,ih,g.M_nn x]

/-- If twenty steps suffice everywhere, the entire mass times r is bounded by 64^21 M. -/
lemma Run.mass_bound (g : Run h Ω r e) (hc : ∀ p : Pt h Ω, Reach 20 p)
    (x : Pt h Ω → ℝ) : r * mass x ≤ 64^21 * (x ⬝ᵥ (M h Ω e *ᵥ x)) := by
  have he : clipped 20 x = x := funext fun p => ite_eq_left (hc p)
  simpa only [he] using g.clipped_bound x 20

end NLA.Statements.IE24Planar
end
