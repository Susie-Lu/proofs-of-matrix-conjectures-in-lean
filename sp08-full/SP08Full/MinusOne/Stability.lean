import Mathlib
import NegHalf.Proof
import MinusOne.Statement

open NLA.Statements.SP08

section
open SP08Neg Matrix

variable {n : ℕ} {A X Y : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}

noncomputable def MinusOne.mix (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (1 - t) * A i j + t

noncomputable def MinusOne.cost (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |X i j - Y i j|

open MinusOne

lemma MinusOne.quadratic_cost (X Y : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : normSq x = 1) : |quadratic X x - quadratic Y x| ≤ cost X Y := by
  have coord (i : Fin n) : |x i| ≤ 1 := by
    have h : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← normSq_eq, hx] at h
    nlinarith only [h, sq_abs (x i)]
  change |x ⬝ᵥ (X *ᵥ x) - x ⬝ᵥ (Y *ᵥ x)| ≤ _
  rw [← dotProduct_sub, ← sub_mulVec]
  simp only [dotProduct, mulVec, Matrix.sub_apply, Finset.mul_sum, cost]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ 1 * (|X i j - Y i j| * 1) := by gcongr <;> apply coord
    _ = _ := by ring

lemma MinusOne.spread_cost (hn : 0 < n) (hX : X.IsSymm) (hY : Y.IsSymm) :
    spread X ≤ spread Y + 2 * cost X Y := by
  obtain ⟨lo, hi⟩ := spectrum_extremes hn (show X.IsHermitian from hX)
  obtain ⟨u, hu, eu⟩ := unit_eigenvector hX hi
  obtain ⟨v, hv, ev⟩ := unit_eigenvector hX lo
  have upper := (rayleigh_bounds (show Y.IsHermitian from hY) u).2
  have lower := (rayleigh_bounds (show Y.IsHermitian from hY) v).1
  have du := (abs_le.mp (quadratic_cost X Y hu)).2
  have dv := (abs_le.mp (quadratic_cost X Y hv)).1
  rw [quadratic_eigen eu, hu, mul_one] at du
  rw [quadratic_eigen ev, hv, mul_one] at dv
  rw [hu, mul_one] at upper
  rw [hv, mul_one] at lower
  unfold spread
  linarith only [du, dv, upper, lower]

lemma MinusOne.mix_cost (hA : EntryInterval (-1) A) (ht : 0 ≤ t) :
    cost A (mix A t) ≤ 2 * (n : ℝ)^2 * t := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2*t := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      obtain ⟨lo, hi⟩ := hA.2 i j
      unfold mix
      apply abs_le.mpr
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left lo ht]
      · nlinarith only [ht, mul_le_mul_of_nonneg_left hi ht]
    _ = _ := by simp [nsmul_eq_mul]; ring

lemma MinusOne.candidate_cost {k : ℕ} (hk : k ≤ n) (ht : 0 ≤ t) :
    cost (candidate n k (-1 + 2*t)) (candidate n k (-1)) = 2 * (k : ℝ)^2 * t := by
  let S := Finset.univ.filter fun i : Fin n => i.val < k
  have hc : S.card = k := by
    unfold S
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, 2*t := by
      unfold cost S
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < k
      · rw [if_pos hi, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < k
        · simp [candidate, hi, hj, abs_of_nonneg ht]
        · simp [candidate, hi, hj]
      · simp [candidate, hi]
    _ = _ := by simp [hc, nsmul_eq_mul]; ring

end
