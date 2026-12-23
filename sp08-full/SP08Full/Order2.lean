import TailFiveBlocks

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)

/-! # At order two the two bottom-vector entries cannot have the same strict sign. -/
section
namespace IntervalSpread.WordFlow.Fast
open Matrix NLA.Statements.SP08

theorem exact_order_2 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 2 k a) : ExactAtSize 2 k a := by
  have h : a<1 := by linarith
  apply exact_of_single (by linarith) h le_rfl hk
  intro A mem hm
  have gap : 0 < spread A := by
    have le := hm _ (cand_mem h.le 2 1)
    rw [candidate_value h (by decide) (by decide)] at le
    apply lt_of_lt_of_le _ le
    apply Real.sqrt_pos.mpr
    unfold candSq
    norm_num
    nlinarith [sq_nonneg (a-1)]
  apply single_of_noMixed ha h le_rfl hk mem hm
  obtain ⟨f,g,ef,eg,hf,_,_,high,low⟩ := positive_eigenframe le_rfl ha h mem hm
  have orth := eigen_orth mem.1 ef eg gap
  intro i j one small
  have a1 := (high i i).mp one
  have a2 := (low i j).mp small
  have ne : i≠j := by rintro rfl; linarith
  have o : f i*g i+f j*g j = 0 := by
    rw [dotProduct,Fin.sum_univ_two] at orth
    fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> linarith
  have fi : 0 < f i := lt_of_le_of_ne (hf i) (by
    intro z
    rw [←z] at a1
    nlinarith [sq_nonneg (g i)])
  have pair : 0 < g i*g j := by linarith [mul_nonneg (hf i) (hf j)]
  have gi : g i ≠ 0 := left_ne_zero_of_mul pair.ne'
  linarith only [congrArg (fun x => x*g i) o, mul_pos fi (sq_pos_of_ne_zero gi),
    mul_nonneg (hf j) pair.le]

end IntervalSpread.WordFlow.Fast
end
