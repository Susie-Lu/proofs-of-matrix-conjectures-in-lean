import ChartChecks
import TailAssembly

/-! # The middle table: the far proposition for `7/50 ≤ b ≤ 9/20` and orders `n ≥ 18`

The middle face catalogue `WordFlow.FarFaceBounds` (constant 111/400) is certified on 7/50 ≤ b ≤ 9/20 by the
charts (`all_norm_charts`). With the middle penalty it is a `RightSpread.WordFlow.FarTable` (`midTable`), and the
shared far proposition `RightSpread.WordFlow.far_mixed_max_loses` (the tail's, with the penalty as a parameter)
excludes every mixed maximizer. -/

open RightSpread (best_sqrt_gt_tenth exact_of_loss)

namespace IntervalSpread.Certificate
open FourFace NLA.Statements.SP08

/-- The middle face catalogue holds on `7/50 ≤ b ≤ 9/20` (certified by the charts). -/
theorem mid_face_bounds {b : ℝ} (lb : 7/50 ≤ b) (ub : b ≤ 9/20) : WordFlow.FarFaceBounds b := by
  intro x y z w M hx hy hz hw mass
  have H (f : FarFamily) := bound_of_constant_charts lb ub all_norm_charts f hx hy hz hw mass
  exact ⟨H .single trivial,H .margin trivial,fun h₁ h₂ h₃ => H .edge ⟨h₁,h₂,h₃⟩,
    fun h₁ h₂ h₃ => H .cap ⟨h₁,h₂,h₃⟩⟩

/-- **The middle table**: for `n ≥ 18` and `7/50 ≤ b ≤ 9/20`, the far side conditions hold with the
penalty `penalty n b` (65, 90 or 100.01). -/
theorem midTable {n : ℕ} {b : ℝ} (hn : 18 ≤ n) (lb : 7/50 ≤ b) (ub : b ≤ 9/20) :
    RightSpread.WordFlow.FarTable n b (WordFlow.penalty n b) where
  order := by omega
  pos := by linarith
  half := by linarith
  level _ hk := WordFlow.farLevel_lt_best hn (by linarith) lb ub hk
  tenth _ hk := best_sqrt_gt_tenth (by omega) (by linarith) (by linarith) hk
  double := WordFlow.cost18 (by exact_mod_cast hn) lb ub
  pair _ _ _ _ hx hy hz hw tot :=
    WordFlow.far_pair_upper hn (by linarith) (by linarith) (mid_face_bounds lb ub) lb hx hy hz hw tot
  single _ _ _ _ hx hy hz hw tot :=
    WordFlow.far_single_upper hn (by linarith) (by linarith) (mid_face_bounds lb ub) hx hy hz hw tot

end IntervalSpread.Certificate

namespace IntervalSpread
open NLA.Statements.SP08

/-- Exactness at one best size from a far table at `b = 1 − a`: by the far proposition no maximizer has a
mixed pattern (`exact_of_loss`). -/
theorem exact_of_farTable {a P : ℝ} {n k : ℕ} (ha : 0 < a)
    (T : RightSpread.WordFlow.FarTable n (1-a) P) (hk : IsBestSize n k a) : ExactAtSize n k a := by
  have eq : 1-(1-a)=a := by ring
  apply exact_of_loss ha (by linarith [T.pos]) T.order hk
  intro A mem hm ends word mixed
  have loses := RightSpread.WordFlow.far_mixed_max_loses T (eq.symm ▸ hk) (eq.symm ▸ mem)
    (by simpa only [eq] using ends) word (by simpa only [eq] using hm) (by simpa only [eq] using mixed)
  simpa only [eq] using loses

end IntervalSpread
