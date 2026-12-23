import FastChord
import Endpoints3

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_3 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 3 b := by
  exact band 1 (16179/43000) (16043/5375) cap3_7_50 cap3_1_1 (by norm_num [CheckQuad]) lo (by norm_num; exact hi.le)

theorem exact_order_3 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 3 k a) : ExactAtSize 3 k a :=
  from_wins pub ha hu (by decide) hk (wins_3 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
