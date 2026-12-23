import FastChord
import Endpoints7

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_7 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 7 b := by
  exact band 2 (10537/10750) (300261/43000) cap7_7_50 cap7_1_1 (by norm_num [CheckQuad]) lo (by norm_num; exact hi.le)

theorem exact_order_7 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 7 k a) : ExactAtSize 7 k a :=
  from_wins pub ha hu (by decide) hk (wins_7 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
