import FastChord
import Endpoints4

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_4 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 4 b := by
  exact band 1 (22679/43000) (21444/5375) cap4_7_50 cap4_1_1 (by norm_num [CheckQuad]) lo (by norm_num; exact hi.le)

theorem exact_order_4 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 4 k a) : ExactAtSize 4 k a :=
  from_wins pub ha hu (by decide) hk (wins_4 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
