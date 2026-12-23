import FastChord
import Endpoints6

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_6 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 6 b := by
  rcases le_or_gt b (57/100) with hi0|hi0
  · exact band 2 (32353/43000) (12883971/2150000) cap6_7_50 cap6_57_100 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (57/100) ≤ b := hi0.le
  exact band 2 (49459/43000) (247929/43000) cap6_57_100 cap6_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_6 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 6 k a) : ExactAtSize 6 k a :=
  from_wins pub ha hu (by decide) hk (wins_6 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
