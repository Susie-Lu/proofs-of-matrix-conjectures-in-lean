import FastChord
import Endpoints16

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
open NLA.Statements.SP08

theorem wins_16 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 16 b := by
  rcases le_or_gt b (4/9) with hi0|hi0
  · exact band 4 (37134/17125) (273662/17125) cap16_7_50 cap16_4_9 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (4/9) ≤ b := hi0.le
  exact band 5 (6507/2500) (9867/625) cap16_4_9 cap16_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_16 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 16 k a) : ExactAtSize 16 k a :=
  from_wins pub ha hu (by decide) hk (wins_16 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
