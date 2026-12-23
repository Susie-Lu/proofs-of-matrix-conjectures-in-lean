import FastChord
import Endpoints13

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_13 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 13 b := by
  rcases le_or_gt b (2/7) with hi0|hi0
  · exact band 3 (42961/25500) (331327/25500) cap13_7_50 cap13_2_7 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (2/7) ≤ b := hi0.le
  rcases le_or_gt b (9/14) with hi1|hi1
  · exact band 4 (4739/2500) (226327/17500) cap13_2_7 cap13_9_14 (by norm_num [CheckQuad]) lo1 hi1
  have lo2 : (9/14) ≤ b := hi1.le
  exact band 4 (5813/2500) (15821/1250) cap13_9_14 cap13_1_1 (by norm_num [CheckQuad]) lo2 (by norm_num; exact hi.le)

theorem exact_order_13 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 13 k a) : ExactAtSize 13 k a :=
  from_wins pub ha hu (by decide) hk (wins_13 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
