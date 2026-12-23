import FastChord
import Endpoints14

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_14 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 14 b := by
  rcases le_or_gt b (589/1800) with hi0|hi0
  · exact band 4 (155587/84250) (58930591/4212500) cap14_7_50 cap14_589_1800 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (589/1800) ≤ b := hi0.le
  rcases le_or_gt b (463/900) with hi1|hi1
  · exact band 4 (356971/168500) (4216028119/303300000) cap14_589_1800 cap14_463_900 (by norm_num [CheckQuad]) lo1 hi1
  have lo2 : (463/900) ≤ b := hi1.le
  rcases le_or_gt b (8/9) with hi2|hi2
  · exact band 4 (144971/67400) (21054877/1516500) cap14_463_900 cap14_8_9 (by norm_num [CheckQuad]) lo2 hi2
  have lo3 : (8/9) ≤ b := hi2.le
  exact band 5 (3107/1000) (6517/500) cap14_8_9 cap14_1_1 (by norm_num [CheckQuad]) lo3 (by norm_num; exact hi.le)

theorem exact_order_14 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 14 k a) : ExactAtSize 14 k a :=
  from_wins pub ha hu (by decide) hk (wins_14 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
