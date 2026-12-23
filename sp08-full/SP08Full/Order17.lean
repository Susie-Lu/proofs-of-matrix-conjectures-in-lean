import FastChord
import Endpoints17

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
open NLA.Statements.SP08

theorem wins_17 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 17 b := by
  rcases le_or_gt b (2/9) with hi0|hi0
  · exact band 4 (8169/3700) (62873/3700) cap17_7_50 cap17_2_9 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (2/9) ≤ b := hi0.le
  rcases le_or_gt b (56/99) with hi1|hi1
  · exact band 5 (81337/34000) (2593613/153000) cap17_2_9 cap17_56_99 (by norm_num [CheckQuad]) lo1 hi1
  have lo2 : (56/99) ≤ b := hi1.le
  rcases le_or_gt b (10/11) with hi2|hi2
  · exact band 5 (99683/34000) (622579/37400) cap17_56_99 cap17_10_11 (by norm_num [CheckQuad]) lo2 hi2
  have lo3 : (10/11) ≤ b := hi2.le
  exact band 6 (3247/1000) (409/25) cap17_10_11 cap17_1_1 (by norm_num [CheckQuad]) lo3 (by norm_num; exact hi.le)

theorem exact_order_17 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 17 k a) : ExactAtSize 17 k a :=
  from_wins pub ha hu (by decide) hk (wins_17 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
