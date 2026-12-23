import FastChord
import Endpoints15

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_15 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 15 b := by
  rcases le_or_gt b (121/300) with hi0|hi0
  · exact band 4 (157193/79000) (59209513/3950000) cap15_7_50 cap15_121_300 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (121/300) ≤ b := hi0.le
  rcases le_or_gt b (2/3) with hi1|hi1
  · exact band 4 (183611/79000) (234707/15800) cap15_121_300 cap15_2_3 (by norm_num [CheckQuad]) lo1 hi1
  have lo2 : (2/3) ≤ b := hi1.le
  exact band 5 (641/250) (2939/200) cap15_2_3 cap15_1_1 (by norm_num [CheckQuad]) lo2 (by norm_num; exact hi.le)

theorem exact_order_15 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 15 k a) : ExactAtSize 15 k a :=
  from_wins pub ha hu (by decide) hk (wins_15 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
