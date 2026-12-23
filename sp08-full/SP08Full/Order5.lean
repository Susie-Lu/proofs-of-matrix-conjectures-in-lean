import FastChord
import Endpoints5

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_5 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 5 b := by
  rcases le_or_gt b (2/3) with hi0|hi0
  · exact band 1 (6108/9875) (394577/79000) cap5_7_50 cap5_2_3 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (2/3) ≤ b := hi0.le
  exact band 2 (957/1000) (4769/1000) cap5_2_3 cap5_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_5 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 5 k a) : ExactAtSize 5 k a :=
  from_wins pub ha hu (by decide) hk (wins_5 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
