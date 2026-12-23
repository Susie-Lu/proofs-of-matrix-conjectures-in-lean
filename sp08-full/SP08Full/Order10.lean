import FastChord
import Endpoints10

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_10 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 10 b := by
  rcases le_or_gt b (57/100) with hi0|hi0
  · exact band 3 (28759/21500) (2683773/268750) cap10_7_50 cap10_57_100 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (57/100) ≤ b := hi0.le
  exact band 3 (897/500) (4863/500) cap10_57_100 cap10_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_10 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 10 k a) : ExactAtSize 10 k a :=
  from_wins pub ha hu (by decide) hk (wins_10 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
