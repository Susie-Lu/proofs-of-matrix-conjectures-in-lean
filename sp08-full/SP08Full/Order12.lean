import FastChord
import Endpoints12

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_12 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 12 b := by
  rcases le_or_gt b (4/7) with hi0|hi0
  · exact band 3 (49059/30200) (452429/37750) cap12_7_50 cap12_4_7 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (4/7) ≤ b := hi0.le
  exact band 4 (268/125) (1461/125) cap12_4_7 cap12_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_12 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 12 k a) : ExactAtSize 12 k a :=
  from_wins pub ha hu (by decide) hk (wins_12 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
