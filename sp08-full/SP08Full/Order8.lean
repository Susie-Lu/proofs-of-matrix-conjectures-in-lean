import FastChord
import Endpoints8

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_8 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 8 b := by
  rcases le_or_gt b (4/5) with hi0|hi0
  · exact band 2 (34823/33000) (329761/41250) cap8_7_50 cap8_4_5 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (4/5) ≤ b := hi0.le
  exact band 3 (909/500) (923/125) cap8_4_5 cap8_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_8 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 8 k a) : ExactAtSize 8 k a :=
  from_wins pub ha hu (by decide) hk (wins_8 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
