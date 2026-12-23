import FastChord
import Endpoints9

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_9 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 9 b := by
  rcases le_or_gt b (2/5) with hi0|hi0
  · exact band 2 (14997/13000) (116937/13000) cap9_7_50 cap9_2_5 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (2/5) ≤ b := hi0.le
  exact band 3 (1429/1000) (1777/200) cap9_2_5 cap9_1_1 (by norm_num [CheckQuad]) lo1 (by norm_num; exact hi.le)

theorem exact_order_9 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 9 k a) : ExactAtSize 9 k a :=
  from_wins pub ha hu (by decide) hk (wins_9 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
