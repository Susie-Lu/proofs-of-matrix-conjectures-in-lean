import FastChord
import Endpoints11

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
open NLA.Statements.SP08

theorem wins_11 (b : ℝ) (lo : 7/50≤b) (hi : b<1) : Wins 11 b := by
  rcases le_or_gt b (349/700) with hi0|hi0
  · exact band 3 (14697/10040) (8620816/784375) cap11_7_50 cap11_349_700 (by norm_num [CheckQuad]) lo hi0
  have lo1 : (349/700) ≤ b := hi0.le
  rcases le_or_gt b (6/7) with hi1|hi1
  · exact band 3 (452041/251000) (1358237/125500) cap11_349_700 cap11_6_7 (by norm_num [CheckQuad]) lo1 hi1
  have lo2 : (6/7) ≤ b := hi1.le
  exact band 4 (521/250) (529/50) cap11_6_7 cap11_1_1 (by norm_num [CheckQuad]) lo2 (by norm_num; exact hi.le)

theorem exact_order_11 {a : ℝ} {k : ℕ} (pub : PublishedInputs) (ha : 0<a) (hu : a ≤ 43/50)
    (hk : IsBestSize 11 k a) : ExactAtSize 11 k a :=
  from_wins pub ha hu (by decide) hk (wins_11 _ (by linarith) (by linarith))
end IntervalSpread.WordFlow.Fast
end
