import TailAssembly
import UpperInterval
import LowerInterval
import Order2
import Order3
import Order4
import Order5
import Order6
import Order7
import Order8
import Order9
import Order10
import Order11
import Order12
import Order13
import Order14
import Order15
import Order16
import Order17

/-! # SP-08 with ties on `0 < a < 1`, every order `n ≥ 2`

Three arguments, split by the parameter `b = 1 − a` and the order `n`. The value `a = 43/50` (`b = 7/50`) is only
the boundary between the two face catalogues of the one far argument, and the top of the banks' range:

| range | `n ≤ 17` | `n ≥ 18` |
|---|---|---|
| `0 < a ≤ 11/20` | banks (`exact_small`) | moment argument (`exact_lower_18`) |
| `11/20 < a ≤ 43/50` (`7/50 ≤ b < 9/20`) | banks (`exact_small`) | far proposition, middle table (`exact_of_farTable`, `midTable`) |
| `43/50 < a < 1` (`b < 7/50`) | tail argument (`exact_tail`) | tail argument (`exact_tail`) |

`exact_upper` is the one theorem for `11/20 < a < 1` and every `n ≥ 2`. -/

open NLA.Statements.SP08

namespace IntervalSpread

open WordFlow.Fast in
/-- The banks: orders `2 ≤ n ≤ 17` on `0 < a ≤ 43/50`, one checked order each. -/
theorem exact_small {a : ℝ} {n k : ℕ} (pub : PublishedInputs) (ha : 0 < a) (hu : a ≤ 43/50)
    (hn : 2 ≤ n) (h17 : n ≤ 17) (hk : IsBestSize n k a) : ExactAtSize n k a := by
  interval_cases n
  · exact exact_order_2 pub ha hu hk
  · exact exact_order_3 pub ha hu hk
  · exact exact_order_4 pub ha hu hk
  · exact exact_order_5 pub ha hu hk
  · exact exact_order_6 pub ha hu hk
  · exact exact_order_7 pub ha hu hk
  · exact exact_order_8 pub ha hu hk
  · exact exact_order_9 pub ha hu hk
  · exact exact_order_10 pub ha hu hk
  · exact exact_order_11 pub ha hu hk
  · exact exact_order_12 pub ha hu hk
  · exact exact_order_13 pub ha hu hk
  · exact exact_order_14 pub ha hu hk
  · exact exact_order_15 pub ha hu hk
  · exact exact_order_16 pub ha hu hk
  · exact exact_order_17 pub ha hu hk

/-- **SP-08 with ties on `11/20 < a < 1`, every order `n ≥ 2`.** The tail argument for `b < 7/50`; for
`7/50 ≤ b < 9/20` the far proposition with the middle table when `n ≥ 18`, and the banks when `n ≤ 17`. -/
theorem exact_upper {a : ℝ} {n k : ℕ} (pub : PublishedInputs) (ha : 11/20 < a) (hu : a < 1)
    (hn : 2 ≤ n) (hk : IsBestSize n k a) : ExactAtSize n k a := by
  rcases le_or_gt a (43/50) with mid | tail
  · rcases le_or_gt n 17 with small | big
    · exact exact_small pub (by linarith) mid hn small hk
    · exact exact_of_farTable (by linarith) (Certificate.midTable big (by linarith) (by linarith)) hk
  · exact exact_tail tail hu hn hk

end IntervalSpread

open IntervalSpread in
/-- **SP-08 with ties on `0 < a < 1`, every order `n ≥ 2`**, from the two inputs `PublishedInputs` (the
Perron–Moment bound, used for `a ≤ 11/20`, and Biborski's endpoint theorem). -/
theorem exact_pos_2 (pub : PublishedInputs) : ExactPosFrom 2 := by
  intro a ha hu n hn k hk
  have hn2 : 2 ≤ n := by simpa using hn
  rcases le_or_gt a (11/20) with lo | hi
  · rcases le_or_gt n 17 with small | big
    · exact exact_small pub ha (by linarith) hn2 small hk
    · exact exact_lower_18 pub ha lo big hk
  · exact exact_upper pub hi hu hn2 hk
