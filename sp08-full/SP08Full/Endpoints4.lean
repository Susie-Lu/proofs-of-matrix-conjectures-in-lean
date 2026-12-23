import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap4_7_50_0 : Past 4 5000000000 700000000 20317100000 18917100000 := first_clock (by decide)
theorem cap4_7_50_1 : Past 4 5000000000 700000000 20317100000 19184400000 := extend_clock 18917099999 1132699999 cap4_7_50_0 (by decide) (by decide +kernel)
theorem cap4_7_50_2 : Past 4 5000000000 700000000 20317100000 19445500000 := extend_clock 19184399999 871599999 cap4_7_50_1 (by decide) (by decide +kernel)
theorem cap4_7_50_3 : Past 4 5000000000 700000000 20317100000 19710700000 := extend_clock 19445499999 606399999 cap4_7_50_2 (by decide) (by decide +kernel)
theorem cap4_7_50_4 : Past 4 5000000000 700000000 20317100000 20000000000 := extend_clock 19710699999 317099999 cap4_7_50_3 (by decide) (by decide +kernel)
theorem cap4_7_50 : Cap 4 (7/50) (203171/50000) := finish_clock cap4_7_50_4 (by decide) (by norm_num) (by norm_num)

theorem cap4_1_1_0 : Past 4 100000000 100000000 451700000 251700000 := first_clock (by decide)
theorem cap4_1_1_1 : Past 4 100000000 100000000 451700000 289800000 := extend_clock 251699999 161899999 cap4_1_1_0 (by decide) (by decide +kernel)
theorem cap4_1_1_2 : Past 4 100000000 100000000 451700000 324300000 := extend_clock 289799999 127399999 cap4_1_1_1 (by decide) (by decide +kernel)
theorem cap4_1_1_3 : Past 4 100000000 100000000 451700000 351600000 := extend_clock 324299999 100099999 cap4_1_1_2 (by decide) (by decide +kernel)
theorem cap4_1_1_4 : Past 4 100000000 100000000 451700000 400000000 := extend_clock 351599999 51699999 cap4_1_1_3 (by decide) (by decide +kernel)
theorem cap4_1_1 : Cap 4 (1/1) (4517/1000) := finish_clock cap4_1_1_4 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
