import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap7_7_50_0 : Past 7 5000000000 700000000 35600200000 33150200000 := first_clock (by decide)
theorem cap7_7_50_1 : Past 7 5000000000 700000000 35600200000 33593800000 := extend_clock 33150199999 2006399999 cap7_7_50_0 (by decide) (by decide +kernel)
theorem cap7_7_50_2 : Past 7 5000000000 700000000 35600200000 33851100000 := extend_clock 33593799999 1749099999 cap7_7_50_1 (by decide) (by decide +kernel)
theorem cap7_7_50_3 : Past 7 5000000000 700000000 35600200000 34111400000 := extend_clock 33851099999 1488799999 cap7_7_50_2 (by decide) (by decide +kernel)
theorem cap7_7_50_4 : Past 7 5000000000 700000000 35600200000 34200100000 := extend_clock 34111399999 1400099999 cap7_7_50_3 (by decide) (by decide +kernel)
theorem cap7_7_50_5 : Past 7 5000000000 700000000 35600200000 34325500000 := extend_clock 34200099999 1274699999 cap7_7_50_4 (by decide) (by decide +kernel)
theorem cap7_7_50_6 : Past 7 5000000000 700000000 35600200000 34467500000 := extend_clock 34325499999 1132699999 cap7_7_50_5 (by decide) (by decide +kernel)
theorem cap7_7_50_7 : Past 7 5000000000 700000000 35600200000 34676300000 := extend_clock 34467499999 923899999 cap7_7_50_6 (by decide) (by decide +kernel)
theorem cap7_7_50_8 : Past 7 5000000000 700000000 35600200000 34768500000 := extend_clock 34676299999 831699999 cap7_7_50_7 (by decide) (by decide +kernel)
theorem cap7_7_50_9 : Past 7 5000000000 700000000 35600200000 35000000000 := extend_clock 34768499999 600199999 cap7_7_50_8 (by decide) (by decide +kernel)
theorem cap7_7_50 : Cap 7 (7/50) (178001/25000) := finish_clock cap7_7_50_9 (by decide) (by norm_num) (by norm_num)

theorem cap7_1_1_0 : Past 7 100000000 100000000 796300000 446300000 := first_clock (by decide)
theorem cap7_1_1_1 : Past 7 100000000 100000000 796300000 501700000 := extend_clock 446299999 294599999 cap7_1_1_0 (by decide) (by decide +kernel)
theorem cap7_1_1_2 : Past 7 100000000 100000000 796300000 526800000 := extend_clock 501699999 269499999 cap7_1_1_1 (by decide) (by decide +kernel)
theorem cap7_1_1_3 : Past 7 100000000 100000000 796300000 557800000 := extend_clock 526799999 238499999 cap7_1_1_2 (by decide) (by decide +kernel)
theorem cap7_1_1_4 : Past 7 100000000 100000000 796300000 578200000 := extend_clock 557799999 218099999 cap7_1_1_3 (by decide) (by decide +kernel)
theorem cap7_1_1_5 : Past 7 100000000 100000000 796300000 596200000 := extend_clock 578199999 200099999 cap7_1_1_4 (by decide) (by decide +kernel)
theorem cap7_1_1_6 : Past 7 100000000 100000000 796300000 613400000 := extend_clock 596199999 182899999 cap7_1_1_5 (by decide) (by decide +kernel)
theorem cap7_1_1_7 : Past 7 100000000 100000000 796300000 632300000 := extend_clock 613399999 163999999 cap7_1_1_6 (by decide) (by decide +kernel)
theorem cap7_1_1_8 : Past 7 100000000 100000000 796300000 661200000 := extend_clock 632299999 135099999 cap7_1_1_7 (by decide) (by decide +kernel)
theorem cap7_1_1_9 : Past 7 100000000 100000000 796300000 671800000 := extend_clock 661199999 124499999 cap7_1_1_8 (by decide) (by decide +kernel)
theorem cap7_1_1_10 : Past 7 100000000 100000000 796300000 700000000 := extend_clock 671799999 96299999 cap7_1_1_9 (by decide) (by decide +kernel)
theorem cap7_1_1 : Cap 7 (1/1) (7963/1000) := finish_clock cap7_1_1_10 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
