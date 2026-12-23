import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap3_7_50_0 : Past 3 5000000000 700000000 15187100000 14137100000 := first_clock (by decide)
theorem cap3_7_50_1 : Past 3 5000000000 700000000 15187100000 14762200000 := extend_clock 14137099999 424899999 cap3_7_50_0 (by decide) (by decide +kernel)
theorem cap3_7_50_2 : Past 3 5000000000 700000000 15187100000 15000000000 := extend_clock 14762199999 187099999 cap3_7_50_1 (by decide) (by decide +kernel)
theorem cap3_7_50 : Cap 3 (7/50) (151871/50000) := finish_clock cap3_7_50_2 (by decide) (by norm_num) (by norm_num)

theorem cap3_1_1_0 : Past 3 100000000 100000000 336100000 186100000 := first_clock (by decide)
theorem cap3_1_1_1 : Past 3 100000000 100000000 336100000 255900000 := extend_clock 186099999 80199999 cap3_1_1_0 (by decide) (by decide +kernel)
theorem cap3_1_1_2 : Past 3 100000000 100000000 336100000 300000000 := extend_clock 255899999 36099999 cap3_1_1_1 (by decide) (by decide +kernel)
theorem cap3_1_1 : Cap 3 (1/1) (3361/1000) := finish_clock cap3_1_1_2 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
