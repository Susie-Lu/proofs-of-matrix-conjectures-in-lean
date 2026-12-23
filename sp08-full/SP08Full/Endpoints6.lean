import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap6_7_50_0 : Past 6 5000000000 700000000 30489400000 28389400000 := first_clock (by decide)
theorem cap6_7_50_1 : Past 6 5000000000 700000000 30489400000 28841500000 := extend_clock 28389399999 1647899999 cap6_7_50_0 (by decide) (by decide +kernel)
theorem cap6_7_50_2 : Past 6 5000000000 700000000 30489400000 29014900000 := extend_clock 28841499999 1474499999 cap6_7_50_1 (by decide) (by decide +kernel)
theorem cap6_7_50_3 : Past 6 5000000000 700000000 30489400000 29218200000 := extend_clock 29014899999 1271199999 cap6_7_50_2 (by decide) (by decide +kernel)
theorem cap6_7_50_4 : Past 6 5000000000 700000000 30489400000 29356700000 := extend_clock 29218199999 1132699999 cap6_7_50_3 (by decide) (by decide +kernel)
theorem cap6_7_50_5 : Past 6 5000000000 700000000 30489400000 29582000000 := extend_clock 29356699999 907399999 cap6_7_50_4 (by decide) (by decide +kernel)
theorem cap6_7_50_6 : Past 6 5000000000 700000000 30489400000 29707400000 := extend_clock 29581999999 781999999 cap6_7_50_5 (by decide) (by decide +kernel)
theorem cap6_7_50_7 : Past 6 5000000000 700000000 30489400000 30000000000 := extend_clock 29707399999 489399999 cap6_7_50_6 (by decide) (by decide +kernel)
theorem cap6_7_50 : Cap 6 (7/50) (152447/25000) := finish_clock cap6_7_50_7 (by decide) (by norm_num) (by norm_num)

theorem cap6_1_1_0 : Past 6 100000000 100000000 691600000 391600000 := first_clock (by decide)
theorem cap6_1_1_1 : Past 6 100000000 100000000 691600000 454100000 := extend_clock 391599999 237499999 cap6_1_1_0 (by decide) (by decide +kernel)
theorem cap6_1_1_2 : Past 6 100000000 100000000 691600000 491500000 := extend_clock 454099999 200099999 cap6_1_1_1 (by decide) (by decide +kernel)
theorem cap6_1_1_3 : Past 6 100000000 100000000 691600000 509200000 := extend_clock 491499999 182399999 cap6_1_1_2 (by decide) (by decide +kernel)
theorem cap6_1_1_4 : Past 6 100000000 100000000 691600000 529700000 := extend_clock 509199999 161899999 cap6_1_1_3 (by decide) (by decide +kernel)
theorem cap6_1_1_5 : Past 6 100000000 100000000 691600000 559300000 := extend_clock 529699999 132299999 cap6_1_1_4 (by decide) (by decide +kernel)
theorem cap6_1_1_6 : Past 6 100000000 100000000 691600000 600000000 := extend_clock 559299999 91599999 cap6_1_1_5 (by decide) (by decide +kernel)
theorem cap6_1_1 : Cap 6 (1/1) (1729/250) := finish_clock cap6_1_1_6 (by decide) (by norm_num) (by norm_num)

theorem cap6_57_100_0 : Past 6 10000000000 5700000000 64214100000 47114100000 := first_clock (by decide)
theorem cap6_57_100_1 : Past 6 10000000000 5700000000 64214100000 49964400000 := extend_clock 47114099999 14249699999 cap6_57_100_0 (by decide) (by decide +kernel)
theorem cap6_57_100_2 : Past 6 10000000000 5700000000 64214100000 52106300000 := extend_clock 49964399999 12107799999 cap6_57_100_1 (by decide) (by decide +kernel)
theorem cap6_57_100_3 : Past 6 10000000000 5700000000 64214100000 53841000000 := extend_clock 52106299999 10373099999 cap6_57_100_2 (by decide) (by decide +kernel)
theorem cap6_57_100_4 : Past 6 10000000000 5700000000 64214100000 54991300000 := extend_clock 53840999999 9222799999 cap6_57_100_3 (by decide) (by decide +kernel)
theorem cap6_57_100_5 : Past 6 10000000000 5700000000 64214100000 56652000000 := extend_clock 54991299999 7562099999 cap6_57_100_4 (by decide) (by decide +kernel)
theorem cap6_57_100_6 : Past 6 10000000000 5700000000 64214100000 57629900000 := extend_clock 56651999999 6584199999 cap6_57_100_5 (by decide) (by decide +kernel)
theorem cap6_57_100_7 : Past 6 10000000000 5700000000 64214100000 60000000000 := extend_clock 57629899999 4214099999 cap6_57_100_6 (by decide) (by decide +kernel)
theorem cap6_57_100 : Cap 6 (57/100) (642141/100000) := finish_clock cap6_57_100_7 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
