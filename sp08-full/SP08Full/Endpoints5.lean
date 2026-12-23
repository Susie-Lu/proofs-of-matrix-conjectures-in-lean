import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap5_7_50_0 : Past 5 5000000000 700000000 25406200000 23656200000 := first_clock (by decide)
theorem cap5_7_50_1 : Past 5 5000000000 700000000 25406200000 24006100000 := extend_clock 23656199999 1400099999 cap5_7_50_0 (by decide) (by decide +kernel)
theorem cap5_7_50_2 : Past 5 5000000000 700000000 25406200000 24138600000 := extend_clock 24006099999 1267599999 cap5_7_50_1 (by decide) (by decide +kernel)
theorem cap5_7_50_3 : Past 5 5000000000 700000000 25406200000 24273500000 := extend_clock 24138599999 1132699999 cap5_7_50_2 (by decide) (by decide +kernel)
theorem cap5_7_50_4 : Past 5 5000000000 700000000 25406200000 24516400000 := extend_clock 24273499999 889799999 cap5_7_50_3 (by decide) (by decide +kernel)
theorem cap5_7_50_5 : Past 5 5000000000 700000000 25406200000 24694000000 := extend_clock 24516399999 712199999 cap5_7_50_4 (by decide) (by decide +kernel)
theorem cap5_7_50_6 : Past 5 5000000000 700000000 25406200000 25000000000 := extend_clock 24693999999 406199999 cap5_7_50_5 (by decide) (by decide +kernel)
theorem cap5_7_50 : Cap 5 (7/50) (127031/25000) := finish_clock cap5_7_50_6 (by decide) (by norm_num) (by norm_num)

theorem cap5_2_3_0 : Past 5 300000000 200000000 1622100000 1122100000 := first_clock (by decide)
theorem cap5_2_3_1 : Past 5 300000000 200000000 1622100000 1222000000 := extend_clock 1122099999 400099999 cap5_2_3_0 (by decide) (by decide +kernel)
theorem cap5_2_3_2 : Past 5 300000000 200000000 1622100000 1258900000 := extend_clock 1221999999 363199999 cap5_2_3_1 (by decide) (by decide +kernel)
theorem cap5_2_3_3 : Past 5 300000000 200000000 1622100000 1298400000 := extend_clock 1258899999 323699999 cap5_2_3_2 (by decide) (by decide +kernel)
theorem cap5_2_3_4 : Past 5 300000000 200000000 1622100000 1364400000 := extend_clock 1298399999 257699999 cap5_2_3_3 (by decide) (by decide +kernel)
theorem cap5_2_3_5 : Past 5 300000000 200000000 1622100000 1406400000 := extend_clock 1364399999 215699999 cap5_2_3_4 (by decide) (by decide +kernel)
theorem cap5_2_3_6 : Past 5 300000000 200000000 1622100000 1500000000 := extend_clock 1406399999 122099999 cap5_2_3_5 (by decide) (by decide +kernel)
theorem cap5_2_3 : Cap 5 (2/3) (5407/1000) := finish_clock cap5_2_3_6 (by decide) (by norm_num) (by norm_num)

theorem cap5_1_1_0 : Past 5 100000000 100000000 572600000 322600000 := first_clock (by decide)
theorem cap5_1_1_1 : Past 5 100000000 100000000 572600000 372500000 := extend_clock 322599999 200099999 cap5_1_1_0 (by decide) (by decide +kernel)
theorem cap5_1_1_2 : Past 5 100000000 100000000 572600000 390700000 := extend_clock 372499999 181899999 cap5_1_1_1 (by decide) (by decide +kernel)
theorem cap5_1_1_3 : Past 5 100000000 100000000 572600000 410700000 := extend_clock 390699999 161899999 cap5_1_1_2 (by decide) (by decide +kernel)
theorem cap5_1_1_4 : Past 5 100000000 100000000 572600000 442600000 := extend_clock 410699999 129999999 cap5_1_1_3 (by decide) (by decide +kernel)
theorem cap5_1_1_5 : Past 5 100000000 100000000 572600000 461200000 := extend_clock 442599999 111399999 cap5_1_1_4 (by decide) (by decide +kernel)
theorem cap5_1_1_6 : Past 5 100000000 100000000 572600000 500000000 := extend_clock 461199999 72599999 cap5_1_1_5 (by decide) (by decide +kernel)
theorem cap5_1_1 : Cap 5 (1/1) (2863/500) := finish_clock cap5_1_1_6 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
