import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap9_7_50_0 : Past 9 5000000000 700000000 45783300000 42633300000 := first_clock (by decide)
theorem cap9_7_50_1 : Past 9 5000000000 700000000 45783300000 43129300000 := extend_clock 42633299999 2653999999 cap9_7_50_0 (by decide) (by decide +kernel)
theorem cap9_7_50_2 : Past 9 5000000000 700000000 45783300000 43433000000 := extend_clock 43129299999 2350299999 cap9_7_50_1 (by decide) (by decide +kernel)
theorem cap9_7_50_3 : Past 9 5000000000 700000000 45783300000 43646200000 := extend_clock 43432999999 2137099999 cap9_7_50_2 (by decide) (by decide +kernel)
theorem cap9_7_50_4 : Past 9 5000000000 700000000 45783300000 43775400000 := extend_clock 43646199999 2007899999 cap9_7_50_3 (by decide) (by decide +kernel)
theorem cap9_7_50_5 : Past 9 5000000000 700000000 45783300000 43898900000 := extend_clock 43775399999 1884399999 cap9_7_50_4 (by decide) (by decide +kernel)
theorem cap9_7_50_6 : Past 9 5000000000 700000000 45783300000 44010200000 := extend_clock 43898899999 1773099999 cap9_7_50_5 (by decide) (by decide +kernel)
theorem cap9_7_50_7 : Past 9 5000000000 700000000 45783300000 44140700000 := extend_clock 44010199999 1642599999 cap9_7_50_6 (by decide) (by decide +kernel)
theorem cap9_7_50_8 : Past 9 5000000000 700000000 45783300000 44254200000 := extend_clock 44140699999 1529099999 cap9_7_50_7 (by decide) (by decide +kernel)
theorem cap9_7_50_9 : Past 9 5000000000 700000000 45783300000 44383200000 := extend_clock 44254199999 1400099999 cap9_7_50_8 (by decide) (by decide +kernel)
theorem cap9_7_50_10 : Past 9 5000000000 700000000 45783300000 44479700000 := extend_clock 44383199999 1303599999 cap9_7_50_9 (by decide) (by decide +kernel)
theorem cap9_7_50_11 : Past 9 5000000000 700000000 45783300000 44650600000 := extend_clock 44479699999 1132699999 cap9_7_50_10 (by decide) (by decide +kernel)
theorem cap9_7_50_12 : Past 9 5000000000 700000000 45783300000 44830500000 := extend_clock 44650599999 952799999 cap9_7_50_11 (by decide) (by decide +kernel)
theorem cap9_7_50_13 : Past 9 5000000000 700000000 45783300000 45000000000 := extend_clock 44830499999 783299999 cap9_7_50_12 (by decide) (by decide +kernel)
theorem cap9_7_50 : Cap 9 (7/50) (457833/50000) := finish_clock cap9_7_50_13 (by decide) (by norm_num) (by norm_num)

theorem cap9_2_5_0 : Past 9 500000000 200000000 4728300000 3828300000 := first_clock (by decide)
theorem cap9_2_5_1 : Past 9 500000000 200000000 4728300000 3970000000 := extend_clock 3828299999 758299999 cap9_2_5_0 (by decide) (by decide +kernel)
theorem cap9_2_5_2 : Past 9 500000000 200000000 4728300000 4055600000 := extend_clock 3969999999 672699999 cap9_2_5_1 (by decide) (by decide +kernel)
theorem cap9_2_5_3 : Past 9 500000000 200000000 4728300000 4117600000 := extend_clock 4055599999 610699999 cap9_2_5_2 (by decide) (by decide +kernel)
theorem cap9_2_5_4 : Past 9 500000000 200000000 4728300000 4154400000 := extend_clock 4117599999 573899999 cap9_2_5_3 (by decide) (by decide +kernel)
theorem cap9_2_5_5 : Past 9 500000000 200000000 4728300000 4181800000 := extend_clock 4154399999 546499999 cap9_2_5_4 (by decide) (by decide +kernel)
theorem cap9_2_5_6 : Past 9 500000000 200000000 4728300000 4199000000 := extend_clock 4181799999 529299999 cap9_2_5_5 (by decide) (by decide +kernel)
theorem cap9_2_5_7 : Past 9 500000000 200000000 4728300000 4219500000 := extend_clock 4198999999 508799999 cap9_2_5_6 (by decide) (by decide +kernel)
theorem cap9_2_5_8 : Past 9 500000000 200000000 4728300000 4250200000 := extend_clock 4219499999 478099999 cap9_2_5_7 (by decide) (by decide +kernel)
theorem cap9_2_5_9 : Past 9 500000000 200000000 4728300000 4288300000 := extend_clock 4250199999 439999999 cap9_2_5_8 (by decide) (by decide +kernel)
theorem cap9_2_5_10 : Past 9 500000000 200000000 4728300000 4305900000 := extend_clock 4288299999 422399999 cap9_2_5_9 (by decide) (by decide +kernel)
theorem cap9_2_5_11 : Past 9 500000000 200000000 4728300000 4328200000 := extend_clock 4305899999 400099999 cap9_2_5_10 (by decide) (by decide +kernel)
theorem cap9_2_5_12 : Past 9 500000000 200000000 4728300000 4346800000 := extend_clock 4328199999 381499999 cap9_2_5_11 (by decide) (by decide +kernel)
theorem cap9_2_5_13 : Past 9 500000000 200000000 4728300000 4361600000 := extend_clock 4346799999 366699999 cap9_2_5_12 (by decide) (by decide +kernel)
theorem cap9_2_5_14 : Past 9 500000000 200000000 4728300000 4404600000 := extend_clock 4361599999 323699999 cap9_2_5_13 (by decide) (by decide +kernel)
theorem cap9_2_5_15 : Past 9 500000000 200000000 4728300000 4454700000 := extend_clock 4404599999 273599999 cap9_2_5_14 (by decide) (by decide +kernel)
theorem cap9_2_5_16 : Past 9 500000000 200000000 4728300000 4500000000 := extend_clock 4454699999 228299999 cap9_2_5_15 (by decide) (by decide +kernel)
theorem cap9_2_5 : Cap 9 (2/5) (47283/5000) := finish_clock cap9_2_5_16 (by decide) (by norm_num) (by norm_num)

theorem cap9_1_1_0 : Past 9 100000000 100000000 1031400000 581400000 := first_clock (by decide)
theorem cap9_1_1_1 : Past 9 100000000 100000000 1031400000 652200000 := extend_clock 581399999 379199999 cap9_1_1_0 (by decide) (by decide +kernel)
theorem cap9_1_1_2 : Past 9 100000000 100000000 1031400000 693700000 := extend_clock 652199999 337699999 cap9_1_1_1 (by decide) (by decide +kernel)
theorem cap9_1_1_3 : Past 9 100000000 100000000 1031400000 725400000 := extend_clock 693699999 305999999 cap9_1_1_2 (by decide) (by decide +kernel)
theorem cap9_1_1_4 : Past 9 100000000 100000000 1031400000 744300000 := extend_clock 725399999 287099999 cap9_1_1_3 (by decide) (by decide +kernel)
theorem cap9_1_1_5 : Past 9 100000000 100000000 1031400000 760600000 := extend_clock 744299999 270799999 cap9_1_1_4 (by decide) (by decide +kernel)
theorem cap9_1_1_6 : Past 9 100000000 100000000 1031400000 774500000 := extend_clock 760599999 256899999 cap9_1_1_5 (by decide) (by decide +kernel)
theorem cap9_1_1_7 : Past 9 100000000 100000000 1031400000 790300000 := extend_clock 774499999 241099999 cap9_1_1_6 (by decide) (by decide +kernel)
theorem cap9_1_1_8 : Past 9 100000000 100000000 1031400000 807900000 := extend_clock 790299999 223499999 cap9_1_1_7 (by decide) (by decide +kernel)
theorem cap9_1_1_9 : Past 9 100000000 100000000 1031400000 825200000 := extend_clock 807899999 206199999 cap9_1_1_8 (by decide) (by decide +kernel)
theorem cap9_1_1_10 : Past 9 100000000 100000000 1031400000 831300000 := extend_clock 825199999 200099999 cap9_1_1_9 (by decide) (by decide +kernel)
theorem cap9_1_1_11 : Past 9 100000000 100000000 1031400000 857800000 := extend_clock 831299999 173599999 cap9_1_1_10 (by decide) (by decide +kernel)
theorem cap9_1_1_12 : Past 9 100000000 100000000 1031400000 893200000 := extend_clock 857799999 138199999 cap9_1_1_11 (by decide) (by decide +kernel)
theorem cap9_1_1_13 : Past 9 100000000 100000000 1031400000 900000000 := extend_clock 893199999 131399999 cap9_1_1_12 (by decide) (by decide +kernel)
theorem cap9_1_1 : Cap 9 (1/1) (5157/500) := finish_clock cap9_1_1_13 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
