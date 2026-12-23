import FastCover

section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false
theorem cap8_7_50_0 : Past 8 5000000000 700000000 40709700000 37909700000 := first_clock (by decide)
theorem cap8_7_50_1 : Past 8 5000000000 700000000 40709700000 38364100000 := extend_clock 37909699999 2345599999 cap8_7_50_0 (by decide) (by decide +kernel)
theorem cap8_7_50_2 : Past 8 5000000000 700000000 40709700000 38702500000 := extend_clock 38364099999 2007199999 cap8_7_50_1 (by decide) (by decide +kernel)
theorem cap8_7_50_3 : Past 8 5000000000 700000000 40709700000 38868100000 := extend_clock 38702499999 1841599999 cap8_7_50_2 (by decide) (by decide +kernel)
theorem cap8_7_50_4 : Past 8 5000000000 700000000 40709700000 39047700000 := extend_clock 38868099999 1661999999 cap8_7_50_3 (by decide) (by decide +kernel)
theorem cap8_7_50_5 : Past 8 5000000000 700000000 40709700000 39200400000 := extend_clock 39047699999 1509299999 cap8_7_50_4 (by decide) (by decide +kernel)
theorem cap8_7_50_6 : Past 8 5000000000 700000000 40709700000 39309600000 := extend_clock 39200399999 1400099999 cap8_7_50_5 (by decide) (by decide +kernel)
theorem cap8_7_50_7 : Past 8 5000000000 700000000 40709700000 39431500000 := extend_clock 39309599999 1278199999 cap8_7_50_6 (by decide) (by decide +kernel)
theorem cap8_7_50_8 : Past 8 5000000000 700000000 40709700000 39577000000 := extend_clock 39431499999 1132699999 cap8_7_50_7 (by decide) (by decide +kernel)
theorem cap8_7_50_9 : Past 8 5000000000 700000000 40709700000 39770600000 := extend_clock 39576999999 939099999 cap8_7_50_8 (by decide) (by decide +kernel)
theorem cap8_7_50_10 : Past 8 5000000000 700000000 40709700000 40000000000 := extend_clock 39770599999 709699999 cap8_7_50_9 (by decide) (by decide +kernel)
theorem cap8_7_50 : Cap 8 (7/50) (407097/50000) := finish_clock cap8_7_50_10 (by decide) (by norm_num) (by norm_num)

theorem cap8_4_5_0 : Past 8 500000000 400000000 4419200000 2819200000 := first_clock (by decide)
theorem cap8_4_5_1 : Past 8 500000000 400000000 4419200000 3072900000 := extend_clock 2819199999 1346299999 cap8_4_5_0 (by decide) (by decide +kernel)
theorem cap8_4_5_2 : Past 8 500000000 400000000 4419200000 3197900000 := extend_clock 3072899999 1221299999 cap8_4_5_1 (by decide) (by decide +kernel)
theorem cap8_4_5_3 : Past 8 500000000 400000000 4419200000 3271400000 := extend_clock 3197899999 1147799999 cap8_4_5_2 (by decide) (by decide +kernel)
theorem cap8_4_5_4 : Past 8 500000000 400000000 4419200000 3340200000 := extend_clock 3271399999 1078999999 cap8_4_5_3 (by decide) (by decide +kernel)
theorem cap8_4_5_5 : Past 8 500000000 400000000 4419200000 3401500000 := extend_clock 3340199999 1017699999 cap8_4_5_4 (by decide) (by decide +kernel)
theorem cap8_4_5_6 : Past 8 500000000 400000000 4419200000 3463300000 := extend_clock 3401499999 955899999 cap8_4_5_5 (by decide) (by decide +kernel)
theorem cap8_4_5_7 : Past 8 500000000 400000000 4419200000 3476100000 := extend_clock 3463299999 943099999 cap8_4_5_6 (by decide) (by decide +kernel)
theorem cap8_4_5_8 : Past 8 500000000 400000000 4419200000 3540500000 := extend_clock 3476099999 878699999 cap8_4_5_7 (by decide) (by decide +kernel)
theorem cap8_4_5_9 : Past 8 500000000 400000000 4419200000 3574500000 := extend_clock 3540499999 844699999 cap8_4_5_8 (by decide) (by decide +kernel)
theorem cap8_4_5_10 : Past 8 500000000 400000000 4419200000 3619100000 := extend_clock 3574499999 800099999 cap8_4_5_9 (by decide) (by decide +kernel)
theorem cap8_4_5_11 : Past 8 500000000 400000000 4419200000 3665200000 := extend_clock 3619099999 753999999 cap8_4_5_10 (by decide) (by decide +kernel)
theorem cap8_4_5_12 : Past 8 500000000 400000000 4419200000 3686400000 := extend_clock 3665199999 732799999 cap8_4_5_11 (by decide) (by decide +kernel)
theorem cap8_4_5_13 : Past 8 500000000 400000000 4419200000 3749300000 := extend_clock 3686399999 669899999 cap8_4_5_12 (by decide) (by decide +kernel)
theorem cap8_4_5_14 : Past 8 500000000 400000000 4419200000 3856500000 := extend_clock 3749299999 562699999 cap8_4_5_13 (by decide) (by decide +kernel)
theorem cap8_4_5_15 : Past 8 500000000 400000000 4419200000 3908400000 := extend_clock 3856499999 510799999 cap8_4_5_14 (by decide) (by decide +kernel)
theorem cap8_4_5_16 : Past 8 500000000 400000000 4419200000 4000000000 := extend_clock 3908399999 419199999 cap8_4_5_15 (by decide) (by decide +kernel)
theorem cap8_4_5 : Cap 8 (4/5) (5524/625) := finish_clock cap8_4_5_16 (by decide) (by norm_num) (by norm_num)

theorem cap8_1_1_0 : Past 8 100000000 100000000 920200000 520200000 := first_clock (by decide)
theorem cap8_1_1_1 : Past 8 100000000 100000000 920200000 583100000 := extend_clock 520199999 337099999 cap8_1_1_0 (by decide) (by decide +kernel)
theorem cap8_1_1_2 : Past 8 100000000 100000000 920200000 625600000 := extend_clock 583099999 294599999 cap8_1_1_1 (by decide) (by decide +kernel)
theorem cap8_1_1_3 : Past 8 100000000 100000000 920200000 650100000 := extend_clock 625599999 270099999 cap8_1_1_2 (by decide) (by decide +kernel)
theorem cap8_1_1_4 : Past 8 100000000 100000000 920200000 680700000 := extend_clock 650099999 239499999 cap8_1_1_3 (by decide) (by decide +kernel)
theorem cap8_1_1_5 : Past 8 100000000 100000000 920200000 699300000 := extend_clock 680699999 220899999 cap8_1_1_4 (by decide) (by decide +kernel)
theorem cap8_1_1_6 : Past 8 100000000 100000000 920200000 720100000 := extend_clock 699299999 200099999 cap8_1_1_5 (by decide) (by decide +kernel)
theorem cap8_1_1_7 : Past 8 100000000 100000000 920200000 736800000 := extend_clock 720099999 183399999 cap8_1_1_6 (by decide) (by decide +kernel)
theorem cap8_1_1_8 : Past 8 100000000 100000000 920200000 760000000 := extend_clock 736799999 160199999 cap8_1_1_7 (by decide) (by decide +kernel)
theorem cap8_1_1_9 : Past 8 100000000 100000000 920200000 791500000 := extend_clock 759999999 128699999 cap8_1_1_8 (by decide) (by decide +kernel)
theorem cap8_1_1_10 : Past 8 100000000 100000000 920200000 800000000 := extend_clock 791499999 120199999 cap8_1_1_9 (by decide) (by decide +kernel)
theorem cap8_1_1 : Cap 8 (1/1) (4601/500) := finish_clock cap8_1_1_10 (by decide) (by norm_num) (by norm_num)

end IntervalSpread.WordFlow.Fast
end
