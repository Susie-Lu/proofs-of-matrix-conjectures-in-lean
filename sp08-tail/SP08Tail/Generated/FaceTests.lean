import SP08Tail.FaceBounds

/-!
Generated certificate data. 96 consecutive blocks cover all 488 catalogue indices, each block checked in a
single kernel reduction by `scalar_range` or `cap_range`.
-/

namespace IntervalSpread.Certificate
open FourFace

set_option maxRecDepth 60000
private theorem single_0 : RangeSigns .single 0 6 := scalar_range .single 0 6 (by decide +kernel)
private theorem single_6 : RangeSigns .single 6 12 := scalar_range .single 6 6 (by decide +kernel)
private theorem single_12 : RangeSigns .single 12 18 := scalar_range .single 12 6 (by decide +kernel)
private theorem single_18 : RangeSigns .single 18 24 := scalar_range .single 18 6 (by decide +kernel)
private theorem single_24 : RangeSigns .single 24 30 := scalar_range .single 24 6 (by decide +kernel)
private theorem single_30 : RangeSigns .single 30 36 := scalar_range .single 30 6 (by decide +kernel)
private theorem single_36 : RangeSigns .single 36 42 := scalar_range .single 36 6 (by decide +kernel)
private theorem single_42 : RangeSigns .single 42 48 := scalar_range .single 42 6 (by decide +kernel)
private theorem single_48 : RangeSigns .single 48 54 := scalar_range .single 48 6 (by decide +kernel)
private theorem single_54 : RangeSigns .single 54 60 := scalar_range .single 54 6 (by decide +kernel)
private theorem single_60 : RangeSigns .single 60 66 := scalar_range .single 60 6 (by decide +kernel)
private theorem single_66 : RangeSigns .single 66 72 := scalar_range .single 66 6 (by decide +kernel)
private theorem single_72 : RangeSigns .single 72 78 := scalar_range .single 72 6 (by decide +kernel)
private theorem single_78 : RangeSigns .single 78 84 := scalar_range .single 78 6 (by decide +kernel)
private theorem single_84 : RangeSigns .single 84 90 := scalar_range .single 84 6 (by decide +kernel)
private theorem single_90 : RangeSigns .single 90 96 := scalar_range .single 90 6 (by decide +kernel)
private theorem single_96 : RangeSigns .single 96 102 := scalar_range .single 96 6 (by decide +kernel)
private theorem single_102 : RangeSigns .single 102 108 := scalar_range .single 102 6 (by decide +kernel)
private theorem single_108 : RangeSigns .single 108 114 := scalar_range .single 108 6 (by decide +kernel)
private theorem single_114 : RangeSigns .single 114 116 := scalar_range .single 114 2 (by decide +kernel)

theorem complete_single_signs : RangeSigns .single 0 116 :=
  (joinRange (joinRange (joinRange (joinRange single_0 single_6) (joinRange single_12 (joinRange
    single_18 single_24))) (joinRange (joinRange single_30 single_36) (joinRange single_42 (joinRange
    single_48 single_54)))) (joinRange (joinRange (joinRange single_60 single_66) (joinRange single_72
    (joinRange single_78 single_84))) (joinRange (joinRange single_90 single_96) (joinRange single_102
    (joinRange single_108 single_114)))))

private theorem margin_0 : RangeSigns .margin 0 6 := scalar_range .margin 0 6 (by decide +kernel)
private theorem margin_6 : RangeSigns .margin 6 12 := scalar_range .margin 6 6 (by decide +kernel)
private theorem margin_12 : RangeSigns .margin 12 18 := scalar_range .margin 12 6 (by decide +kernel)
private theorem margin_18 : RangeSigns .margin 18 24 := scalar_range .margin 18 6 (by decide +kernel)
private theorem margin_24 : RangeSigns .margin 24 30 := scalar_range .margin 24 6 (by decide +kernel)
private theorem margin_30 : RangeSigns .margin 30 36 := scalar_range .margin 30 6 (by decide +kernel)
private theorem margin_36 : RangeSigns .margin 36 42 := scalar_range .margin 36 6 (by decide +kernel)
private theorem margin_42 : RangeSigns .margin 42 48 := scalar_range .margin 42 6 (by decide +kernel)
private theorem margin_48 : RangeSigns .margin 48 54 := scalar_range .margin 48 6 (by decide +kernel)
private theorem margin_54 : RangeSigns .margin 54 60 := scalar_range .margin 54 6 (by decide +kernel)
private theorem margin_60 : RangeSigns .margin 60 66 := scalar_range .margin 60 6 (by decide +kernel)
private theorem margin_66 : RangeSigns .margin 66 72 := scalar_range .margin 66 6 (by decide +kernel)
private theorem margin_72 : RangeSigns .margin 72 78 := scalar_range .margin 72 6 (by decide +kernel)
private theorem margin_78 : RangeSigns .margin 78 84 := scalar_range .margin 78 6 (by decide +kernel)
private theorem margin_84 : RangeSigns .margin 84 90 := scalar_range .margin 84 6 (by decide +kernel)
private theorem margin_90 : RangeSigns .margin 90 96 := scalar_range .margin 90 6 (by decide +kernel)
private theorem margin_96 : RangeSigns .margin 96 102 := scalar_range .margin 96 6 (by decide +kernel)
private theorem margin_102 : RangeSigns .margin 102 108 := scalar_range .margin 102 6 (by decide +kernel)
private theorem margin_108 : RangeSigns .margin 108 114 := scalar_range .margin 108 6 (by decide +kernel)
private theorem margin_114 : RangeSigns .margin 114 120 := scalar_range .margin 114 6 (by decide +kernel)
private theorem margin_120 : RangeSigns .margin 120 126 := scalar_range .margin 120 6 (by decide +kernel)
private theorem margin_126 : RangeSigns .margin 126 132 := scalar_range .margin 126 6 (by decide +kernel)
private theorem margin_132 : RangeSigns .margin 132 138 := scalar_range .margin 132 6 (by decide +kernel)
private theorem margin_138 : RangeSigns .margin 138 144 := scalar_range .margin 138 6 (by decide +kernel)
private theorem margin_144 : RangeSigns .margin 144 150 := scalar_range .margin 144 6 (by decide +kernel)
private theorem margin_150 : RangeSigns .margin 150 156 := scalar_range .margin 150 6 (by decide +kernel)
private theorem margin_156 : RangeSigns .margin 156 162 := scalar_range .margin 156 6 (by decide +kernel)
private theorem margin_162 : RangeSigns .margin 162 168 := scalar_range .margin 162 6 (by decide +kernel)
private theorem margin_168 : RangeSigns .margin 168 174 := scalar_range .margin 168 6 (by decide +kernel)
private theorem margin_174 : RangeSigns .margin 174 180 := scalar_range .margin 174 6 (by decide +kernel)
private theorem margin_180 : RangeSigns .margin 180 186 := scalar_range .margin 180 6 (by decide +kernel)
private theorem margin_186 : RangeSigns .margin 186 192 := scalar_range .margin 186 6 (by decide +kernel)

theorem complete_margin_signs : RangeSigns .margin 0 192 :=
  (joinRange (joinRange (joinRange (joinRange (joinRange margin_0 margin_6) (joinRange margin_12
    margin_18)) (joinRange (joinRange margin_24 margin_30) (joinRange margin_36 margin_42))) (joinRange
    (joinRange (joinRange margin_48 margin_54) (joinRange margin_60 margin_66)) (joinRange (joinRange
    margin_72 margin_78) (joinRange margin_84 margin_90)))) (joinRange (joinRange (joinRange (joinRange
    margin_96 margin_102) (joinRange margin_108 margin_114)) (joinRange (joinRange margin_120
    margin_126) (joinRange margin_132 margin_138))) (joinRange (joinRange (joinRange margin_144
    margin_150) (joinRange margin_156 margin_162)) (joinRange (joinRange margin_168 margin_174)
    (joinRange margin_180 margin_186)))))

private theorem edge_0 : RangeSigns .edge 0 6 := scalar_range .edge 0 6 (by decide +kernel)
private theorem edge_6 : RangeSigns .edge 6 12 := scalar_range .edge 6 6 (by decide +kernel)
private theorem edge_12 : RangeSigns .edge 12 18 := scalar_range .edge 12 6 (by decide +kernel)
private theorem edge_18 : RangeSigns .edge 18 24 := scalar_range .edge 18 6 (by decide +kernel)
private theorem edge_24 : RangeSigns .edge 24 30 := scalar_range .edge 24 6 (by decide +kernel)
private theorem edge_30 : RangeSigns .edge 30 36 := scalar_range .edge 30 6 (by decide +kernel)
private theorem edge_36 : RangeSigns .edge 36 42 := scalar_range .edge 36 6 (by decide +kernel)
private theorem edge_42 : RangeSigns .edge 42 48 := scalar_range .edge 42 6 (by decide +kernel)
private theorem edge_48 : RangeSigns .edge 48 54 := scalar_range .edge 48 6 (by decide +kernel)
private theorem edge_54 : RangeSigns .edge 54 60 := scalar_range .edge 54 6 (by decide +kernel)
private theorem edge_60 : RangeSigns .edge 60 66 := scalar_range .edge 60 6 (by decide +kernel)
private theorem edge_66 : RangeSigns .edge 66 72 := scalar_range .edge 66 6 (by decide +kernel)
private theorem edge_72 : RangeSigns .edge 72 78 := scalar_range .edge 72 6 (by decide +kernel)
private theorem edge_78 : RangeSigns .edge 78 84 := scalar_range .edge 78 6 (by decide +kernel)
private theorem edge_84 : RangeSigns .edge 84 90 := scalar_range .edge 84 6 (by decide +kernel)
private theorem edge_90 : RangeSigns .edge 90 96 := scalar_range .edge 90 6 (by decide +kernel)

theorem complete_edge_signs : RangeSigns .edge 0 96 :=
  (joinRange (joinRange (joinRange (joinRange edge_0 edge_6) (joinRange edge_12 edge_18)) (joinRange
    (joinRange edge_24 edge_30) (joinRange edge_36 edge_42))) (joinRange (joinRange (joinRange edge_48
    edge_54) (joinRange edge_60 edge_66)) (joinRange (joinRange edge_72 edge_78) (joinRange edge_84
    edge_90))))

private theorem cap_0 : RangeSigns .cap 0 3 := cap_range 0 3 (by decide +kernel)
private theorem cap_3 : RangeSigns .cap 3 6 := cap_range 3 3 (by decide +kernel)
private theorem cap_6 : RangeSigns .cap 6 9 := cap_range 6 3 (by decide +kernel)
private theorem cap_9 : RangeSigns .cap 9 12 := cap_range 9 3 (by decide +kernel)
private theorem cap_12 : RangeSigns .cap 12 15 := cap_range 12 3 (by decide +kernel)
private theorem cap_15 : RangeSigns .cap 15 18 := cap_range 15 3 (by decide +kernel)
private theorem cap_18 : RangeSigns .cap 18 21 := cap_range 18 3 (by decide +kernel)
private theorem cap_21 : RangeSigns .cap 21 24 := cap_range 21 3 (by decide +kernel)
private theorem cap_24 : RangeSigns .cap 24 27 := cap_range 24 3 (by decide +kernel)
private theorem cap_27 : RangeSigns .cap 27 30 := cap_range 27 3 (by decide +kernel)
private theorem cap_30 : RangeSigns .cap 30 33 := cap_range 30 3 (by decide +kernel)
private theorem cap_33 : RangeSigns .cap 33 36 := cap_range 33 3 (by decide +kernel)
private theorem cap_36 : RangeSigns .cap 36 39 := cap_range 36 3 (by decide +kernel)
private theorem cap_39 : RangeSigns .cap 39 42 := cap_range 39 3 (by decide +kernel)
private theorem cap_42 : RangeSigns .cap 42 45 := cap_range 42 3 (by decide +kernel)
private theorem cap_45 : RangeSigns .cap 45 48 := cap_range 45 3 (by decide +kernel)
private theorem cap_48 : RangeSigns .cap 48 51 := cap_range 48 3 (by decide +kernel)
private theorem cap_51 : RangeSigns .cap 51 54 := cap_range 51 3 (by decide +kernel)
private theorem cap_54 : RangeSigns .cap 54 57 := cap_range 54 3 (by decide +kernel)
private theorem cap_57 : RangeSigns .cap 57 60 := cap_range 57 3 (by decide +kernel)
private theorem cap_60 : RangeSigns .cap 60 63 := cap_range 60 3 (by decide +kernel)
private theorem cap_63 : RangeSigns .cap 63 66 := cap_range 63 3 (by decide +kernel)
private theorem cap_66 : RangeSigns .cap 66 69 := cap_range 66 3 (by decide +kernel)
private theorem cap_69 : RangeSigns .cap 69 72 := cap_range 69 3 (by decide +kernel)
private theorem cap_72 : RangeSigns .cap 72 75 := cap_range 72 3 (by decide +kernel)
private theorem cap_75 : RangeSigns .cap 75 78 := cap_range 75 3 (by decide +kernel)
private theorem cap_78 : RangeSigns .cap 78 81 := cap_range 78 3 (by decide +kernel)
private theorem cap_81 : RangeSigns .cap 81 84 := cap_range 81 3 (by decide +kernel)

theorem complete_cap_signs : RangeSigns .cap 0 84 :=
  (joinRange (joinRange (joinRange (joinRange cap_0 (joinRange cap_3 cap_6)) (joinRange (joinRange cap_9
    cap_12) (joinRange cap_15 cap_18))) (joinRange (joinRange cap_21 (joinRange cap_24 cap_27))
    (joinRange (joinRange cap_30 cap_33) (joinRange cap_36 cap_39)))) (joinRange (joinRange (joinRange
    cap_42 (joinRange cap_45 cap_48)) (joinRange (joinRange cap_51 cap_54) (joinRange cap_57 cap_60)))
    (joinRange (joinRange cap_63 (joinRange cap_66 cap_69)) (joinRange (joinRange cap_72 cap_75)
    (joinRange cap_78 cap_81)))))

end IntervalSpread.Certificate
