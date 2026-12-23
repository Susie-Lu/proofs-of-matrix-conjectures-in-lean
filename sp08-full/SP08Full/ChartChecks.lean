import Coverage

/-! # Kernel checks of 380, 328 and 132 reduced polynomials -/

namespace IntervalSpread.Certificate
open FourFace
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def singleRow := chartAt true FarCoverSingle.charts
theorem single0 : BeforeRow singleRow 0 := firstRow _
theorem single12 : BeforeRow singleRow 12 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single0
theorem single24 : BeforeRow singleRow 24 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single12
theorem single36 : BeforeRow singleRow 36 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single24
theorem single48 : BeforeRow singleRow 48 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single36
theorem single60 : BeforeRow singleRow 60 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single48
theorem single72 : BeforeRow singleRow 72 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single60
theorem single84 : BeforeRow singleRow 84 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single72
theorem single96 : BeforeRow singleRow 96 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single84
theorem single108 : BeforeRow singleRow 108 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single96
theorem single120 : BeforeRow singleRow 120 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single108
theorem single132 : BeforeRow singleRow 132 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single120
theorem single144 : BeforeRow singleRow 144 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single132
theorem single156 : BeforeRow singleRow 156 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single144
theorem single168 : BeforeRow singleRow 168 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single156
theorem single180 : BeforeRow singleRow 180 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single168
theorem single192 : BeforeRow singleRow 192 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single180
theorem single204 : BeforeRow singleRow 204 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single192
theorem single216 : BeforeRow singleRow 216 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single204
theorem single228 : BeforeRow singleRow 228 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single216
theorem single240 : BeforeRow singleRow 240 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single228
theorem single252 : BeforeRow singleRow 252 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single240
theorem single264 : BeforeRow singleRow 264 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single252
theorem single276 : BeforeRow singleRow 276 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single264
theorem single288 : BeforeRow singleRow 288 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single276
theorem single300 : BeforeRow singleRow 300 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single288
theorem single312 : BeforeRow singleRow 312 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single300
theorem single324 : BeforeRow singleRow 324 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single312
theorem single336 : BeforeRow singleRow 336 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single324
theorem single348 : BeforeRow singleRow 348 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single336
theorem single360 : BeforeRow singleRow 360 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single348
theorem single372 : BeforeRow singleRow 372 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact single360
theorem single380 : BeforeRow singleRow 380 := by
  iterate 8 refine nextRow ?_ (by decide +kernel)
  exact single372

def marginRow := chartAt false FarCoverMargin.charts
theorem margin0 : BeforeRow marginRow 0 := firstRow _
theorem margin12 : BeforeRow marginRow 12 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin0
theorem margin24 : BeforeRow marginRow 24 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin12
theorem margin36 : BeforeRow marginRow 36 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin24
theorem margin48 : BeforeRow marginRow 48 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin36
theorem margin60 : BeforeRow marginRow 60 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin48
theorem margin72 : BeforeRow marginRow 72 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin60
theorem margin84 : BeforeRow marginRow 84 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin72
theorem margin96 : BeforeRow marginRow 96 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin84
theorem margin108 : BeforeRow marginRow 108 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin96
theorem margin120 : BeforeRow marginRow 120 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin108
theorem margin132 : BeforeRow marginRow 132 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin120
theorem margin144 : BeforeRow marginRow 144 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin132
theorem margin156 : BeforeRow marginRow 156 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin144
theorem margin168 : BeforeRow marginRow 168 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin156
theorem margin180 : BeforeRow marginRow 180 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin168
theorem margin192 : BeforeRow marginRow 192 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin180
theorem margin204 : BeforeRow marginRow 204 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin192
theorem margin216 : BeforeRow marginRow 216 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin204
theorem margin228 : BeforeRow marginRow 228 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin216
theorem margin240 : BeforeRow marginRow 240 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin228
theorem margin252 : BeforeRow marginRow 252 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin240
theorem margin264 : BeforeRow marginRow 264 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin252
theorem margin276 : BeforeRow marginRow 276 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin264
theorem margin288 : BeforeRow marginRow 288 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin276
theorem margin300 : BeforeRow marginRow 300 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin288
theorem margin312 : BeforeRow marginRow 312 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin300
theorem margin324 : BeforeRow marginRow 324 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact margin312
theorem margin328 : BeforeRow marginRow 328 := by
  iterate 4 refine nextRow ?_ (by decide +kernel)
  exact margin324

def edgeRow := chartAt false FarCoverEdge.charts
theorem edge0 : BeforeRow edgeRow 0 := firstRow _
theorem edge12 : BeforeRow edgeRow 12 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge0
theorem edge24 : BeforeRow edgeRow 24 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge12
theorem edge36 : BeforeRow edgeRow 36 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge24
theorem edge48 : BeforeRow edgeRow 48 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge36
theorem edge60 : BeforeRow edgeRow 60 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge48
theorem edge72 : BeforeRow edgeRow 72 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge60
theorem edge84 : BeforeRow edgeRow 84 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge72
theorem edge96 : BeforeRow edgeRow 96 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge84
theorem edge108 : BeforeRow edgeRow 108 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge96
theorem edge120 : BeforeRow edgeRow 120 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge108
theorem edge132 : BeforeRow edgeRow 132 := by
  iterate 12 refine nextRow ?_ (by decide +kernel)
  exact edge120

theorem all_norm_charts : FarChartConstants := by
  intro f i v hv
  cases f with
  | single => exact chart_transfer (c:=FarCoverSingle.charts) (s:=true) single380 i v hv
  | margin => exact chart_transfer (c:=FarCoverMargin.charts) (s:=false) margin328 i v hv
  | edge => exact chart_transfer (c:=FarCoverEdge.charts) (s:=false) edge132 i v hv
  | cap => exact (Nat.not_lt_zero _ i.isLt).elim

end IntervalSpread.Certificate
