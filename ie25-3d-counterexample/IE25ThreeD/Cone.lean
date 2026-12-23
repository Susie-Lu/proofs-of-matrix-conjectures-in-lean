import IE25ThreeD.CapCount
import IE25ThreeD.FullCube
/-! # A backward tube of full cells -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter
open scoped Topology
variable {h : ℝ}

/-- Transverse tolerance growing linearly with the number of backward layers. -/
def tube (p q : Pt h) := (strip h+δ h*(layer p-layer q))/1000

/-- Both transverse displacements are within the tube tolerance. -/
def insideTube (p q : Pt h) := |xi q-xi p| ≤ tube p q ∧ |v q-v p| ≤ tube p q

/-- The layer of a window point is between δ and 5δ. -/
lemma window_bounds {p : Pt h} (hp : window p) (hd : 0 < δ h) :
    δ h ≤ layer p ∧ layer p ≤ 5*δ h := by
  have hu : 3*δ h/4 ≤ layer p/Real.sqrt 3 := hp.2.1
  have hv : layer p/Real.sqrt 3 ≤ 9*δ h/4 := hp.2.2.1
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_le_iff₀ (by positivity)] at hv
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h1 : 4/3 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h2 : Real.sqrt 3 ≤ 2 := by nlinarith
  constructor <;> nlinarith

/-- Beyond the strip the squared radius leaves at least half the strip thickness as margin. -/
lemma depth_margin (hd : 21*δ h^2 ≤ 1/10000) {p : Pt h} (hp : window p)
    (hs : strip h ≤ depth p) :
    layer p^2/3+xi p^2+v p^2 + strip h/2 ≤ 1 := by
  have hc := hp.1
  unfold cap at hc
  have hx : 1/2 ≤ xi p := by linarith
  have hsp : 0 ≤ strip h := by unfold strip; positivity
  unfold depth at hs
  have hF : 0 < chart p := by linarith
  have hq : 0 < 1-u p^2-v p^2 := Real.sqrt_pos.mp hF
  have hsq : chart p^2 = 1-u p^2-v p^2 := Real.sq_sqrt hq.le
  have hu : u p^2 = layer p^2/3 := by
    change (layer p/Real.sqrt 3)^2 = _
    rw [div_pow,Real.sq_sqrt (by norm_num)]
  rw [hu] at hsq
  linarith only [hsq,mul_le_mul hs (by linarith : 1/2 ≤ chart p+xi p)
    (by norm_num) (by linarith)]

/-- Each retained transverse coordinate has absolute value at most two. -/
lemma transverse_bound (hh : 0 < h) (hs : h < 1/10000) (p : Pt h) :
    |xi p| ≤ 2 ∧ |v p| ≤ 2 := by
  have hr := radial_upper hh hs p
  rw [← radial_rot] at hr
  constructor <;> apply abs_le_of_sq_le_sq _ (by norm_num) <;>
    linarith [sq_nonneg (layer p),sq_nonneg (xi p),sq_nonneg (v p)]

/-- For coordinates bounded by two the squared gap in values is bounded by four times the displacement
bound. -/
lemma sq_diff_tube {x y b : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hb : |x-y| ≤ b) :
    x^2 ≤ y^2+4*b := by
  have hm := mul_le_mul hb ((abs_add_le x y).trans (show |x|+|y| ≤ 4 by linarith))
    (abs_nonneg _) ((abs_nonneg _).trans hb)
  rw [← abs_mul] at hm
  linarith [(abs_le.mp hm).2]

/-- Back to the stopping layer and one step further, tube points are full and lie in the cap of thickness
21δ². -/
lemma tube_full (hh : 0 < h) (hs : h < 1/10000) (hd : 21*δ h^2 ≤ 1/10000)
    (hh' : 12*h ≤ δ h) (hb : 40*h ≤ strip h) (hb' : strip h ≤ δ h^2)
    {p q : Pt h} (hp : window p) (hp' : strip h ≤ depth p)
    (hl : -δ h/2-h ≤ layer q) (hu : layer q ≤ layer p) (ht : insideTube p q) :
    cap 21 q ∧ full q := by
  have hd0 : 0 < δ h := by linarith
  obtain ⟨h1,h2⟩ := window_bounds hp hd0
  have hw : tube p q ≤ δ h^2 := by
    unfold tube
    nlinarith [mul_le_mul_of_nonneg_left (show layer p-layer q ≤ 6*δ h by linarith) hd0.le]
  constructor
  · have hc := hp.1
    unfold cap at *
    linarith [(abs_le.mp ht.1).1]
  apply full_inside hh hs
  rw [← radial_rot]
  have hxp := transverse_bound hh hs p
  have hxq := transverse_bound hh hs q
  have hx := sq_diff_tube hxq.1 hxp.1 ht.1
  have hv := sq_diff_tube hxq.2 hxp.2 ht.2
  have hm := mul_le_mul_of_nonneg_right (show δ h/4 ≤ layer p+layer q by linarith)
    (sub_nonneg.mpr hu)
  unfold tube at hx hv
  linarith only [hh,hb,hx,hv,hm,depth_margin hd hp hp',
    mul_nonneg hd0.le (sub_nonneg.mpr hu)]

end NLA.Statements.IE25ThreeD
end
