import IE25ThreeD.FaceGeom
/-! # Localization near the normal proportional to (−2,1,1) -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter
open scoped Topology Classical
variable {h D : ℝ}

/-- Moving to the centre of a grid interval increases the squared coordinate by at most 4h/3. -/
lemma coord_sq {x a : ℝ} (hh : 0 < h) (hs : h < 1/10000)
    (hx : x ∈ Set.Icc (a-h/2) (a+h/2)) (hsq : x^2 < 1) :
    a^2 ≤ x^2+4*h/3 := by
  have hx' : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h1 : |a-x| ≤ h/2 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h2 : |a+x| ≤ 8/3 := by
    rw [abs_le] at hx' ⊢
    constructor <;> linarith [hx.1,hx.2]
  have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hm
  linarith [(abs_le.mp hm).2]

/-- A retained centre has squared radius at most 1 + 4h. -/
lemma radial_upper (hh : 0 < h) (hs : h < 1/10000) (p : Pt h) :
    ((p.val.1:ℝ)*h)^2 + ((p.val.2.1:ℝ)*h)^2 + ((p.val.2.2:ℝ)*h)^2 ≤ 1+4*h := by
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,hd⟩ := (Finset.mem_filter.mp p.property).2
  change x^2+y^2+z^2 < 1 at hd
  have h1 := coord_sq hh hs hx (by dsimp; nlinarith [sq_nonneg y,sq_nonneg z])
  have h2 := coord_sq hh hs hy (by dsimp; nlinarith [sq_nonneg x,sq_nonneg z])
  have h3 := coord_sq hh hs hz (by dsimp; nlinarith [sq_nonneg x,sq_nonneg y])
  dsimp at h1 h2 h3
  linarith

/-- A radial bound and large normal coordinate localize all three intervals to a fixed octant. -/
lemma cap_coords_aux (x y z : ℝ) (hs : h < 1/10000)
    (ha : x^2+y^2+z^2 ≤ 1+4*h)
    (hb : (9999:ℝ)/10000 ≤ (-2*x+y+z)/Real.sqrt 6) :
    x+h/2 ≤ -(1/2) ∧ 1/4 ≤ y-h/2 ∧ y+h/2 ≤ 1 ∧ 1/4 ≤ z-h/2 ∧ z+h/2 ≤ 1 := by
  have hr : 0 < Real.sqrt 6 := by positivity
  have hr2 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hl : 2 ≤ Real.sqrt 6 := by nlinarith
  have hu : Real.sqrt 6 ≤ 5/2 := by nlinarith
  rw [le_div_iff₀ hr] at hb
  have hsq : (Real.sqrt 6*x+2)^2 + (Real.sqrt 6*y-1)^2 + (Real.sqrt 6*z-1)^2 ≤ 1/100 := by
    have he : (Real.sqrt 6*x+2)^2 + (Real.sqrt 6*y-1)^2 + (Real.sqrt 6*z-1)^2 =
        (Real.sqrt 6)^2*(x^2+y^2+z^2) + 6 - 2*Real.sqrt 6*(-2*x+y+z) := by ring
    rw [he,hr2]
    linarith only [ha,hs,hr2,mul_le_mul_of_nonneg_left hb hr.le]
  have bnd (t : ℝ) (ht : t^2 ≤ 1/100) : -1/10 ≤ t ∧ t ≤ 1/10 := by
    constructor <;> nlinarith
  have bx := bnd (Real.sqrt 6*x+2) (by linarith [sq_nonneg (Real.sqrt 6*y-1),sq_nonneg (Real.sqrt 6*z-1)])
  have by' := bnd (Real.sqrt 6*y-1) (by linarith [sq_nonneg (Real.sqrt 6*x+2),sq_nonneg (Real.sqrt 6*z-1)])
  have bz := bnd (Real.sqrt 6*z-1) (by linarith [sq_nonneg (Real.sqrt 6*x+2),sq_nonneg (Real.sqrt 6*y-1)])
  have hm : Real.sqrt 6*h ≤ (5/2)*(1/10000) :=
    (mul_le_mul_of_nonneg_left hs.le hr.le).trans (mul_le_mul_of_nonneg_right hu (by norm_num))
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hr <;>
    linarith only [hl,hu,hm,bx.2,by'.1,by'.2,bz.1,bz.2]

/-- In a sufficiently thin cap the x interval lies below −1/2 and the other two lie in [1/4,1]. -/
theorem cap_coords (hh : 0 < h) (hs : h < 1/10000) (hD : D*δ h^2 ≤ 1/10000)
    (p : Pt h) (hc : cap D p) :
    (p.val.1:ℝ)*h+h/2 ≤ -(1/2) ∧
    1/4 ≤ (p.val.2.1:ℝ)*h-h/2 ∧ (p.val.2.1:ℝ)*h+h/2 ≤ 1 ∧
    1/4 ≤ (p.val.2.2:ℝ)*h-h/2 ∧ (p.val.2.2:ℝ)*h+h/2 ≤ 1 := by
  apply cap_coords_aux _ _ _ hs (radial_upper hh hs p)
  unfold cap xi at hc
  have he : (9999:ℝ)/10000 ≤ 1-D*δ h^2 := by linarith
  exact (he.trans hc).trans_eq (by ring)

/-- The twentieth root tends to zero with the positive mesh width. -/
lemma root_small : Tendsto root20 (𝓝[>] 0) (𝓝 0) := by
  have h0 : Continuous root20 := continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have h1 : root20 0 = 0 := Real.zero_rpow (by norm_num)
  simpa [h1] using (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Each fixed cap eventually satisfies the mesh and thickness restrictions. -/
lemma cap_small (D : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    0 < h ∧ h < 1/10000 ∧ D*δ h^2 ≤ 1/10000 := by
  have ht : Tendsto (fun h => D * δ h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [δ] using (((root_small.pow 2).pow 2).const_mul D)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num)),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000 by norm_num))]
    with h hp hs hd
  exact ⟨hp,hs,le_of_lt hd⟩

end NLA.Statements.IE25ThreeD
end
