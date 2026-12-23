import IE25ThreeD.AmpExp
/-! # Support of the trial amplitude and accuracy of the parabolic chart -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real
open scoped Classical
variable {h : ℝ} {p q : Pt h}

/-- Mesh assumptions for local estimates with t at most 1/10000. -/
structure Tiny (h : ℝ) : Prop where
  pos : 0 < h
  small : root20 h ≤ 1/10000
  pow : root20 h ^ 20 = h

/-- The twentieth root of the mesh is positive. -/
lemma Tiny.root_pos (s : Tiny h) : 0 < root20 h := Real.rpow_pos_of_pos s.pos _

/-- The twentieth root is at most one. -/
lemma Tiny.root_le_one (s : Tiny h) : root20 h ≤ 1 := by linarith [s.small]

/-- Powers of the twentieth root decrease as the integer exponent increases. -/
lemma Tiny.pow_le (s : Tiny h) {m n : ℕ} (hm : n ≤ m) : root20 h ^ m ≤ root20 h ^ n :=
  pow_le_pow_of_le_one s.root_pos.le s.root_le_one hm

/-- Every positive integer power of the small root is at most 1/10000. -/
lemma Tiny.power_small (s : Tiny h) {m : ℕ} (hm : 1 ≤ m) : root20 h ^ m ≤ 1/10000 :=
  (s.pow_le hm).trans (by rw [pow_one]; exact s.small)

/-- The longitudinal scale is positive. -/
lemma Tiny.delta_pos (s : Tiny h) : 0 < δ h := pow_pos s.root_pos _

/-- The transverse width is positive. -/
lemma Tiny.width_pos (s : Tiny h) : 0 < width h := pow_pos s.root_pos _

/-- The penetration depth is positive. -/
lemma Tiny.ell_pos (s : Tiny h) : 0 < ell h := pow_pos s.root_pos _

/-- The penetration depth is at least one mesh step. -/
lemma Tiny.mesh_le_ell (s : Tiny h) : h ≤ ell h := s.pow.symm.le.trans (s.pow_le (by decide))

/-- The cap thickness scale δ² equals t⁴. -/
lemma delta_squared (h : ℝ) : δ h ^ 2 = root20 h ^ 4 := by unfold δ; ring

/-- The penetration depth equals δ⁴. -/
lemma ell_eq_fourth (h : ℝ) : ell h = (δ h ^ 2)^2 := by unfold ell δ; ring

/-- The penetration depth is at most δ². -/
lemma Tiny.ell_le_delta_sq (s : Tiny h) : ell h ≤ δ h^2 := by rw [delta_squared h]; exact s.pow_le (by decide)

/-- The transverse width is at least one mesh step. -/
lemma Tiny.mesh_le_width (s : Tiny h) : h ≤ width h := s.pow.symm.le.trans (s.pow_le (by decide))

/-- The longitudinal scale covers at least ten mesh steps. -/
lemma Tiny.ten_mesh_le_delta (s : Tiny h) : 10*h ≤ δ h := by
  have h1 := s.pow_le (by decide : (3:ℕ) ≤ 20)
  rw [s.pow] at h1
  unfold δ
  linarith only [h1,mul_le_mul_of_nonneg_right s.small (sq_nonneg (root20 h)),sq_nonneg (root20 h)]

/-- The cap thickness scale δ² is at most 1/10000. -/
lemma Tiny.delta_sq_small (s : Tiny h) : δ h^2 ≤ 1/10000 := by rw [delta_squared h]; exact s.power_small (by decide)

/-- The layer coordinate is √3 times the diagonal coordinate. -/
lemma layer_u (p : Pt h) : layer p = u p*Real.sqrt 3 := by
  change layer p = layer p/Real.sqrt 3 * Real.sqrt 3
  rw [div_mul_cancel₀ _ (by positivity)]

/-- The square root of three lies between 5/3 and 9/5. -/
lemma sqrt3_bounds : 5/3 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 9/5 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

/-- A point within one coordinate step of nonzero amplitude lies in the window. -/
lemma amp_support (s : Tiny h) (hl : |layer q-layer p| ≤ h)
    (hx : |xi q-xi p| ≤ h) (hv : |v q-v p| ≤ h) (ha : amp q ≠ 0) : window p := by
  have h1 : 2 ≤ axial q ∧ axial q ≤ 3 := by
    by_contra! hn
    apply ha
    have h2 : tent (axial q) = 0 := by
      apply max_eq_left
      rcases le_total (axial q) 2 with h3|h3
      · exact min_le_of_left_le (by linarith)
      exact min_le_of_right_le (by linarith [hn h3])
    simp [amp,h2]
  have h2 : |sideV q| ≤ 1 := by
    by_contra! hn
    apply ha
    have hh : bump (sideV q) = 0 := by
      rw [bump,max_eq_left (by nlinarith [sq_abs (sideV q)])]
      norm_num
    simp [amp,hh]
  have h3 : cap 10 q := by
    by_contra hn
    exact ha (by simp [amp,waveAmp,hn])
  unfold axial at h1
  rw [le_div_iff₀ s.delta_pos,div_le_iff₀ s.delta_pos] at h1
  rw [sideV,abs_div,abs_of_pos s.width_pos,div_le_iff₀ s.width_pos] at h2
  rw [abs_le] at hl hx hv h2
  unfold cap at h3
  refine ⟨by unfold cap; linarith [s.mesh_le_ell,s.ell_le_delta_sq,s.ell_pos],?_,?_,?_⟩
  · change _ ≤ layer p/Real.sqrt 3
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl.2,h1.1,s.ten_mesh_le_delta,s.pos,mul_le_mul_of_nonneg_left sqrt3_bounds.2 s.delta_pos.le]
  · change layer p/Real.sqrt 3 ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl.1,h1.2,s.ten_mesh_le_delta,s.pos,mul_le_mul_of_nonneg_left sqrt3_bounds.1 s.delta_pos.le]
  · rw [abs_le]
    constructor <;> linarith [s.mesh_le_width]

/-- The spherical chart differs from its axial parabola by between −100 penetration depths and zero. -/
lemma chart_est (s : Tiny h) (hu : |u p| ≤ 9*δ h/4) (hv : |v p| ≤ 2*width h) :
    1-10*δ h^2 ≤ chart p ∧
    -100*ell h ≤ chart p-1+layer p^2/6 ∧ chart p-1+layer p^2/6 ≤ 0 := by
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hu' hv'
  have hw : width h^2 ≤ ell h := by
    rw [width,← pow_mul]
    exact s.pow_le (by decide)
  have h1 : 1-10*δ h^2 ≤ 1-u p^2-v p^2 := by linarith [s.ell_le_delta_sq,s.ell_pos]
  have h2 : chart p^2 = 1-u p^2-v p^2 := Real.sq_sqrt (by linarith [s.delta_sq_small])
  have h3 : 0 ≤ chart p := Real.sqrt_nonneg _
  have h4 : chart p ≤ 1 := by nlinarith [sq_nonneg (u p),sq_nonneg (v p)]
  have h5 : 1-10*δ h^2 ≤ chart p := by nlinarith
  have h6 := pow_le_pow_left₀ (sub_nonneg.mpr h4) (by linarith : 1-chart p ≤ 10*δ h^2) 2
  rw [mul_pow,(ell_eq_fourth h).symm] at h6
  have hl : layer p^2 = u p^2*3 := by rw [layer_u,mul_pow,Real.sq_sqrt (by norm_num)]
  refine ⟨h5,?_,?_⟩
  · linarith only [h2,hl,h6,hv',hw,s.ell_pos]
  · linarith only [h2,hl,sq_nonneg (1-chart p),sq_nonneg (v p)]

/-- The amplitude on the inner box is at least the reciprocal of 10⁹ exp(100). -/
lemma inner_amp (s : Tiny h) (hp : innerBox p) :
    1/(1000000000*exp 100) ≤ amp p := by
  obtain ⟨hu,hv,hw,hd,he⟩ := hp
  have h1 := chart_est (p:=p) s (by rw [abs_le]; constructor <;> linarith [s.delta_pos])
    (by linarith [s.width_pos])
  have hc : cap 10 p := by
    unfold cap
    unfold depth at he
    have hr : chart p ≥ 1-8*δ h^2 := by
      have h2 := h1.2.1
      have hl : layer p ≤ 3*δ h := by
        rw [layer_u]
        linarith [mul_le_mul hv sqrt3_bounds.2 (by linarith [sqrt3_bounds.1]) (by linarith [s.delta_pos]),s.delta_pos]
      have hl' : 0 ≤ layer p := by rw [layer_u]; exact mul_nonneg (by linarith [s.delta_pos]) (by positivity)
      have hh := mul_le_mul_of_nonneg_right s.delta_sq_small (sq_nonneg (δ h))
      rw [← sq,(ell_eq_fourth h).symm] at hh
      linarith only [h2,hh,pow_le_pow_left₀ hl' hl 2,s.ell_pos]
    have hh := mul_le_mul_of_nonneg_right s.delta_sq_small (sq_nonneg (δ h))
    rw [← sq,(ell_eq_fourth h).symm] at hh
    linarith [s.ell_pos]
  have ha : 23/10 ≤ axial p ∧ axial p ≤ 29/10 := by
    rw [axial,le_div_iff₀ s.delta_pos,div_le_iff₀ s.delta_pos,layer_u]
    constructor
    · linarith [mul_le_mul hu sqrt3_bounds.1 (by norm_num) (by linarith [s.delta_pos]),s.delta_pos]
    · linarith [mul_le_mul hv sqrt3_bounds.2 (by positivity) (by linarith [s.delta_pos]),s.delta_pos]
  have ht : 1/10 ≤ tent (axial p) :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  have hb : 1/2 ≤ bump (sideV p) := by
    have hh : |sideV p| ≤ 1/3 := by
      rw [sideV,abs_div,abs_of_pos s.width_pos,div_le_iff₀ s.width_pos]
      linarith
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    have hq : 8/9 ≤ max 0 (1-sideV p^2) := le_max_of_le_right (by linarith)
    exact (by norm_num : (1:ℝ)/2 ≤ (8/9)^2).trans (pow_le_pow_left₀ (by norm_num) hq 2)
  have hz : -100 ≤ exponentW p := by
    have ha' : 0 < axial p := by linarith
    rw [exponentW,le_div_iff₀ (by have := s.ell_pos; positivity)]
    unfold depth at he
    linarith only [h1.2.1,he,s.ell_pos,mul_le_mul_of_nonneg_right ha.1 s.ell_pos.le]
  rw [amp,waveAmp,ite_eq_left hc]
  apply le_trans _ (mul_le_mul (mul_le_mul ht hb (by norm_num) (by linarith))
    (exp_le_exp.mpr hz) (exp_pos _).le (by linarith [mul_le_mul ht hb (by norm_num) (by linarith)]))
  rw [exp_neg]
  field_simp
  norm_num

end NLA.Statements.IE25ThreeD
end
