import IE25ThreeD.AmpGeom
/-! # Exact increment of the parabolic exponent -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real
open scoped Classical
variable {h : ℝ} {p q : Pt h}

/-- The squared radius of the centre is at most 1 + 4h. -/
def RadialOK (p : Pt h) := layer p^2/3+xi p^2+v p^2 ≤ 1+4*h

/-- First increment of the exponent with the constant axial term t¹⁴/6. -/
def linearExponent (p q : Pt h) := (xi q-xi p)/(2*axial p*ell h)+root20 h^14/6

/-- In the window the axial ratio lies in [1,5] and the absolute transverse ratio is at most two. -/
lemma axial_ok (s : Tiny h) (hw : window p) :
    1 ≤ axial p ∧ axial p ≤ 5 ∧ |sideV p| ≤ 2 := by
  rw [axial,sideV,abs_div,abs_of_pos s.width_pos,div_le_iff₀ s.width_pos,
    le_div_iff₀ s.delta_pos,div_le_iff₀ s.delta_pos,layer_u]
  refine ⟨?_,?_,hw.2.2.2⟩
  · linarith only [s.delta_pos,mul_le_mul hw.2.1 sqrt3_bounds.1 (by norm_num) (by linarith [s.delta_pos,hw.2.1])]
  · linarith only [s.delta_pos,mul_le_mul hw.2.2.1 sqrt3_bounds.2 (by positivity) (by linarith [s.delta_pos])]

/-- The envelope controls both half and full exponentials and the first absolute moment. -/
lemma exponent_ok (s : Tiny h) (hw : window p) (hr : RadialOK p) :
    exp (exponentW p/2) ≤ exp 100*env p ∧ exp (exponentW p) ≤ exp 100*env p ∧
    |exponentW p| * exp (exponentW p) ≤ 200*(exp 100*env p) := by
  have ha := axial_ok s hw
  have he := s.ell_pos
  have hh : 0 < axial p := by linarith [ha.1]
  have hu := chart_est (p:=p) s (by rw [abs_le]; constructor <;> linarith [hw.2.1,hw.2.2.1,s.delta_pos]) hw.2.2.2
  apply amp_exp_bound (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (by positivity))
  rcases le_total (depth p) 0 with h1|h1
  · rw [max_eq_right h1,neg_zero,zero_div,add_zero,div_le_iff₀ (by norm_num),
      exponentW,div_le_iff₀ (by positivity)]
    unfold RadialOK at hr
    linarith only [hr,sq_nonneg (v p),sq_nonneg (xi p-1),s.mesh_le_ell,he,
      mul_le_mul_of_nonneg_right ha.1 he.le]
  · rw [max_eq_left h1,div_le_iff₀ (by norm_num),exponentW,div_le_iff₀ (by positivity)]
    have h2 : -(depth p)/(100*ell h)*(2*axial p*ell h) = -depth p*axial p/50 := by
      field_simp
      ring
    have h3 := mul_le_mul_of_nonneg_left ha.2.1 h1
    have h4 : xi p-1+layer p^2/6 ≤ -depth p := by unfold depth; linarith only [hu.2.2]
    linarith only [h1,h2,h3,h4,mul_pos hh he]

/-- A forward step changes the axial ratio by t¹⁸. -/
lemma axial_step (s : Tiny h) (hl : layer q-layer p = h) :
    axial q-axial p = root20 h^18 := by
  rw [axial,axial,← sub_div,hl,div_eq_iff s.delta_pos.ne',δ,← pow_add]
  exact s.pow.symm

/-- The first exponent increment has absolute value at most t¹². -/
lemma firstE_bound (s : Tiny h) (hw : window p) (hx : |xi q-xi p| ≤ h) :
    |linearExponent p q| ≤ root20 h^12 := by
  have ha := (axial_ok s hw).1
  have he := s.ell_pos
  have ht := s.root_pos
  have hh : 0 < axial p := by linarith
  have h1 : |(xi q-xi p)/(2*axial p*ell h)| ≤ root20 h^12/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*axial p*ell h),div_le_iff₀ (by positivity)]
    apply hx.trans
    have h2 : root20 h^12*ell h = h := by rw [ell,← pow_add]; exact s.pow
    linarith only [mul_le_mul_of_nonneg_right ha s.pos.le,congrArg (fun x => x*axial p) h2]
  rw [linearExponent,abs_le]
  constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,s.pow_le (by decide : (12:ℕ) ≤ 14),
    show 0 ≤ root20 h^14 by positivity]

/-- The correction to the first increment is the ratio of t³²/12 minus t¹⁸ times the next exponent to the
axial ratio. -/
lemma exponent_identity (s : Tiny h) (hw : window p) (hl : layer q-layer p = h) :
    exponentW q-exponentW p-linearExponent p q =
      (root20 h^32/12-root20 h^18*exponentW q)/axial p := by
  have ht := s.root_pos
  have hp : 0 < axial p := by linarith [(axial_ok s hw).1]
  have he := s.ell_pos
  have h1 := axial_step s hl
  have hq : 0 < axial q := by linarith [show 0 < root20 h^18 by positivity]
  have ha (r : Pt h) (hr : 0 < axial r) :
      exponentW r*(2*axial r*ell h) = xi r-1+layer r^2/6 :=
    div_mul_cancel₀ _ (by positivity)
  have ha' : layer p = axial p * root20 h^2 := by rw [axial,δ,div_mul_cancel₀ _ (by positivity)]
  have hb : layer q^2 = layer p^2+2*axial p*root20 h^22+root20 h^40 := by
    rw [show layer q = layer p+root20 h^20 by linarith [s.pow],ha']
    ring
  have hc := congrArg (fun z => exponentW q*2*z*ell h) h1
  have hd := ha p hp
  have he' := ha q hq
  unfold ell at hc hd he' he
  rw [linearExponent,ell]
  field_simp
  linarith only [hc,hd,he',hb]

/-- At a successor the absolute exponent times t⁴ is at most 30. -/
lemma exponent_size (s : Tiny h) (hw : window p) (hl : layer q-layer p = h)
    (hx : |xi q-xi p| ≤ h) (hr : RadialOK q) :
    |exponentW q| * root20 h^4 ≤ 30 := by
  have ht := s.root_pos
  have ha : 1 ≤ axial q := by
    linarith [axial_step s hl,(axial_ok s hw).1,show 0 ≤ root20 h^18 by positivity]
  have hh : 0 < axial q := by linarith
  have he := s.ell_pos
  have h1 : |xi q-1+layer q^2/6| ≤ 21*δ h^2 := by
    have h2 := hw.1
    unfold cap at h2
    unfold RadialOK at hr
    rw [abs_le]
    constructor <;> linarith only [h2,(abs_le.mp hx).1,s.mesh_le_ell,s.ell_le_delta_sq,s.ell_pos,hr,sq_nonneg (layer q),
      sq_nonneg (xi q-1),sq_nonneg (v q)]
  rw [exponentW,abs_div,abs_of_pos (by positivity : 0 < 2*axial q*ell h),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [← delta_squared h]
  have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg (δ h))
  have h2 := mul_le_mul_of_nonneg_right ha he.le
  rw [ell_eq_fourth h] at h2 ⊢
  linarith only [hm,h2,sq_nonneg (δ h^2)]

/-- The exponent changes by at most 40t¹² with remainder bounded by t¹⁸ times one plus the next absolute
exponent. -/
lemma exponent_step (s : Tiny h) (hw : window p) (hl : layer q-layer p = h)
    (hx : |xi q-xi p| ≤ h) (hr : RadialOK q) :
    |exponentW q-exponentW p| ≤ 40*root20 h^12 ∧ |exponentW q-exponentW p| ≤ 1 ∧
    |exponentW q-exponentW p-linearExponent p q| ≤ root20 h^18*(1+|exponentW q|) := by
  have ht := s.root_pos
  have ha := (axial_ok s hw).1
  have hp : 0 < axial p := by linarith
  have h1 : |exponentW q-exponentW p-linearExponent p q| ≤ root20 h^18*(1+|exponentW q|) := by
    rw [exponent_identity s hw hl,abs_div,abs_of_pos hp]
    apply (div_le_self (abs_nonneg _) ha).trans
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ root20 h^32/12),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ root20 h^18)]
    linarith [s.pow_le (by decide : (18:ℕ) ≤ 32),show 0 ≤ root20 h^32 by positivity]
  have h2 := mul_le_mul_of_nonneg_right (exponent_size s hw hl hx hr)
    (show 0 ≤ root20 h^14 by positivity)
  have h3 : |exponentW q-exponentW p| ≤ 40*root20 h^12 := by
    have h4 := firstE_bound s hw hx
    rw [abs_le] at h1 h4 ⊢
    constructor <;> linarith only [h1.1,h1.2,h4.1,h4.2,h2,s.pow_le (by decide : (12:ℕ) ≤ 14),
      s.pow_le (by decide : (12:ℕ) ≤ 18),show 0 ≤ root20 h^12 by positivity]
  exact ⟨h3,by linarith [s.power_small (by decide : (1:ℕ) ≤ 12)],h1⟩

/-- Either both endpoints use the exponential or the source exponent is at most −1/(4t⁴). -/
lemma amp_cap_split (s : Tiny h) (hw : window p) (hx : |xi q-xi p| ≤ h) :
    waveAmp p = exp (exponentW p) ∧ waveAmp q = exp (exponentW q) ∨
    exponentW p ≤ -(1/(4*root20 h^4)) := by
  by_cases hc : cap 10 p ∧ cap 10 q
  · exact Or.inl ⟨ite_eq_left hc.1,ite_eq_left hc.2⟩
  right
  have h1 : xi p ≤ 1-9*δ h^2 := by
    by_contra! hn
    exact hc ⟨by unfold cap; linarith [s.ell_pos,s.ell_le_delta_sq],by unfold cap; linarith [(abs_le.mp hx).1,s.mesh_le_ell,s.ell_le_delta_sq]⟩
  have ha := axial_ok s hw
  have he := s.ell_pos
  have hp : 0 < axial p := by linarith [ha.1]
  have h2 : |layer p| ≤ 5*δ h := by
    unfold axial at ha
    rw [le_div_iff₀ s.delta_pos,div_le_iff₀ s.delta_pos] at ha
    rw [abs_le]
    constructor <;> linarith [s.delta_pos,ha.1,ha.2.1]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  rw [exponentW,div_le_iff₀ (by positivity),← delta_squared h,ell_eq_fourth h]
  have hd := s.delta_pos
  rw [show -(1/(4*δ h^2))*(2*axial p*(δ h^2)^2) = -axial p*δ h^2/2 by field_simp; ring]
  linarith only [h1,h3,mul_le_mul_of_nonneg_right ha.2.1 (sq_nonneg (δ h)),sq_nonneg (δ h)]

end NLA.Statements.IE25ThreeD
end
