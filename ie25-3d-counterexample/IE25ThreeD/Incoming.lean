import IE25ThreeD.Margin
import IE25ThreeD.Stencil
/-! # Backward differences and the inflow margin -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset MeasureTheory
open scoped Classical
variable {h : ℝ}

/-- Fraction of the negative x-face inside the ball. -/
def preX (p : Pt h) := frac h (p.val.2.1*h) (p.val.2.2*h) (p.val.1*h-h)

/-- Fraction of the negative y-face inside the ball. -/
def preY (p : Pt h) := frac h (p.val.1*h) (p.val.2.2*h) (p.val.2.1*h-h)

/-- Fraction of the negative z-face inside the ball. -/
def preZ (p : Pt h) := frac h (p.val.1*h) (p.val.2.1*h) (p.val.2.2*h-h)

/-- Sum of weights from earlier neighbours. -/
def incoming (p : Pt h) := ∑ q, forward q p

/-- Weighted sum of predecessor values minus the current value. -/
def deltaIn (f : Pt h → ℝ) (p : Pt h) := ∑ q, forward q p * (f q - f p)

/-- A positive incoming edge comes from a negative coordinate neighbour. -/
lemma incoming_cases {p q : Pt h} (hw : 0 < forward q p) :
    q.val = p.val - (1,0,0) ∨ q.val = p.val - (0,1,0) ∨ q.val = p.val - (0,0,1) := by
  simp only [eq_sub_iff_add_eq]
  exact (forward_cases hw).imp Eq.symm (Or.imp Eq.symm Eq.symm)

/-- The directed weight from the negative x neighbour equals the negative face fraction. -/
lemma pre_X {p q : Pt h} (hq : q.val = p.val - (1,0,0)) : forward q p = preX p := by
  rw [W_X (eq_sub_iff_add_eq.mp hq).symm,wX_frac,preX,hq]
  simp [sub_mul]

/-- A nonzero negative x-face fraction gives a retained predecessor. -/
lemma pre_X_exists (hh : 0 < h) (p : Pt h) (hm : preX p ≠ 0) :
    ∃ q : Pt h, q.val = p.val - (1,0,0) ∧ 0 < forward q p := by
  unfold preX frac at hm
  by_contra hn
  apply hm
  have he : ∀ (a b c : ℝ), (∀ u v, u ∈ seg a h → v ∈ seg b h →
        u^2+v^2+(c-h+h/2)^2 < 1 → False) →
        volume.real (patch h a b (c-h)) / h^2 = 0 := by
    intro a b c hem
    have h0 : patch h a b (c-h) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hem _ _ hz.1 hz.2.1 hz.2.2
    simp [h0]
  apply he
  intro u v hu hv hd
  exact hn (minusX hh p u v hu hv (by linarith))

/-- The directed weight from the negative y neighbour equals the negative face fraction. -/
lemma pre_Y {p q : Pt h} (hq : q.val = p.val - (0,1,0)) : forward q p = preY p := by
  rw [W_Y (eq_sub_iff_add_eq.mp hq).symm,wY_frac,preY,hq]
  simp [sub_mul]

/-- A nonzero negative y-face fraction gives a retained predecessor. -/
lemma pre_Y_exists (hh : 0 < h) (p : Pt h) (hm : preY p ≠ 0) :
    ∃ q : Pt h, q.val = p.val - (0,1,0) ∧ 0 < forward q p := by
  unfold preY frac at hm
  by_contra hn
  apply hm
  have he : ∀ (a b c : ℝ), (∀ u v, u ∈ seg a h → v ∈ seg b h →
        u^2+v^2+(c-h+h/2)^2 < 1 → False) →
        volume.real (patch h a b (c-h)) / h^2 = 0 := by
    intro a b c hem
    have h0 : patch h a b (c-h) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hem _ _ hz.1 hz.2.1 hz.2.2
    simp [h0]
  apply he
  intro u v hu hv hd
  exact hn (minusY hh p u v hu hv (by linarith))

/-- The directed weight from the negative z neighbour equals the negative face fraction. -/
lemma pre_Z {p q : Pt h} (hq : q.val = p.val - (0,0,1)) : forward q p = preZ p := by
  rw [W_Z (eq_sub_iff_add_eq.mp hq).symm,wZ_frac,preZ,hq]
  simp [sub_mul]

/-- A nonzero negative z-face fraction gives a retained predecessor. -/
lemma pre_Z_exists (hh : 0 < h) (p : Pt h) (hm : preZ p ≠ 0) :
    ∃ q : Pt h, q.val = p.val - (0,0,1) ∧ 0 < forward q p := by
  unfold preZ frac at hm
  by_contra hn
  apply hm
  have he : ∀ (a b c : ℝ), (∀ u v, u ∈ seg a h → v ∈ seg b h →
        u^2+v^2+(c-h+h/2)^2 < 1 → False) →
        volume.real (patch h a b (c-h)) / h^2 = 0 := by
    intro a b c hem
    have h0 : patch h a b (c-h) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hem _ _ hz.1 hz.2.1 hz.2.2
    simp [h0]
  apply he
  intro u v hu hv hd
  exact hn (minusZ hh p u v hu hv (by linarith))

/-- A weighted predecessor sum reduces to the three negative faces. -/
lemma incoming_sum (hh : 0 < h) (p : Pt h) (f : Pt h → ℝ) (X Y Z : ℝ)
    (hx : ∀ q : Pt h, q.val = p.val - (1,0,0) → f q = X)
    (hy : ∀ q : Pt h, q.val = p.val - (0,1,0) → f q = Y)
    (hz : ∀ q : Pt h, q.val = p.val - (0,0,1) → f q = Z) :
    ∑ q, forward q p * f q = preX p * X + preY p * Y + preZ p * Z := by
  have aux (d : ℤ × ℤ × ℤ) (c m : ℝ)
      (hw : ∀ q : Pt h, q.val = p.val - d → forward q p = m)
      (hf : ∀ q : Pt h, q.val = p.val - d → f q = c)
      (he : m ≠ 0 → ∃ q : Pt h, q.val = p.val - d ∧ 0 < forward q p) :
      (∑ q : Pt h, if q.val = p.val - d then forward q p * f q else 0) = m * c := by
    by_cases hm : m = 0
    · rw [hm,zero_mul]
      apply sum_eq_zero
      intro q _
      split_ifs with hq
      · rw [hw q hq,hm,zero_mul]
      · rfl
    obtain ⟨q,hq,_⟩ := he hm
    rw [sum_eq_single q,ite_eq_left hq,hw q hq,hf q hq]
    · intro i _ hi
      exact ite_eq_right (fun ha => hi (Subtype.ext (ha.trans hq.symm)))
    · simp
  have h1 := aux (1,0,0) X (preX p) (fun _ hq => pre_X hq) hx (pre_X_exists hh p)
  have h2 := aux (0,1,0) Y (preY p) (fun _ hq => pre_Y hq) hy (pre_Y_exists hh p)
  have h3 := aux (0,0,1) Z (preZ p) (fun _ hq => pre_Z hq) hz (pre_Z_exists hh p)
  rw [← h1,← h2,← h3,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rcases (forward_nonneg hh q p).eq_or_lt with hw|hw
  · simp [← hw]
  rcases incoming_cases hw with ha|ha|ha <;> simp [ha,Prod.ext_iff]

/-- Incoming mass is the sum of the three negative face fractions. -/
lemma incoming_eq (hh : 0 < h) (p : Pt h) :
    incoming p = preX p + preY p + preZ p := by
  simpa [incoming] using incoming_sum hh p (fun _ => 1) 1 1 1 (by simp) (by simp) (by simp)

/-- The incoming increment of ξ is proportional to twice the negative x weight minus the other two. -/
lemma deltaIn_xi (hh : 0 < h) (p : Pt h) :
    deltaIn xi p = -(-2*preX p + preY p + preZ p)*h/Real.sqrt 6 := by
  unfold deltaIn
  rw [incoming_sum hh p _ (2*h/Real.sqrt 6) (-(h/Real.sqrt 6)) (-(h/Real.sqrt 6))]
  · ring
  · intro q hq
    have hx := (step_X (eq_sub_iff_add_eq.mp hq).symm).2.1
    rw [← neg_sub, hx]; ring
  · intro q hq
    rw [← neg_sub,(step_Y (eq_sub_iff_add_eq.mp hq).symm).2.1]
  · intro q hq
    rw [← neg_sub,(step_Z (eq_sub_iff_add_eq.mp hq).symm).2.1]

/-- In the inflow cap a nonnegative face gain controls both the mass deficit and negative incoming ξ drift.
-/
lemma inflow_margin {D : ℝ} (hh : 0 < h) (hs : h < 1/10000)
    (hd : D*δ h^2 ≤ 1/10000) (hh' : 12*h ≤ δ h) (p : Pt h)
    (hc : cap D p) (hu : u p ≤ -δ h/4) :
    ∃ A : ℝ, 0 ≤ A ∧ incoming p + δ h*A/16 ≤ outMass p ∧ -deltaIn xi p ≤ 3*A*h := by
  obtain ⟨hx,hy,_,hz,_⟩ := cap_coords hh hs hd p hc
  have hx' : -2 ≤ (p.val.1:ℝ)*h+h/2 := by
    nlinarith [radial_upper hh hs p,sq_nonneg ((p.val.2.1:ℝ)*h),sq_nonneg ((p.val.2.2:ℝ)*h)]
  have hd0 : 0 < δ h := by linarith
  have hu' : (p.val.1:ℝ)*h+p.val.2.1*h+p.val.2.2*h+3*h/2 ≤ -δ h/8 := by
    have hr : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [u,div_le_iff₀ (by positivity)] at hu
    linarith [mul_le_mul_of_nonneg_left hr hd0.le]
  have hm := margin hh hd0 hx hx' hy hz hu'
  rw [incoming_eq hh,out_eq hh,wX_frac,wY_frac,wZ_frac,deltaIn_xi hh]
  refine ⟨_,hm.1,hm.2.1,?_⟩
  rw [← neg_div,← neg_mul,neg_neg]
  have hr : 1 ≤ Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm.2.2 hh.le) (by positivity)).trans
    (div_le_self (mul_nonneg (mul_nonneg (by norm_num) hm.1) hh.le) hr)

end NLA.Statements.IE25ThreeD
end
