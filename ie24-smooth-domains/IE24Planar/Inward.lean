import IE24Planar.Grid
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
variable {b : Bool} {i j : ℤ} {X Y σ R : ℝ}

/-- The preceding axial cell has its positive face at the negative face of the current cell. -/
lemma left_face (b : Bool) (i j : ℤ) :
    face Ω b h (i-1) j = frac Ω b h (i*h-h/2) (j*h) := by
  unfold face
  push_cast
  rw [show ((i:ℝ)-1)*h+h/2=i*h-h/2 by ring]

/-- A retained cell has degree at most four. -/
lemma degree_bound (ho : SmoothDomain Ω) (hh : 0 < h) (p : Pt h Ω) :
    a h Ω p ≤ 4 := by
  rw [diag_faces (b := false) (i := p.val.1) (j := p.val.2) ho hh p rfl]
  have h1 (c : Bool) (k l : ℤ) : face Ω c h k l ≤ 1 := frac_le hh
  linarith [h1 false p.val.1 p.val.2, h1 false (p.val.1-1) p.val.2,
    h1 (!false) p.val.2 p.val.1,h1 (!false) (p.val.2-1) p.val.1]

/-- The inward fraction d is positive, controls the degree by 6d and persists along the inward line. -/
theorem inward_faces (ho : SmoothDomain Ω) (hh : 0 < h) (p : Pt h Ω)
    (hp : p.val = xy b i j) (hs : σ = -1 ∨ σ = 1) (hc : InCone Ω b σ X Y R)
    (hx : ∀ t ∈ spanI h (i*h), |t-X| < R) (hy : ∀ t ∈ spanI h (j*h), |t-Y| < R) :
    ∃ d : ℝ, 0 < d ∧ 0 < a h Ω p ∧ a h Ω p ≤ 6*d ∧
      ∀ u : ℝ, |u-X| < R → h/2 ≤ σ*(u-i*h) → d ≤ frac Ω b h u (j*h) := by
  let L := i*h+σ*h/2
  have hL : L ∈ spanI h (i*h) := by
    unfold L
    rcases hs with rfl|rfl <;> constructor <;> linarith
  have inside (u v : ℝ) (hu : u ∈ spanI h (i*h)) (hv : v ∈ spanI h (j*h))
      (hm : xy b u v ∈ Ω) : xy b L v ∈ Ω := by
    apply hc u v L v (hx u hu) (hy v hv) (hx L hL) (hy v hv) hm
    rw [sub_self,abs_zero]
    have ht := Set.mem_Icc.mp hu
    unfold L
    rcases hs with rfl|rfl <;> linarith [ht.1,ht.2]
  have hd : 0 < frac Ω b h L (j*h) := by
    obtain ⟨u,hu,v,hv,hm⟩ := (grid_mem ho hh).mp (hp ▸ p.property : xy b i j ∈ retained h Ω)
    exact slice_pos (domain_open ho) hh hv (inside u v hu hv hm)
  have mono (u) (hu : u ∈ spanI h (i*h)) :
      frac Ω b h u (j*h) ≤ frac Ω b h L (j*h) := by
    apply div_le_div_of_nonneg_right _ hh.le
    apply measureReal_mono _ slice_fin
    exact fun v hv => ⟨hv.1,inside u v hu hv.1 hv.2⟩
  have hax : 0 < face Ω b h i j + face Ω b h (i-1) j ∧
      face Ω b h i j + face Ω b h (i-1) j ≤ 2 * frac Ω b h L (j*h) := by
    rw [left_face,face]
    constructor
    · have hnn (x : ℝ) : 0 ≤ frac Ω b h x (j*h) := by unfold frac; positivity
      rcases hs with rfl|rfl
      · simp only [L,neg_one_mul,neg_div,← sub_eq_add_neg] at hd
        exact add_pos_of_nonneg_of_pos (hnn _) hd
      · simp only [L,one_mul] at hd
        exact add_pos_of_pos_of_nonneg hd (hnn _)
    · rw [two_mul]
      exact add_le_add (mono _ ⟨by linarith,le_rfl⟩) (mono _ ⟨le_rfl,by linarith⟩)
  refine ⟨_,hd,?_,?_,?_⟩
  · rw [diag_faces ho hh p hp]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hax.1 (face_nn hh _ _ _))
      (face_nn hh _ _ _)
  · rw [diag_faces ho hh p hp,left_face (!b),show face Ω (!b) h j i = frac Ω (!b) h (j*h+h/2) (i*h) by rfl]
    linarith only [hax.2,cross_frac hh hs (L := L) rfl hc hx hy (.inl rfl),
      cross_frac hh hs (L := L) rfl hc hx hy (.inr rfl)]
  · intro u hu ht
    apply div_le_div_of_nonneg_right _ hh.le
    apply measureReal_mono _ slice_fin
    intro t ht'
    refine ⟨ht'.1,hc L t u t (hx L hL) (hy t ht'.1) hu (hy t ht'.1) ht'.2 ?_⟩
    rw [sub_self,abs_zero]
    unfold L
    rcases hs with rfl|rfl <;> linarith
end NLA.Statements.IE24Planar
end
