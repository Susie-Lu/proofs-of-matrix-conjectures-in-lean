import IE24Planar.Cone
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Filter Topology

/-- Closed interval of width h centered at X. -/
def spanI (h X : ℝ) := Set.Icc (X-h/2) (X+h/2)

/-- Transverse parameters of a length-h axial face that lie in the domain. -/
def slice (Ω : Set (ℝ × ℝ)) (b : Bool) (h X Y : ℝ) :=
  {t : ℝ | t ∈ spanI h Y ∧ xy b X t ∈ Ω}

/-- Length of the slice divided by h. -/
def frac (Ω : Set (ℝ × ℝ)) (b : Bool) (h X Y : ℝ) :=
  volume.real (slice Ω b h X Y) / h

variable {b : Bool} {X Y x y L σ R : ℝ}

/-- A face slice has finite length. -/
lemma slice_fin : volume (slice Ω b h X Y) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono
    (show slice Ω b h X Y ⊆ spanI h Y from fun _ ht => ht.1)) measure_Icc_lt_top)

/-- An open domain meeting the face gives positive length even when the witness is an endpoint. -/
lemma slice_pos (ho : IsOpen Ω) (hh : 0 < h) (hy : y ∈ spanI h Y)
    (hz : xy b X y ∈ Ω) : 0 < frac Ω b h X Y := by
  have hu : IsOpen {t | xy b X t ∈ Ω} :=
    ho.preimage (show Continuous (fun t => xy b X t) by cases b <;> simp only [xy,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop)
  have hl : Y-h/2 < Y+h/2 := by linarith
  rw [spanI,← closure_Ioo hl.ne] at hy
  obtain ⟨z,hz1,hz2⟩ := (mem_closure_iff.mp hy) _ hu hz
  apply div_pos _ hh
  apply ENNReal.toReal_pos _ slice_fin
  apply ne_of_gt
  refine Measure.measure_pos_of_mem_nhds (μ := (volume : Measure ℝ)) (x := z) ?_
  exact Filter.inter_mem (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz2)
    Set.Ioo_subset_Icc_self) (hu.mem_nhds hz1)

/-- A face fraction is at most one for positive mesh width. -/
lemma frac_le (hh : 0 < h) : frac Ω b h X Y ≤ 1 := by
  rw [frac,div_le_iff₀ hh,one_mul]
  apply (measureReal_mono (show slice Ω b h X Y ⊆ spanI h Y from fun _ ht => ht.1)
    measure_Icc_lt_top.ne).trans
  rw [spanI,Real.volume_real_Icc]
  exact max_le (by linarith) hh.le

/-- A face contained in the domain has fraction one. -/
lemma full_frac (hh : 0 < h) (hf : ∀ t ∈ spanI h Y, xy b X t ∈ Ω) :
    frac Ω b h X Y = 1 := by
  have he : slice Ω b h X Y = spanI h Y := Set.Subset.antisymm
    (fun _ ht => ht.1) (fun t ht => ⟨ht,hf t ht⟩)
  rw [frac,he,spanI,Real.volume_real_Icc,show Y+h/2-(Y-h/2) = h by ring,
    max_eq_left hh.le,div_self hh.ne']

/-- An inside point on a transverse face is within twice the inward slice length of the inward edge. -/
lemma cross_length (hh : 0 < h) (hs : σ = -1 ∨ σ = 1) (hl : L = x+σ*h/2)
    (hc : InCone Ω b σ X Y R)
    (hx : ∀ t ∈ spanI h x, |t-X| < R) (hy : ∀ t ∈ spanI h y, |t-Y| < R)
    {v : ℝ} (hv : v = y-h/2 ∨ v = y+h/2) {u : ℝ} (hu : u ∈ spanI h x)
    (hm : xy b u v ∈ Ω) :
    σ*(L-u) ≤ 2 * volume.real (slice Ω b h L y) := by
  have hu' := Set.mem_Icc.mp hu
  have hL : L ∈ spanI h x := by
    rcases hs with rfl|rfl <;> constructor <;> linarith
  have hd : σ*(L-u) ≤ h := by rcases hs with rfl|rfl <;> linarith [hu'.1,hu'.2]
  have hv' : v ∈ spanI h y := by rcases hv with rfl|rfl <;> constructor <;> linarith
  have hsli (t : ℝ) (ht : t ∈ spanI h y) (hd' : 2*|t-v| ≤ σ*(L-u)) :
      t ∈ slice Ω b h L y :=
    ⟨ht,hc u v L t (hx u hu) (hy v hv') (hx L hL) (hy t ht) hm hd'⟩
  rcases hv with rfl|rfl
  · have sub : Set.Icc (y-h/2) (y-h/2+σ*(L-u)/2) ⊆ slice Ω b h L y := by
      rintro t ⟨ht,ht'⟩
      exact hsli t ⟨ht,by linarith⟩ (by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith)
    have h := measureReal_mono sub slice_fin
    rw [Real.volume_real_Icc] at h
    linarith [(le_max_left _ _).trans h]
  · have sub : Set.Icc (y+h/2-σ*(L-u)/2) (y+h/2) ⊆ slice Ω b h L y := by
      rintro t ⟨ht,ht'⟩
      exact hsli t ⟨by linarith,ht'⟩ (by rw [abs_of_nonpos (sub_nonpos.mpr ht')]; linarith)
    have h := measureReal_mono sub slice_fin
    rw [Real.volume_real_Icc] at h
    linarith [(le_max_left _ _).trans h]

/-- In a cone box either transverse fraction is at most twice the inward fraction. -/
lemma cross_frac (hh : 0 < h) (hs : σ = -1 ∨ σ = 1) (hl : L = x+σ*h/2)
    (hc : InCone Ω b σ X Y R)
    (hx : ∀ t ∈ spanI h x, |t-X| < R) (hy : ∀ t ∈ spanI h y, |t-Y| < R)
    {v : ℝ} (hv : v = y-h/2 ∨ v = y+h/2) :
    frac Ω (!b) h v x ≤ 2 * frac Ω b h L y := by
  let d := 2 * volume.real (slice Ω b h L y)
  have hd : 0 ≤ d := by unfold d; positivity
  have ht (u) (hu : u ∈ slice Ω (!b) h v x) : σ*(L-u) ≤ d := by
    apply cross_length hh hs hl hc hx hy hv hu.1
    rw [show xy b u v = xy (!b) v u by cases b <;> rfl]
    exact hu.2
  rw [frac,frac,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hh.le
  change volume.real _ ≤ d
  rcases hs with rfl|rfl
  · have sub : slice Ω (!b) h v x ⊆ Set.Icc L (L+d) := by
      intro u hu
      have h1 := (Set.mem_Icc.mp hu.1).1
      constructor <;> linarith [ht u hu]
    apply (measureReal_mono sub measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc]; exact max_le (by linarith) hd
  · have sub : slice Ω (!b) h v x ⊆ Set.Icc (L-d) L := by
      intro u hu
      have h1 := (Set.mem_Icc.mp hu.1).2
      constructor <;> linarith [ht u hu]
    apply (measureReal_mono sub measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc]; exact max_le (by linarith) hd
end NLA.Statements.IE24Planar
end
