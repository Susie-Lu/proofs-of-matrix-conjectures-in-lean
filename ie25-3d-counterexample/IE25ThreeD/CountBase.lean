import IE25ThreeD.CapCount
import IE25ThreeD.FullCube
import IE25ThreeD.AmpGeom
/-! # An injective integer depth index for the trial window -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real Finset
open scoped Classical
variable {h : ℝ} {p q : Pt h}

/-- The square root of six lies between two and three. -/
lemma sqrt6_bounds : 2 ≤ Real.sqrt 6 ∧ Real.sqrt 6 ≤ 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 6]

/-- Depth in the window is at least −8h and for a cut cell at most 18h. -/
lemma window_depth (s : Tiny h) (hs : h < 1/10000) (hw : window p) :
    -8*h ≤ depth p ∧ (¬full p → depth p ≤ 18*h) := by
  have hh := s.pos
  have hx := hw.1
  unfold cap at hx
  have hf := (chart_est (p:=p) s (by rw [abs_le]; constructor <;>
    linarith [s.delta_pos,hw.2.1,hw.2.2.1]) hw.2.2.2).1
  have hf' : 0 < chart p := by linarith [s.delta_sq_small]
  have hc : chart p^2 = 1-u p^2-v p^2 := Real.sq_sqrt (Real.sqrt_pos.mp hf').le
  rw [show u p^2 = layer p^2/3 by
    change (layer p/Real.sqrt 3)^2 = _
    rw [div_pow,Real.sq_sqrt (by norm_num)]] at hc
  have ht : 1/2 ≤ xi p+chart p := by linarith [s.delta_sq_small]
  have hr := radial_upper hh hs p
  rw [← radial_rot] at hr
  unfold depth
  constructor
  · by_contra! hn
    linarith only [hr,hc,mul_lt_mul_of_pos_right (by linarith : 8*h < xi p-chart p)
      (by linarith : 0 < xi p+chart p),mul_le_mul_of_nonneg_left ht hh.le]
  · intro hn
    by_contra! h1
    apply hn
    apply full_inside hh hs
    rw [← radial_rot]
    linarith only [hc,mul_lt_mul_of_pos_right h1 (by linarith : 0 < xi p+chart p),
      mul_le_mul_of_nonneg_left ht hh.le]

/-- Integer distance below the rounded chart with a thirty-step offset. -/
def depthIndex (p : Pt h) : ℕ :=
  (⌈chart p*Real.sqrt 6/h⌉ + 30 - (rotated p).2.1).toNat

/-- Pair of tangential indices together with the depth index. -/
def windowKey (p : Pt h) : (ℤ × ℤ) × ℕ := (((rotated p).1,(rotated p).2.2),depthIndex p)

/-- Bounding rectangle for the two tangential indices. -/
def outerIdx (h : ℝ) := idx h 0 (5*δ h) ×ˢ idx h 0 (4*width h)

/-- The offset prevents truncation and the depth index times h is at most 31h plus three times positive
depth. -/
lemma depthIndex_spec (hh : 0 < h) (hd : -8*h ≤ depth p) :
    (depthIndex p : ℤ) = ⌈chart p*Real.sqrt 6/h⌉ + 30 - (rotated p).2.1 ∧
    (depthIndex p : ℝ)*h ≤ 31*h+3*max (depth p) 0 := by
  have he : ((rotated p).2.1:ℝ)*h = xi p*Real.sqrt 6 := by
    simp only [rotated,xi,div_mul_cancel₀ _ (by positivity : Real.sqrt 6 ≠ 0)]
    push_cast; ring
  have hl := (div_le_iff₀ hh).mp (Int.le_ceil (chart p*Real.sqrt 6/h))
  have hu := Int.ceil_lt_add_one (chart p*Real.sqrt 6/h)
  have hu' : (⌈chart p*Real.sqrt 6/h⌉:ℝ)*h < chart p*Real.sqrt 6+h := by
    have hm := mul_lt_mul_of_pos_right hu hh
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at hm
    exact hm
  have h1 : (0:ℤ) ≤ ⌈chart p*Real.sqrt 6/h⌉ + 30 - (rotated p).2.1 := by
    have h2 : (0:ℝ) ≤ ((⌈chart p*Real.sqrt 6/h⌉:ℝ)+30-((rotated p).2.1:ℝ))*h := by
      unfold depth at hd
      linarith only [he,hl,mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg 6),
        mul_le_mul_of_nonneg_left sqrt6_bounds.2 hh.le,hh]
    exact_mod_cast nonneg_of_mul_nonneg_left h2 hh
  have h2 : (depthIndex p:ℤ) = _ := Int.toNat_of_nonneg h1
  refine ⟨h2,?_⟩
  have h3 := congrArg (fun z : ℤ => (z:ℝ)*h) h2
  push_cast at h3
  have h4 := mul_le_mul (le_max_left (depth p) 0) sqrt6_bounds.2
    (Real.sqrt_nonneg _) (le_max_right _ _)
  unfold depth at h4 ⊢
  linarith only [h3,he,h4,hu']

/-- The two tangential indices and depth index determine a window point. -/
lemma windowKey_inj (s : Tiny h) (hs : h < 1/10000) (hp : window p) (hq : window q)
    (he : windowKey p = windowKey q) : p = q := by
  simp only [windowKey,Prod.mk.injEq] at he
  obtain ⟨⟨ha,hb⟩,hc⟩ := he
  have hd : chart p = chart q := by
    have h1 (r : Pt h) : u r = ((rotated r).1:ℝ)*h/Real.sqrt 3 := by simp [u,rotated]
    have h2 (r : Pt h) : v r = ((rotated r).2.2:ℝ)*h/Real.sqrt 2 := by simp [v,rotated]
    rw [chart,chart,h1,h1,h2,h2,ha,hb]
  have h1 := (depthIndex_spec s.pos (window_depth s hs hp).1).1
  have h2 := (depthIndex_spec s.pos (window_depth s hs hq).1).1
  rw [hd,hc] at h1
  apply rotated_inj
  exact Prod.ext ha (Prod.ext (by omega) hb)

/-- Each window point has tangential indices in the bounding rectangle. -/
lemma key_mem (s : Tiny h) (hw : window p) : (windowKey p).1 ∈ outerIdx h := by
  have h1 : |layer p| ≤ 5*δ h := by
    rw [layer_u,abs_of_nonneg (mul_nonneg (by linarith [s.delta_pos,hw.2.1]) (Real.sqrt_nonneg _))]
    linarith [s.delta_pos,mul_le_mul hw.2.2.1 sqrt3_bounds.2 (by positivity) (by linarith [s.delta_pos])]
  have h2 : |v p*Real.sqrt 2| ≤ 4*width h := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    have ht : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    linarith [mul_le_mul hw.2.2.2 ht (by positivity) (by linarith [s.width_pos])]
  rw [outerIdx,mem_product]
  refine ⟨idx_mem s.pos _ ?_,idx_mem s.pos _ ?_⟩
  · simpa [layer,rotated,windowKey] using h1
  · simpa [v,rotated,windowKey,div_mul_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)] using h2

/-- The rectangle has at most 180 times δ times width divided by h² index pairs. -/
lemma outerIdx_card (s : Tiny h) :
    ((outerIdx h).card:ℝ) ≤ 180*δ h*width h/h^2 := by
  rw [outerIdx,card_product,Nat.cast_mul]
  have h1 := idx_card s.pos 0 (5*δ h) (by linarith [s.ten_mesh_le_delta,s.pos])
  have h2 := idx_card s.pos 0 (4*width h) (by linarith [s.mesh_le_width,s.pos])
  exact (mul_le_mul h1 h2 (by positivity) (by have := s.pos; have := s.delta_pos; positivity)).trans_eq
    (by ring)

/-- A uniform bound on the number of depth indices gives the corresponding window count. -/
lemma window_card (s : Tiny h) (hs : h < 1/10000) (P : Pt h → Prop) (N : ℕ)
    (hb : ∀ p, window p → P p → depthIndex p < N) :
    countW (fun p => window p ∧ P p) ≤ (180*δ h*width h/h^2)*N := by
  let S := univ.filter (fun p => window p ∧ P p)
  have h1 : S.image windowKey ⊆ outerIdx h ×ˢ range N := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hw,hq⟩ := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨key_mem s hw,mem_range.mpr (hb p hw hq)⟩
  have hinj : Set.InjOn windowKey S := fun _ hp _ hq =>
    windowKey_inj s hs (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  have h2 := card_le_card h1
  rw [card_image_of_injOn hinj,card_product,card_range] at h2
  have h3 := (Nat.cast_le (α:=ℝ)).mpr h2
  rw [Nat.cast_mul] at h3
  have he : countW (fun p => window p ∧ P p) = (S.card:ℝ) := by
    unfold countW
    congr 2
    ext; simp [S]
  rw [he]
  exact h3.trans (mul_le_mul_of_nonneg_right (outerIdx_card s) (by positivity))

end NLA.Statements.IE25ThreeD
end
