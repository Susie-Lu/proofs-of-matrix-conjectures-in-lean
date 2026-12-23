import IE25ThreeD.CapCount
import IE25ThreeD.AmpGeom
import IE25ThreeD.Graph
/-! # A translated sublattice inside the inner box -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real Finset
open scoped Classical
variable {h : ℝ}

/-- An interval of radius at least h contains at least its radius divided by h grid points. -/
lemma idx_lower {r : ℝ} (hh : 0 < h) (hr : h ≤ r) (a : ℝ) :
    r/h ≤ ((idx h a r).card:ℝ) := by
  have h1 := Int.ceil_lt_add_one ((a-r)/h)
  have h2 := Int.lt_floor_add_one ((a+r)/h)
  have h3 : r/h ≤ (⌊(a+r)/h⌋:ℝ)+1-(⌈(a-r)/h⌉:ℝ) := by
    linarith only [h1,h2,(one_le_div hh).mpr hr,
      show (a+r)/h-(a-r)/h = 2*(r/h) by ring]
  have hl : ⌈(a-r)/h⌉ ≤ ⌊(a+r)/h⌋+1 := by
    have he : (⌈(a-r)/h⌉:ℝ) ≤ (⌊(a+r)/h⌋:ℝ)+1 := by linarith [(one_le_div hh).mpr hr]
    exact_mod_cast he
  have he := congrArg (fun n : ℤ => (n:ℝ)) (Int.card_Icc_of_le _ _ hl)
  push_cast at he
  rw [idx,he]
  linarith

/-- A scaled index from the interval lies within the specified radius. -/
lemma idx_out {a r : ℝ} (hh : 0 < h) {i : ℤ} (hi : i ∈ idx h a r) :
    |(i:ℝ)*h-a| ≤ r := by
  rw [idx,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh] at hi
  rw [abs_le]
  constructor <;> linarith

/-- Diagonal coordinate on the sublattice of step six. -/
def sublatticeU (h : ℝ) (i : ℤ) := (i:ℝ)*(6*h)/Real.sqrt 3

/-- Transverse coordinate on the sublattice of step six. -/
def sublatticeV (h : ℝ) (j : ℤ) := (j:ℝ)*(6*h)/Real.sqrt 2

/-- Spherical chart on the tangential sublattice. -/
def sublatticeChart (h : ℝ) (i j : ℤ) := Real.sqrt (1-sublatticeU h i^2-sublatticeV h j^2)

/-- Normal index shifted to a depth near three halves of the penetration length. -/
def lowShift (h : ℝ) (i j : ℤ) : ℤ :=
  ⌊(sublatticeChart h i j-3*ell h/2)*Real.sqrt 6/(6*h)⌋

/-- Shifted normal index. -/
def normalIndex (h : ℝ) (z : ℤ × ℤ × ℤ) := z.2.2 + lowShift h z.1 z.2.1

/-- Three rotated integer indices of a sublattice point. -/
def lowKey (h : ℝ) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (6*z.1,6*normalIndex h z,6*z.2.1)

/-- Product box of free indices before the normal shift. -/
def lowSet (h : ℝ) :=
  idx (6*h) (3*Real.sqrt 3*δ h/2) (δ h/10) ×ˢ
  (idx (6*h) 0 (width h/4) ×ˢ idx (6*h) 0 (ell h/4))

/-- The rotated indices recover the three free indices. -/
lemma low_inj : Function.Injective (lowKey h) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  simp only [lowKey,normalIndex,Prod.mk.injEq] at he ⊢
  have hi : i = i' := by omega
  have hj : j = j' := by omega
  subst i' j'
  exact ⟨rfl,rfl,by omega⟩

/-- All three index radii cover at least one step of the sublattice. -/
lemma low_scales (s : Tiny h) : 6*h ≤ δ h/10 ∧ 6*h ≤ width h/4 ∧ 6*h ≤ ell h/4 := by
  have h1 : h ≤ root20 h^9 := s.pow.symm.le.trans (s.pow_le (by decide))
  have h2 : 60*h ≤ ell h := by
    unfold ell
    linarith only [h1,mul_le_mul_of_nonneg_right s.small (show 0 ≤ root20 h^8 by have := s.root_pos; positivity),
      show 0 ≤ root20 h^8 by have := s.root_pos; positivity]
  have h3 : ell h ≤ width h := s.pow_le (by decide)
  have h4 : ell h ≤ δ h := s.pow_le (by decide)
  exact ⟨by linarith,by linarith [s.pos],by linarith [s.pos]⟩

/-- The free index box contains at least one millionth of the effective volume. -/
lemma low_card (s : Tiny h) : volW h/1000000 ≤ ((lowSet h).card:ℝ) := by
  have hh := s.pos
  have hd := s.delta_pos
  have he := s.ell_pos
  have hw := s.width_pos
  obtain ⟨h1,h2,h3⟩ := low_scales s
  rw [lowSet,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have h6 : 0 < 6*h := by positivity
  apply le_trans _ (mul_le_mul (idx_lower h6 h1 _)
    (mul_le_mul (idx_lower h6 h2 _) (idx_lower h6 h3 _) (by positivity) (by positivity))
    (by positivity) (by positivity))
  unfold volW
  field_simp
  norm_num

/-- The shifted coordinates meet the inner box inequalities. -/
lemma low_coords (s : Tiny h) {z : ℤ × ℤ × ℤ} (hz : z ∈ lowSet h) :
    7*δ h/5 ≤ sublatticeU h z.1 ∧ sublatticeU h z.1 ≤ 8*δ h/5 ∧ |sublatticeV h z.2.1| ≤ width h/3 ∧
    ell h ≤ sublatticeChart h z.1 z.2.1 - (normalIndex h z:ℝ)*(6*h)/Real.sqrt 6 ∧
    sublatticeChart h z.1 z.2.1 - (normalIndex h z:ℝ)*(6*h)/Real.sqrt 6 ≤ 2*ell h := by
  obtain ⟨hi,hj,hk⟩ := (show _ ∧ _ ∧ _ from by simpa only [lowSet,mem_product] using hz)
  have hh := s.pos
  have h6 : 0 < 6*h := by positivity
  have hu := abs_le.mp (idx_out h6 hi)
  have hv := idx_out h6 hj
  have hb := abs_le.mp (idx_out h6 hk)
  have hd := s.delta_pos
  have he := s.ell_pos
  have hw := s.width_pos
  have h1 := mul_le_mul_of_nonneg_right sqrt3_bounds.1 hd.le
  refine ⟨?_,?_,?_,?_⟩
  · rw [sublatticeU,le_div_iff₀ (by positivity)]
    linarith
  · rw [sublatticeU,div_le_iff₀ (by positivity)]
    linarith
  · rw [sublatticeV,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt 2),div_le_iff₀ (by positivity)]
    have hr : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    rw [sub_zero] at hv
    linarith [mul_le_mul_of_nonneg_right hr hw.le]
  have h2 : 1 ≤ Real.sqrt 6 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num),Real.sqrt_nonneg 6]
  have h3 := mul_le_mul_of_nonneg_right h2 he.le
  have h4 := (low_scales s).2.2
  let A := (sublatticeChart h z.1 z.2.1 - 3*ell h/2)*Real.sqrt 6
  have h5 : (lowShift h z.1 z.2.1:ℝ)*(6*h) ≤ A := (le_div_iff₀ h6).mp (Int.floor_le _)
  have h7 : A < ((lowShift h z.1 z.2.1:ℝ)+1)*(6*h) := (div_lt_iff₀ h6).mp (Int.lt_floor_add_one _)
  unfold A at h5 h7
  unfold normalIndex
  push_cast
  rw [le_sub_comm,div_le_iff₀ (by positivity),sub_le_comm,le_div_iff₀ (by positivity)]
  constructor <;> linarith only [h3,h4,h5,h7,hb.1,hb.2,he]

/-- The shifted inner coordinates have squared radius strictly below one. -/
lemma low_inside (s : Tiny h) {i j : ℤ} {x : ℝ}
    (hu : 7*δ h/5 ≤ sublatticeU h i) (hu' : sublatticeU h i ≤ 8*δ h/5) (hv : |sublatticeV h j| ≤ width h/3)
    (hd : ell h ≤ sublatticeChart h i j-x) (hd' : sublatticeChart h i j-x ≤ 2*ell h) :
    sublatticeU h i^2+x^2+sublatticeV h j^2 < 1 := by
  have hw : width h ≤ δ h := s.pow_le (by decide)
  have h1 : |sublatticeU h i| ≤ 2*δ h := by rw [abs_le]; constructor <;> linarith [s.delta_pos]
  have h2 : |sublatticeV h j| ≤ δ h := by linarith [s.delta_pos]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3 h4
  have h5 : sublatticeChart h i j^2 = 1-sublatticeU h i^2-sublatticeV h j^2 := Real.sq_sqrt (by linarith [s.delta_sq_small])
  have h6 : 1/2 ≤ sublatticeChart h i j := by
    have hn : 0 ≤ sublatticeChart h i j := Real.sqrt_nonneg _
    nlinarith only [h5,h3,h4,s.delta_sq_small,hn]
  have hx : 0 < x := by linarith [s.ell_le_delta_sq,s.delta_sq_small]
  linarith only [h5,mul_pos (s.ell_pos.trans_le hd) (by linarith : 0 < sublatticeChart h i j+x)]

/-- Each free triple yields a retained point in the inner box with the prescribed rotated indices. -/
lemma low_realize (s : Tiny h) {z : ℤ × ℤ × ℤ} (hz : z ∈ lowSet h) :
    ∃ p : Pt h, innerBox p ∧ rotated p = lowKey h z := by
  let i := z.1
  let j := z.2.1
  let b := normalIndex h z
  let r : ℤ × ℤ × ℤ := (2*i-2*b,2*i+b+3*j,2*i+b-3*j)
  obtain ⟨h1,h2,h3,h4,h5⟩ := low_coords s hz
  have hr : ((r.1:ℝ)*h)^2+((r.2.1:ℝ)*h)^2+((r.2.2:ℝ)*h)^2 < 1 := by
    have hm := low_inside s h1 h2 h3 h4 h5
    apply lt_of_eq_of_lt _ hm
    unfold sublatticeU sublatticeV
    rw [div_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    simp only [r,i,b,j]
    push_cast
    ring
  have hh := s.pos
  have hm : r ∈ retained h := by
    rw [mem_retained_iff hh]
    exact ⟨((r.1:ℝ)*h,(r.2.1:ℝ)*h,(r.2.2:ℝ)*h),
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,hr⟩
  let p : Pt h := ⟨r,hm⟩
  have hu : u p = sublatticeU h i := by simp [u,p,r,sublatticeU]; ring
  have hv : v p = sublatticeV h j := by simp [v,p,r,sublatticeV]; ring
  have hx : xi p = (b:ℝ)*(6*h)/Real.sqrt 6 := by simp [xi,p,r]; ring
  refine ⟨p,?_,?_⟩
  · unfold innerBox depth chart
    rw [hu,hv,hx]
    exact ⟨h1,h2,h3,h4,h5⟩
  · simp only [rotated,p,r,i,b,j,lowKey,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

/-- The inner box contains at least one millionth of the effective volume. -/
lemma lower_count (s : Tiny h) : volW h/1000000 ≤ countW (innerBox (h:=h)) := by
  have hi : (lowSet h).image (lowKey h) ⊆ (univ.filter (innerBox (h:=h))).image rotated := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨p,hp,he⟩ := low_realize s hz
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,he⟩
  have hc := card_le_card hi
  rw [card_image_of_injective _ low_inj,card_image_of_injective _ rotated_inj] at hc
  exact (low_card s).trans (Nat.cast_le.mpr hc)

end NLA.Statements.IE25ThreeD
end
