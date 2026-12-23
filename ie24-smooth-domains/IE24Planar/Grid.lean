import IE24Planar.Slice
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
variable {b : Bool} {i j : ℤ}

/-- Fraction of the positive axial face of a grid cell in the chosen coordinate order. -/
def face (Ω : Set (ℝ × ℝ)) (b : Bool) (h : ℝ) (i j : ℤ) :=
  frac Ω b h (i*h+h/2) (j*h)

/-- A retained cell has an interior-domain witness in its two coordinate intervals, and conversely. -/
lemma grid_mem (ho : SmoothDomain Ω) (hh : 0 < h) :
    xy b i j ∈ retained h Ω ↔ ∃ u ∈ spanI h (i*h), ∃ v ∈ spanI h (j*h), xy b u v ∈ Ω := by
  rw [mem_retained_iff ho.1 hh]
  cases b
  · constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,hm⟩; exact ⟨u,hu,v,hv,hm⟩
    · rintro ⟨u,hu,v,hv,hm⟩; exact ⟨(u,v),⟨hu,hv⟩,hm⟩
  · constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,hm⟩; exact ⟨v,hv,u,hu,hm⟩
    · rintro ⟨u,hu,v,hv,hm⟩; exact ⟨(v,u),⟨hv,hu⟩,hm⟩

/-- Both cells incident to a face of positive fraction are retained. -/
lemma face_mem (ho : SmoothDomain Ω) (hh : 0 < h) (hf : 0 < face Ω b h i j) :
    xy b i j ∈ retained h Ω ∧ xy b (i+1) j ∈ retained h Ω := by
  have hm : (slice Ω b h (i*h+h/2) (j*h)).Nonempty := by
    by_contra hn
    simp [face,frac,Set.not_nonempty_iff_eq_empty.mp hn] at hf
  obtain ⟨v,hv,hm⟩ := hm
  rw [grid_mem ho hh,grid_mem ho hh]
  exact ⟨⟨_,⟨by linarith,le_rfl⟩,v,hv,hm⟩,
    ⟨i*h+h/2,by constructor <;> push_cast <;> linarith,v,hv,hm⟩⟩

/-- The directed weight to the next axial cell equals the corresponding face fraction. -/
lemma face_forward {p q : Pt h Ω} (hp : p.val = xy b i j) (hq : q.val = xy b (i+1) j) :
    forward p q = face Ω b h i j := by
  cases b
  · rw [forward_east (show q.val = p.val + (1,0) by simp [hp,hq,xy]),hp]
    rfl
  · rw [forward_north (show q.val = p.val + (0,1) by simp [hp,hq,xy]),hp]
    rfl

/-- The undirected weight of axial neighbors equals their shared face fraction. -/
lemma w_face (b : Bool) (i j : ℤ) :
    w h Ω (xy b i j) (xy b (i+1) j) = face Ω b h i j := by
  cases b <;> simp [xy,w,Prod.ext_iff] <;> rfl

/-- Every axial face fraction is nonnegative. -/
lemma face_nn (hh : 0 < h) (b : Bool) (i j : ℤ) : 0 ≤ face Ω b h i j := by
  unfold face frac
  positivity

/-- Summing a single face over possible opposite cells recovers its fraction, including a missing
neighbor. -/
lemma axis_sum (ho : SmoothDomain Ω) (hh : 0 < h) (b : Bool) (i j : ℤ) (k : ℤ)
    (hk : k = i ∨ k = i+1) :
    (∑ q : Pt h Ω, if q.val = xy b (2*i+1-k) j then face Ω b h i j else 0) =
      face Ω b h i j := by
  rcases (face_nn (Ω := Ω) hh b i j).eq_or_lt with hz|hz
  · simp [← hz]
  have hm : xy b (2*i+1-k) j ∈ retained h Ω := by
    rcases hk with hk|hk
    · rw [show 2*i+1-k=i+1 by omega]; exact (face_mem ho hh hz).2
    · rw [show 2*i+1-k=i by omega]; exact (face_mem ho hh hz).1
  rw [sum_eq_single_of_mem (⟨_,hm⟩ : Pt h Ω) (mem_univ _)]
  · simp
  · intro q _ hn
    exact ite_eq_right (fun he => hn (Subtype.ext he))

/-- The weighted degree is the sum of the four face fractions. -/
lemma diag_faces (ho : SmoothDomain Ω) (hh : 0 < h) (p : Pt h Ω) (hp : p.val = xy b i j) :
    a h Ω p = face Ω b h i j + face Ω b h (i-1) j +
      face Ω (!b) h j i + face Ω (!b) h (j-1) i := by
  have h1 := axis_sum ho hh b i j i (.inl rfl)
  have h2 := axis_sum ho hh b (i-1) j i (.inr (by omega))
  have h3 := axis_sum ho hh (!b) j i j (.inl rfl)
  have h4 := axis_sum ho hh (!b) (j-1) i j (.inr (by omega))
  rw [show 2*i+1-i=i+1 by omega] at h1
  rw [show 2*(i-1)+1-i=i-1 by omega] at h2
  rw [show 2*j+1-j=j+1 by omega] at h3
  rw [show 2*(j-1)+1-j=j-1 by omega] at h4
  rw [a,← h1,← h2,← h3,← h4,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have hq (u v : ℤ × ℤ) : u = v + (1,0) ↔ v = (u.1-1,u.2) := by simp [Prod.ext_iff]; omega
  have hr (u v : ℤ × ℤ) : u = v + (0,1) ↔ v = (u.1,u.2-1) := by simp [Prod.ext_iff]; omega
  cases b <;> simp only [hp,xy,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
    w,hq (i,j),hr (i,j),hq (j,i),hr (j,i),Prod.mk_add_mk,add_zero]
  all_goals
    split_ifs <;> first | (simp_all only [zero_add,add_zero] <;> rfl) | (simp only [Prod.ext_iff] at *; omega)
end NLA.Statements.IE24Planar
end
