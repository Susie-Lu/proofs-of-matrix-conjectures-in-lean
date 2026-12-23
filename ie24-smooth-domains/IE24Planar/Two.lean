import IE24Planar.SignPatch
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
namespace Stencil

/-- Integer lattice with componentwise addition. -/
abbrev Grid := ℤ × ℤ

/-- First positive unit step after choosing an axis order. -/
def axialStep (b : Bool) : Grid := xy b 1 0

/-- Second positive unit step after choosing an axis order. -/
def crossStep (b : Bool) : Grid := xy b 0 1

/-- Transverse step E−N along a diagonal layer. -/
def layerStep (b : Bool) := axialStep b - crossStep b

/-- Fraction on the face in direction E. -/
def axialWeight (Ω : Set (ℝ × ℝ)) (h : ℝ) (b : Bool) (p : Grid) :=
  if b then wN h Ω p else wE h Ω p

/-- Fraction on the face in direction N. -/
def crossWeight (Ω : Set (ℝ × ℝ)) (h : ℝ) (b : Bool) (p : Grid) := axialWeight Ω h (!b) p
variable {b : Bool}

/-- The first outgoing weight is the axial face fraction. -/
lemma axialWeight_xy (b : Bool) (i j : ℤ) : axialWeight Ω h b (xy b i j) = face Ω b h i j := by
  cases b <;> rfl

/-- The second outgoing weight is the face fraction with axes exchanged. -/
lemma crossWeight_xy (b : Bool) (i j : ℤ) : crossWeight Ω h b (xy b i j) = face Ω (!b) h j i := by
  cases b <;> rfl

/-- A forward row acts by the two outgoing face fractions, with zero weight for absent neighbors. -/
lemma forward_sum (ho : SmoothDomain Ω) (hh : 0 < h) (b : Bool) (p : Pt h Ω) (F : Grid → ℝ) :
    ∑ q, forward p q * F q.val =
      axialWeight Ω h b p.val * F (p.val + axialStep b) + crossWeight Ω h b p.val * F (p.val + crossStep b) := by
  suffices h0 : ∑ q, forward p q * F q.val =
      wE h Ω p.val * F (p.val + (1,0)) + wN h Ω p.val * F (p.val + (0,1)) by
    cases b
    · exact h0
    · rw [add_comm]; exact h0
  have h1 := axis_sum ho hh false p.val.1 p.val.2 p.val.1 (.inl rfl)
  have h2 := axis_sum ho hh true p.val.2 p.val.1 p.val.2 (.inl rfl)
  rw [show 2*p.val.1+1-p.val.1=p.val.1+1 by omega] at h1
  rw [show 2*p.val.2+1-p.val.2=p.val.2+1 by omega] at h2
  simp only [xy,Bool.false_eq_true,ite_false,ite_true] at h1 h2
  rw [show (p.val.1+1,p.val.2) = p.val+(1,0) by simp [Prod.ext_iff]] at h1
  rw [show (p.val.1,p.val.2+1) = p.val+(0,1) by simp [Prod.ext_iff]] at h2
  change (∑ q : Pt h Ω, if q.val = p.val + (1,0) then wE h Ω p.val else 0) = wE h Ω p.val at h1
  change (∑ q : Pt h Ω, if q.val = p.val + (0,1) then wN h Ω p.val else 0) = wN h Ω p.val at h2
  rw [← h1,← h2,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases he : q.val = p.val + (1,0)
  · simp [forward_east he,he,Prod.ext_iff]
  by_cases hn : q.val = p.val + (0,1)
  · rw [forward_north hn,ite_eq_right he,ite_eq_left hn,hn,zero_mul,zero_add]
  rw [ite_eq_right he,ite_eq_right hn,zero_mul,zero_mul,zero_add]
  suffices hz : forward p q = 0 by rw [hz,zero_mul]
  unfold forward Before
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [w,ite_eq_right he,ite_eq_right hn]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at *; omega)

/-- Outgoing mass is the sum of the two forward face fractions. -/
lemma outMass_eq (ho : SmoothDomain Ω) (hh : 0 < h) (b : Bool) (p : Pt h Ω) :
    outMass p = axialWeight Ω h b p.val + crossWeight Ω h b p.val := by
  simpa only [mul_one,outMass] using forward_sum ho hh b p (fun _ => 1)
end Stencil
end NLA.Statements.IE24Planar
end
