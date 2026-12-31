import PF01Proof.Rectangle
import PF01Proof.Cubic
import PF01Proof.DiagonalSlice
namespace NLA.Statements.PF01.Eight.Slice
open Finset
noncomputable section

/-- The diagonal quadratic form with the given coefficients. -/
def squares (d : V) (x : V) := ∑ i, x i ^ 2 * d i
/-- A cubic identity between three diagonal forms yields a linear relation at each coordinate. -/
lemma cubic_rel (d e f : V) (A B D : Form)
    (h : ∀ x, H x → squares d x * A x + squares e x * B x + squares f x * D x = 0)
    (i : I) (x : V) (hx : H x) : d i * A x + e i * B x + f i * D x = 0 := by
  let L := fun j => d j • A + e j • B + f j • D
  have he (y : V) (hy : H y) : ∑ j, y j ^ 2 * L j y = 0 := by
    have hh := h y hy
    unfold squares at hh
    simp only [sum_mul,← sum_add_distrib] at hh
    rw [← hh]
    apply sum_congr rfl
    intro j _
    simp [L]
    ring
  simpa [L] using Cubic.cubic_zero L he i x hx

/-- Two lifts of the same multiplier give a diagonal determinant on the hyperplane. -/
lemma minors (P Q L M : Form) (h : ∀ s : C, s.card = 4 →
    P (sign s) * M (sign s) - Q (sign s) * L (sign s) = 0) :
    ∃ d, ∀ x, H x → squares d x = P x * M x - Q x * L x := by
  obtain ⟨d,hd⟩ := diagonal P M (-Q) L (by
    intro s hs
    simp only [LinearMap.neg_apply,neg_mul,← sub_eq_add_neg]
    exact h s hs)
  refine ⟨d,fun x hx => ?_⟩
  simpa [squares,sub_eq_add_neg] using (hd x hx).symm

/-- The restrictions of the two forms to the zero-sum hyperplane are independent. -/
def Independent (P Q : Form) : Prop :=
  ∀ a b : ℝ, (∀ x : V, H x → a * P x + b * Q x = 0) → a = 0 ∧ b = 0

/-- A linear form vanishing wherever either independent test is nonzero vanishes on the hyperplane. -/
lemma off_linear (P Q : Form) (hi : Independent P Q) (R : Form)
    (h : ∀ s : C, s.card = 4 → R (sign s) * P (sign s) = 0 ∧
      R (sign s) * Q (sign s) = 0) (x : V) (hx : H x) : R x = 0 := by
  obtain ⟨d,hd⟩ := diagonal R P 0 0 (fun s hs => by simp [(h s hs).1])
  obtain ⟨e,he⟩ := diagonal R Q 0 0 (fun s hs => by simp [(h s hs).2])
  have hz (i : I) : d i = 0 := by
    have eq := cubic_rel e d 0 P (-Q) 0 (by
      intro y hy
      unfold squares
      rw [← hd _ hy,← he _ hy]
      simp
      ring) i
    have ha := hi (e i) (-d i) (by
      intro y hy
      have heq := eq y hy
      simp at heq
      linarith)
    exact neg_eq_zero.mp ha.2
  have all (y : V) (hy : H y) : R y * P y = 0 := by simpa [hz] using hd y hy
  by_contra hn
  apply one_ne_zero (hi 1 0 ?_).1
  intro y hy
  have px := (mul_eq_zero.mp (all x hx)).resolve_left hn
  have e' := all (x+y) (by
    unfold H at *
    rw [show (∑ i, (x+y) i) = (∑ i, x i) + ∑ i, y i by simp [sum_add_distrib],hx,hy,add_zero])
  rw [map_add,map_add,px,zero_add] at e'
  have p := (mul_eq_zero.mp (show R x * P y = 0 by linarith [all y hy])).resolve_left hn
  simp [p]

/-- Multiplying the first form by the cut weight gives the second form on balanced signs. -/
def Lift (f : C → ℝ) (P L : Form) :=
  ∀ s : C, s.card = 4 → L (sign s) = f s * P (sign s)

/-- Each coordinate times g is a linear form plus f times another linear form on the sign vectors. -/
def Two (f g : C → ℝ) : Prop :=
  ∀ i : I, ∃ A B : Form, ∀ s : C, s.card = 4 →
    g s * sign s i = A (sign s) + f s * B (sign s)

/-- Transfer a linear lift between multipliers through a common linear relation. -/
lemma transfer {f g : C → ℝ} (hg : ∀ s : C, s.card = 4 → g sᶜ = g s)
    (ht : Two f g) {P L : Form} (hl : Lift f P L) : ∃ R, Lift g P R := by
  let F := fun s => g s * P (sign s)
  have ho (s : C) (hs : s.card = 4) : F sᶜ = - F s := by
    simp [F,hg s hs,sign_compl]
  have h (m : I) : Quad (fun z => sign z m * F z) := by
    obtain ⟨A,B,h⟩ := ht m
    refine ⟨A,P,B,L,fun s hs => ?_⟩
    unfold F
    rw [hl s hs]
    linear_combination P (sign s) * h s hs
  obtain ⟨R,hR⟩ := odd_linear h ho
  exact ⟨R,fun s hs => (hR s hs).symm⟩

end
end NLA.Statements.PF01.Eight.Slice
