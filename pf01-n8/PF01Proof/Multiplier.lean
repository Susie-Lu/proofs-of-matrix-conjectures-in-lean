import PF01Proof.Relations
namespace NLA.Statements.PF01.Eight.Slice
open Finset
noncomputable section
variable {P Q L M R S : Form} {f g : C → ℝ}

/-- A nonzero determinant of the lifts forces an affine relation away from the simultaneous zeros of
the two forms. -/
lemma coeff_line (p : Lift f P L) (q : Lift f Q M)
    (r : Lift g P R) (s : Lift g Q S)
    (hn : ∃ x, H x ∧ P x * M x - Q x * L x ≠ 0) :
    ∃ a b : ℝ, ∀ t : C, t.card = 4 →
      (g t - a - b * f t) * P (sign t) = 0 ∧
      (g t - a - b * f t) * Q (sign t) = 0 := by
  obtain ⟨d,hd⟩ := minors P Q L M (by intro t ht; rw [p t ht,q t ht]; ring)
  obtain ⟨e,he⟩ := minors L M R S (by intro t ht; rw [p t ht,q t ht,r t ht,s t ht]; ring)
  obtain ⟨k,hk⟩ := minors R S P Q (by intro t ht; rw [r t ht,s t ht]; ring)
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    obtain ⟨x,hx,h⟩ := hn
    exact h (by rw [← hd x hx]; simp [squares,h0])
  have er := cubic_rel d e k R P L (by
    intro x hx; rw [hd _ hx,he _ hx,hk _ hx]; ring) i
  have es := cubic_rel d e k S Q M (by
    intro x hx; rw [hd _ hx,he _ hx,hk _ hx]; ring) i
  refine ⟨-e i / d i,-k i / d i,fun t ht => ?_⟩
  have a := er _ (sign_mem ht)
  have b := es _ (sign_mem ht)
  rw [r _ ht,p _ ht] at a
  rw [s _ ht,q _ ht] at b
  constructor
  · field_simp
    linarith
  field_simp
  linarith

/-- A linear form plus the multiplier times another form vanishes everywhere if it vanishes off the
common zeros and the determinant is nonzero. -/
lemma remove_exception (p : Lift f P L) (q : Lift f Q M)
    (hi : Independent P Q) (hn : ∃ x, H x ∧ P x * M x - Q x * L x ≠ 0)
    (U V' : Form) (h : ∀ s : C, s.card = 4 →
      (U (sign s) + f s * V' (sign s)) * P (sign s) = 0 ∧
      (U (sign s) + f s * V' (sign s)) * Q (sign s) = 0) :
    ∀ s : C, s.card = 4 → U (sign s) + f s * V' (sign s) = 0 := by
  obtain ⟨d,hd⟩ := minors P Q L M (by intro t ht; rw [p t ht,q t ht]; ring)
  obtain ⟨i,di⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    obtain ⟨x,hx,hx'⟩ := hn
    exact hx' (by rw [← hd x hx]; simp [squares,h0])
  obtain ⟨e,he⟩ := diagonal U P V' L (by
    intro t ht
    rw [p t ht]
    linear_combination (h t ht).1)
  obtain ⟨k,hk⟩ := diagonal U Q V' M (by
    intro t ht
    rw [q t ht]
    linear_combination (h t ht).2)
  have rel := cubic_rel d e k V' Q (-P) (by
    intro x hx
    rw [hd _ hx]
    unfold squares
    rw [← he _ hx,← hk _ hx,LinearMap.neg_apply]
    ring) i
  let A : Form := d i • U - e i • M + k i • L
  have ea (s : C) (hs : s.card = 4) :
      A (sign s) = d i * (U (sign s) + f s * V' (sign s)) := by
    have z := rel _ (sign_mem hs)
    rw [LinearMap.neg_apply] at z
    simp only [A,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,p _ hs,q _ hs]
    linear_combination -f s * z
  have ha := off_linear P Q hi A (by
    intro t ht
    rw [ea _ ht,mul_assoc,mul_assoc,(h _ ht).1,(h _ ht).2,mul_zero]
    exact ⟨rfl,rfl⟩)
  intro t ht
  exact (mul_eq_zero.mp ((ea t ht).symm.trans (ha _ (sign_mem ht)))).resolve_left di

/-- A second multiplier with the two-term representation is affine in the first when the lift
determinant is nonzero. -/
theorem affine_multiplier (p : Lift f P L) (q : Lift f Q M)
    (hi : Independent P Q) (hn : ∃ x, H x ∧ P x * M x - Q x * L x ≠ 0)
    (hg : ∀ s : C, s.card = 4 → g sᶜ = g s) (ht : Two f g) :
    ∃ a b : ℝ, ∀ s : C, s.card = 4 → g s = a + b * f s := by
  obtain ⟨R,r⟩ := transfer hg ht p
  obtain ⟨S,s⟩ := transfer hg ht q
  obtain ⟨a,b,h⟩ := coeff_line p q r s hn
  obtain ⟨A,B,e⟩ := ht 0
  let J : Form := LinearMap.proj 0
  let U := A - a • J
  let V' := B - b • J
  have eq (z : C) (hz : z.card = 4) :
      U (sign z) + f z * V' (sign z) = (g z - a - b*f z) * sign z 0 := by
    simp only [U,V',J,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply]
    linear_combination -e z hz
  have aux := remove_exception p q hi hn U V' (by
    intro z hz
    rw [eq _ hz]
    constructor
    · linear_combination sign z 0 * (h z hz).1
    linear_combination sign z 0 * (h z hz).2)
  refine ⟨a,b,fun z hz => ?_⟩
  have nz : sign z 0 ≠ 0 := by rw [sign_eval hz]; split <;> norm_num
  have ee := (mul_eq_zero.mp ((eq z hz).symm.trans (aux _ hz))).resolve_right nz
  linarith
end
end NLA.Statements.PF01.Eight.Slice
