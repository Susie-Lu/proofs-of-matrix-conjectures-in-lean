import PF01Proof.TraceDual
import PF01Proof.Active
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- Two orthogonality constraints leave a vector outside any prescribed line. -/
lemma independent_perp (x y c : Vec) : ∃ p : Vec, p ⬝ᵥ x = 0 ∧ p ⬝ᵥ y = 0 ∧
    ∀ k : ℝ, p ≠ k • c := by
  obtain ⟨p,q,hl,hp,hp',hq,hq'⟩ := two_perp x y
  by_contra! bad
  obtain ⟨k,ek⟩ := bad p ((dotProduct_comm ..).trans hp) ((dotProduct_comm ..).trans hp')
  obtain ⟨l,el⟩ := bad q ((dotProduct_comm ..).trans hq) ((dotProduct_comm ..).trans hq')
  have e : l • p + (-k) • q = 0 := by rw [ek,el]; module
  have el0 := (LinearIndependent.pair_iff.mp hl _ _ e).1
  exact hl.ne_zero 1 (show q = 0 by rw [el,el0,zero_smul])

/-- A centered dependence of an active configuration vanishes at every active index. -/
lemma active_cancel {p : Idx → Vec} {z : Vec} {I : Cut} (hi : Active p z I)
    (α : Idx → ℝ) (ht : ∑ i, α i = 0) (he : ∑ i, α i • p i = 0) :
    ∀ i ∈ I, α i = 0 := by
  have eq : ∑ i : I, α i • (p i - z) = 0 := by
    change ∑ i ∈ I.attach, α i • (p i - z) = 0
    rw [I.sum_attach (fun i => α i • (p i - z))]
    rw [sum_subset (subset_univ I) (f := fun i => α i • (p i - z)) (by
      intro i _ hi'
      rw [hi.off hi',sub_self,smul_zero])]
    simp only [smul_sub,sum_sub_distrib,he,← Finset.sum_smul,ht,zero_smul,sub_zero]
  exact fun i hm => Fintype.linearIndependent_iff.mp hi.lin (fun j => α j) eq ⟨i,hm⟩

/-- Centered coefficients vanishing on a small set and constant outside it vanish identically. -/
lemma centered_zero {I : Cut} (di : I.card ≤ 3) (α : Idx → ℝ)
    (ht : ∑ i, α i = 0) (hi : ∀ i ∈ I, α i = 0) (w : ℝ) (ho : ∀ i ∉ I, α i = w) :
    ∀ i, α i = 0 := by
  have he : ∑ i ∈ Iᶜ, α i = ∑ _i ∈ Iᶜ, w :=
    sum_congr rfl (fun i hm => ho i (mem_compl.mp hm))
  rw [← sum_add_sum_compl I α,sum_eq_zero hi,zero_add,he,sum_const,nsmul_eq_mul] at ht
  have hn : 0 < (Iᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  have hw := (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hn.ne')
  intro i
  by_cases hm : i ∈ I
  · exact hi _ hm
  exact (ho i hm).trans hw

/-- Trace duality rules out containment of the two active supports. -/
theorem not_nested (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) {c d q z w : Vec} {I J : Cut}
    (ew : W = dyad c d) (dn : d ≠ 0) (hd : Z *ᵥ d = 0) (hq : W *ᵥ q = 0)
    (hi : Active (fun i => X i *ᵥ d) z I) (hj : Active (fun i => Y i *ᵥ q) w J)
    (dq : d ⬝ᵥ q = 0) : ¬ I ⊆ J := by
  intro inc
  obtain ⟨p,hpq,hps,np⟩ := independent_perp q ((∑ i, X i) *ᵥ d) c
  let R := dyad p d
  let α := fun i => (X i * R).trace
  have t (i) : α i = 2 * (p ⬝ᵥ X i *ᵥ d) := by
    unfold α R
    rw [trace_mul_comm,dyad_trace (pairing.sym (rowAxis.mem i))]
  have ht : ∑ i, α i = 0 := by
    simp only [t,← Finset.mul_sum,← dotProduct_sum,← sum_mulVec,hps,mul_zero]
  have hz : (R * Z).trace = 0 := by
    unfold R
    rw [dyad_trace (pairing.sym rowAxis.ext.1),hd,dotProduct_zero,mul_zero]
  obtain ⟨k,hk⟩ := dual_residual pairing rowAxis colAxis rowDim (dyad_sym p d) hz (α := α) (fun _ => rfl) ht
  have he : (∑ i, α i • Y i) *ᵥ q = 0 := by
    have e := congrArg (fun A : Mat => A *ᵥ q) hk

    rw [add_mulVec,dyad_action,hpq,dq,zero_smul,zero_smul,smul_mulVec,hq,smul_zero,
      zero_add,zero_add] at e
    exact e
  rw [sum_mulVec] at he
  simp only [smul_mulVec] at he
  have hj0 := active_cancel hj α ht he
  have h0 := centered_zero hi.card α ht (fun i hmi => hj0 i (inc hmi)) (2 * (p ⬝ᵥ z))
    (fun i hmi => by rw [t,show X i *ᵥ d = z from hi.off hmi])
  have er : dyad p d = k • dyad c d := by simpa [R,h0,ew] using hk
  exact np k (dyad_inj dn er)

end
end NLA.Statements.PF01.Eight
