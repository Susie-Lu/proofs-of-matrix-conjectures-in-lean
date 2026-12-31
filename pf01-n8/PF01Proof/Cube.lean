import PF01Proof.Matching

namespace NLA.Statements.PF01.Eight
open Finset Module
noncomputable section

/-- Any four-set can be parametrized by four indices while preserving finite sums. -/
lemma enumerate4 (s : Finset (Fin 8)) (cutSize : s.card = 4) :
    ∃ a : Fin 4 → Fin 8, Function.Injective a ∧ (∀ i, a i ∈ s) ∧
      ∀ {E : Type} [AddCommGroup E] (p : Fin 8 → E), ∑ i, p (a i) = ∑ j ∈ s, p j := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = 4 by simpa using cutSize)).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property, ?_⟩
  intro E _ p
  exact (Equiv.sum_comp e fun i => p i.val).trans (sum_attach s p)

/-- Continuation of a quadratic identity across the zero set of at least three
independent centered linear forms on balanced cuts. -/
theorem cube_continue (K : Type) [Field K] [CharZero K] {V G R : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup G] [AddCommGroup R]
    (p : Fin 8 → V) (hp : ∑ i, p i = 0)
    (big : ∀ U : Submodule K V, (∀ i, p i ∈ U) → 3 ≤ finrank K U)
    (g : Fin 8 → G) (Q : G → R)
    (cube : ∀ x a b c, Q x - Q (x+a) - Q (x+b) - Q (x+c) +
      Q (x+a+b) + Q (x+a+c) + Q (x+b+c) - Q (x+a+b+c) = 0)
    (supp : ∀ t : Finset (Fin 8), t.card = 4 → ∑ i ∈ t, p i ≠ 0 → Q (∑ i ∈ t, g i) = 0)
    (s : Finset (Fin 8)) (cutSize : s.card = 4) : Q (∑ i ∈ s, g i) = 0 := by
  by_cases hz : ∑ i ∈ s, p i = 0
  case neg => exact supp s cutSize hz
  have hc : sᶜ.card = 4 := by rw [card_compl,cutSize]; rfl
  obtain ⟨a,ha,ma,sa⟩ := enumerate4 s cutSize
  obtain ⟨b,hb,mb,sb⟩ := enumerate4 sᶜ hc
  have eq : ∑ i, p (b i) = 0 := by
    have h := sum_add_sum_compl s p
    rw [sb p]; rwa [hz,zero_add,hp] at h
  have span (U : Submodule K V) (h : ∀ i, p (a i) ∈ U) (k : ∀ i, p (b i) ∈ U) :
      3 ≤ finrank K U := by
    apply big
    have cov (t : Finset (Fin 8)) (ht : t.card = 4) (f : Fin 4 → Fin 8)
        (hf : Function.Injective f) (m : ∀ i, f i ∈ t) :
        univ.image f = t := eq_of_subset_of_card_le
          (image_subset_iff.mpr fun i _ => m i) (by rw [card_image_of_injective _ hf, ht]; simp)
    intro i
    by_cases hi : i ∈ s
    · rw [← cov s cutSize a ha ma] at hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact h j
    · have hm := mem_compl.mpr hi
      rw [← cov sᶜ hc b hb mb] at hm
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact k j
  obtain ⟨σ,hσ⟩ := matching K (fun i => p (a i)) (fun i => p (b i))
    ((sa p).trans hz) eq span
  let d (i : Fin 4) := g (b (σ i)) - g (a i)
  have step (r : Finset (Fin 4)) (hr : r.Nonempty) (hr' : rᶜ.Nonempty) :
      Q ((∑ i ∈ s, g i) + ∑ i ∈ r, d i) = 0 := by
    let f (i) := if i ∈ r then b (σ i) else a i
    have ne (i j) : b (σ i) ≠ a j := fun he => mem_compl.mp (mb (σ i)) (he ▸ ma j)
    have inj : Function.Injective f := by
      intro i j h
      simp only [f] at h
      split_ifs at h
      · exact σ.injective (hb h)
      · exact (ne i j h).elim
      · exact (ne j i h.symm).elim
      · exact ha h
    have val {E : Type} [AddCommGroup E] (w : Fin 8 → E) :
        ∑ j ∈ univ.image f, w j = (∑ i ∈ s, w i) - ∑ i ∈ r, (w (a i) - w (b (σ i))) := by
      rw [sum_image inj.injOn, ← sa w, ← Fintype.sum_ite_mem r (fun i => w (a i) - w (b (σ i))),
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ r <;> simp [f,hi]
    have h := supp (univ.image f) (by rw [card_image_of_injective _ inj]; simp)
      (by rw [val p,hz,zero_sub]; exact neg_ne_zero.mpr (hσ r hr hr'))
    rw [val g, sum_sub_distrib] at h
    unfold d; rw [sum_sub_distrib]
    suffices (∑ i ∈ s, g i) + ((∑ i ∈ r, g (b (σ i))) - ∑ i ∈ r, g (a i)) =
        (∑ i ∈ s, g i) - ((∑ i ∈ r, g (a i)) - ∑ i ∈ r, g (b (σ i))) by rw [this]; exact h
    abel
  have h := cube (∑ i ∈ s, g i) (d 0) (d 1) (d 2)
  have a0 := step {0} (by decide) (by decide)
  have a1 := step {1} (by decide) (by decide)
  have a2 := step {2} (by decide) (by decide)
  have a01 := step {0,1} (by decide) (by decide)
  have a02 := step {0,2} (by decide) (by decide)
  have a12 := step {1,2} (by decide) (by decide)
  have a012 := step {0,1,2} (by decide) (by decide)
  simp [← add_assoc] at a0 a1 a2 a01 a02 a12 a012
  simpa only [a0,a1,a2,a01,a02,a12,a012,sub_zero,add_zero] using h
end
end NLA.Statements.PF01.Eight
