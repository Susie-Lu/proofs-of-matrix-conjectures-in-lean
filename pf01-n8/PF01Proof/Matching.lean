import Mathlib
import PF01Proof.Defs
open Finset Module
noncomputable section

variable {V : Type*} [AddCommGroup V]

/-- Find a matching of the two halves with no vanishing proper subsum.
The vectors may already have been mapped into a quotient. -/
theorem NLA.Statements.PF01.Eight.matching (K : Type) [Field K] [CharZero K]
    [Module K V] [FiniteDimensional K V] (p q : Fin 4 → V)
    (hp : ∑ i, p i = 0) (hq : ∑ i, q i = 0)
    (big : ∀ U : Submodule K V, (∀ i, p i ∈ U) → (∀ i, q i ∈ U) → 3 ≤ finrank K U) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ s : Finset (Fin 4), s.Nonempty → sᶜ.Nonempty →
      ∑ i ∈ s, (p i - q (σ i)) ≠ 0 := by
  classical
  let d (σ : Equiv.Perm (Fin 4)) (i : Fin 4) := p i - q (σ i)
  let W (σ : Equiv.Perm (Fin 4)) := Submodule.span K (Set.range (d σ))
  have mem (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : d σ i ∈ W σ :=
    Submodule.subset_span ⟨i,rfl⟩
  -- Choose partners maximizing the dimension of the difference span.
  obtain ⟨σ,_,hm⟩ := univ.exists_max_image (fun σ => finrank K (W σ)) univ_nonempty
  refine ⟨σ,?_⟩
  rintro s ⟨a,ha⟩ ⟨b,hb⟩ (hz : ∑ i ∈ s, d σ i = 0)
  have hnb := mem_compl.mp hb
  -- A zero subsum lets us recover the change of a partner from the new differences.
  have cross (i j : Fin 4) (hi : i ∈ s) (hj : j ∉ s) : q (σ i) - q (σ j) ∈ W σ := by
    let τ := (Equiv.swap i j).trans σ
    have e (k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) : d τ k = d σ k := by
      simp [d, τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hdiff : q (σ i) - q (σ j) ∈ W τ := by
      have he : ∑ k ∈ s.erase i, d τ k = ∑ k ∈ s.erase i, d σ k := by
        refine sum_congr rfl fun k hk => e k (mem_erase.mp hk).1 ?_
        exact fun eq => hj (eq ▸ (mem_erase.mp hk).2)
      have hsum := (W τ).sum_mem (t := s) (fun k _ => mem τ k)
      rw [← add_sum_erase _ _ hi, he, sum_erase_eq_sub hi, hz] at hsum
      simpa [d,τ,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hsum
    have le : W σ ≤ W τ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases ki : k = i
      · subst k
        have he : d σ i = d τ i - (q (σ i) - q (σ j)) := by
          simp only [d,τ,Equiv.trans_apply,Equiv.swap_apply_left]
          abel
        rw [he]
        exact (W τ).sub_mem (mem τ i) hdiff
      by_cases kj : k = j
      · subst k
        have he : d σ j = d τ j + (q (σ i) - q (σ j)) := by
          simp only [d,τ,Equiv.trans_apply,Equiv.swap_apply_right]
          abel
        rw [he]
        exact (W τ).add_mem (mem τ j) hdiff
      rw [← e k ki kj]
      exact mem τ k
    have eq : W σ = W τ := by
      by_contra hn
      exact (not_lt.mpr (hm τ (mem_univ _))) (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le hn))
    rwa [eq]
  have all (i : Fin 4) : q (σ i) - q (σ b) ∈ W σ := by
    by_cases hi : i ∈ s
    · exact cross i b hi hnb
    simpa using (W σ).sub_mem (cross a b ha hnb) (cross a i ha hi)
  have zero : q (σ b) ∈ W σ := by
    have he := (W σ).sum_mem (t := univ) (fun i _ => all i)
    rw [sum_sub_distrib, Equiv.sum_comp σ q, hq, zero_sub, sum_const, card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K] at he
    have h := (W σ).smul_mem ((4:K)⁻¹) ((W σ).neg_mem he)
    norm_num [smul_smul] at h
    exact h
  have mq (i) : q i ∈ W σ := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    simpa using (W σ).add_mem (all j) zero
  have large := big (W σ) (fun i => by
    simpa [d] using (W σ).add_mem (mem σ i) (mq (σ i))) mq
  have hzc : ∑ i ∈ sᶜ, d σ i = 0 := by
    have hh := sum_add_sum_compl s (d σ)
    rw [hz, zero_add] at hh
    rw [hh]
    simp only [d, sum_sub_distrib, hp, Equiv.sum_comp σ q, hq, sub_zero]
  let r := (univ.erase a).erase b
  let U := Submodule.span K (↑(r.image (d σ)) : Set V)
  have sub (k) (hka : k ≠ a) (hkb : k ≠ b) : d σ k ∈ U :=
    Submodule.subset_span (mem_image.mpr ⟨k,by simp [r,hka,hkb],rfl⟩)
  have le : W σ ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases ka : k = a
    · subst k
      have h : ∑ i ∈ s.erase a, d σ i ∈ U := U.sum_mem fun i hi =>
        sub i (mem_erase.mp hi).1 (fun eq => hnb (eq ▸ (mem_erase.mp hi).2))
      rw [sum_erase_eq_sub ha, hz, zero_sub] at h
      simpa using U.neg_mem h
    by_cases kb : k = b
    · subst k
      have h : ∑ i ∈ sᶜ.erase b, d σ i ∈ U := U.sum_mem fun i hi =>
        sub i (fun eq => mem_compl.mp (mem_erase.mp hi).2 (eq ▸ ha)) (mem_erase.mp hi).1
      rw [sum_erase_eq_sub hb, hzc, zero_sub] at h
      simpa using U.neg_mem h
    exact sub k ka kb
  have ba : b ≠ a := by rintro rfl; contradiction
  have n : r.card = 2 := by
    simp [r, card_erase_of_mem, ba]
  have small : finrank K U ≤ 2 :=
    (finrank_span_finset_le_card (R := K) _).trans (card_image_le.trans n.le)
  exact (by decide : ¬ 3 ≤ 2) (large.trans ((Submodule.finrank_mono le).trans small))
end
