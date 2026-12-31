import Mathlib
namespace NLA.Statements.PF01.Eight.Cubic
open Finset Module
noncomputable section
abbrev V := Fin 8 → ℝ
abbrev I := Fin 8
/-- A coordinate unit vector. -/
def e (i : I) : V := Pi.single i 1
/-- Each coordinate unit vector has coordinate sum one. -/
lemma e_sum (i : I) : ∑ j, e i j = 1 := by simp [e,Pi.single_apply]

/-- Testing the cubic identity on a coordinate difference gives symmetry of the edge values. -/
lemma pair_eq (L : I → V →ₗ[ℝ] ℝ)
    (h : ∀ x : V, (∑ i, x i) = 0 → ∑ i, x i ^ 2 * L i x = 0) (i j : I) :
    L i (e i - e j) = L j (e j - e i) := by
  by_cases hi : i = j
  · subst j; rfl
  have eq := h (e i - e j) (by simp only [Pi.sub_apply,sum_sub_distrib,e_sum,sub_self])
  rw [← sum_subset (subset_univ ({i,j} : Finset I)) (by
    intro k _ hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [e,hk.1,hk.2])] at eq
  rw [sum_insert (by simp [hi]),sum_singleton] at eq
  simp [Pi.sub_apply, e, hi,Ne.symm hi] at eq ⊢
  linarith

/-- Testing the cubic identity on three coordinates makes the three edge values sum to zero. -/
lemma triangle (L : I → V →ₗ[ℝ] ℝ)
    (h : ∀ x : V, (∑ i, x i) = 0 → ∑ i, x i ^ 2 * L i x = 0)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    L i (e i - e j) + L i (e i - e k) + L j (e j - e k) = 0 := by
  have eq := h (e i + e j - (2 : ℝ) • e k) (by
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,
      sum_add_distrib,← mul_sum,e_sum]
    norm_num)
  rw [← sum_subset (subset_univ ({i,j,k} : Finset I)) (by
    intro z _ hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    simp [e,hz.1,hz.2.1,hz.2.2])] at eq
  rw [sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton] at eq
  have a := pair_eq L h i j
  have b := pair_eq L h i k
  have c := pair_eq L h j k
  simp [e,ij,ik,jk,ij.symm,ik.symm,jk.symm] at eq a b c ⊢
  linarith

/-- Symmetric edge weights with zero sum on every triangle vanish. -/
lemma triangle_zero (A : I → I → ℝ)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i j + A i k + A j k = 0)
    (i j : I) (ij : i ≠ j) : A i j = 0 := by
  obtain ⟨k,l,m,ik,il,im,jk,jl,jm,kl,km,lm⟩ :
      ∃ k l m : I, i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧
        k ≠ l ∧ k ≠ m ∧ l ≠ m := by
    have aux : ∀ a b : I, ∃ k l m : I, a ≠ k ∧ a ≠ l ∧ a ≠ m ∧ b ≠ k ∧ b ≠ l ∧ b ≠ m ∧
        k ≠ l ∧ k ≠ m ∧ l ≠ m := by decide
    exact aux i j
  linarith [ht i j k ij ik jk,ht i j l ij il jl,ht i j m ij im jm,
    ht i k l ik il kl,ht i k m ik im km,ht i l m il im lm,
    ht j k l jk jl kl,ht j k m jk jm km,ht j l m jl jm lm,ht k l m kl km lm]

/-- A vanishing sum of coordinate squares times linear forms on the zero-sum space forces each form to
vanish there. -/
theorem cubic_zero (L : I → V →ₗ[ℝ] ℝ)
    (h : ∀ x : V, (∑ i, x i) = 0 → ∑ i, x i ^ 2 * L i x = 0)
    (i : I) (x : V) (hx : ∑ j, x j = 0) : L i x = 0 := by
  have hz (j : I) : L i (e i - e j) = 0 := by
    by_cases ij : i = j
    · simp [ij]
    exact triangle_zero (fun a b => L a (e a - e b)) (triangle L h) i j ij
  have ex : ∑ j, x j • (e i - e j) = -x := by
    rw [show (fun j => x j • (e i - e j)) = (fun j => x j • e i - x j • e j) by
      funext j; rw [smul_sub],sum_sub_distrib,← sum_smul,hx,zero_smul,zero_sub]
    congr 1
    funext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  have eq := congrArg (L i) ex
  simpa [map_sum,hz] using eq.symm
end
end NLA.Statements.PF01.Eight.Cubic
