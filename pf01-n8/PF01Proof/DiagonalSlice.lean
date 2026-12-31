import PF01Proof.QuadraticSlice
namespace NLA.Statements.PF01.Eight.Slice
open Finset
noncomputable section

/-- The hyperplane of vectors with coordinate sum zero. -/
def H (x : V) : Prop := (∑ i, x i) = 0
/-- The difference of a coordinate vector from the zeroth coordinate vector. -/
def vec (i : I) := point i - point 0

/-- Balanced sign vectors lie in the zero-sum hyperplane. -/
lemma sign_mem {s : C} (cutSize : s.card = 4) : H (sign s) := by
  unfold H
  rw [← sum_add_sum_compl s]
  have hc : (sᶜ).card = 4 := by rw [card_compl,cutSize]; rfl
  rw [sum_congr (s₁ := s) rfl (g := fun _ => (1/2 : ℝ)) (fun i hi => by rw [sign_eval cutSize,ite_eq_left hi]),
    sum_congr (s₁ := sᶜ) rfl (g := fun _ => (-1/2 : ℝ))
      (fun i hi => by rw [sign_eval cutSize,ite_eq_right (mem_compl.mp hi)]),
    sum_const,sum_const,cutSize,hc]
  norm_num

/-- The coordinate differences reconstruct every zero-sum vector. -/
lemma vec_sum (x : V) (hx : H x) : ∑ i, x i • vec i = x := by
  unfold H at hx
  simp only [vec,point,sub_sub_sub_cancel_right,smul_sub,sum_sub_distrib,
    ← sum_smul,hx,zero_smul,sub_zero]
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

/-- Vanishing mixed differences force equal off-diagonal entries in the coordinate-difference basis.
-/
lemma row_const (T : V →ₗ[ℝ] Form)
    (sy : ∀ x y, T x y = T y x)
    (ht : ∀ i j k : I, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
        T (vec i) (point j - point k) = 0) :
    ∃ d : ℝ, ∀ i j : I, i ≠ 0 → j ≠ 0 → i ≠ j → T (vec i) (vec j) = d := by
  have row (i j k : I) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (ij : i ≠ j) (ik : i ≠ k) :
      T (vec i) (vec j) = T (vec i) (vec k) := by
    by_cases jk : j = k
    · rw [jk]
    apply sub_eq_zero.mp
    rw [← map_sub,show vec j - vec k = point j - point k by
      unfold vec; abel]
    exact ht i j k hi hj hk ij ik jk
  have one (i : I) (hi : i ≠ 0) (h1 : i ≠ 1) :
      T (vec i) (vec 1) = T (vec 1) (vec 2) := by
    rw [sy]
    exact row 1 i 2 (by decide) hi (by decide) h1.symm (by decide)
  refine ⟨T (vec 1) (vec 2),fun i j hi hj ij => ?_⟩
  by_cases i1 : i = 1
  · subst i
    exact row 1 j 2 hi hj (by decide) ij (by decide)
  exact (row i j 1 hi hj (by decide) ij i1).trans (one i hi i1)

/-- A symmetric bilinear form with the rectangle identities has diagonal quadratic form on the
zero-sum hyperplane. -/
lemma diag_bilin (T : V →ₗ[ℝ] Form)
    (d : ℝ) (hd : ∀ i j : I, i ≠ 0 → j ≠ 0 → i ≠ j → T (vec i) (vec j) = d) :
    ∃ c : V, ∀ x : V, H x → T x x = ∑ i, x i ^ 2 * c i := by
  let c (i : I) := if i = 0 then d else T (vec i) (vec i) - d
  refine ⟨c,fun x hx => ?_⟩
  have ev (A : Form) : A x = ∑ j, x j * A (vec j) := by
    conv_lhs => rw [← vec_sum x hx]
    simp [map_sum]
  have vz : vec 0 = 0 := sub_self _
  have e (i : I) : T (vec i) x = x i * c i - x 0 * d := by
    by_cases hi : i = 0
    · simp [hi,vz,c]
    have id (j : I) : x j * T (vec i) (vec j) = x j * d +
        (if i = j then x i * c i else 0) - (if 0 = j then x 0 * d else 0) := by
      by_cases hj : j = 0
      · simp [hj,vz,hi]
      by_cases ij : i = j
      · subst j
        simp [c,hi,Ne.symm hi]
        ring
      simp [hd i j hi hj ij,ij,Ne.symm hj]
    rw [ev]
    simp only [id,sum_sub_distrib,sum_add_distrib,← sum_mul,show (∑ j, x j) = 0 from hx,
      zero_mul,zero_add,sum_ite_eq,mem_univ,↓reduceIte]
  calc
    T x x = ∑ i, x i * T (vec i) x := by
      exact ev (T.flip x)
    _ = (∑ i, x i ^ 2 * c i) - (∑ i, x i) * (x 0 * d) := by
      rw [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [e]; ring
    _ = _ := by rw [show (∑ i, x i) = 0 from hx,zero_mul,sub_zero]

/-- A sum of two products of forms vanishing on balanced signs is diagonal on the zero-sum hyperplane.
-/
theorem diagonal (A B D E : Form) (h : ∀ s : C, s.card = 4 →
    A (sign s) * B (sign s) + D (sign s) * E (sign s) = 0) :
    ∃ c : V, ∀ x : V, H x → A x * B x + D x * E x = ∑ i, x i ^ 2 * c i := by
  let T : V →ₗ[ℝ] Form :=
    A.smulRight B + B.smulRight A + D.smulRight E + E.smulRight D
  have te (x y : V) : T x y = A x * B y + A y * B x + D x * E y + D y * E x := by
    simp [T]; ring
  have sy (x y : V) : T x y = T y x := by rw [te,te]; ring
  have ht (i j k : I) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (ij : i ≠ j)
      (ik : i ≠ k) (jk : j ≠ k) : T (vec i) (point j - point k) = 0 := by
    have h1 := card_insert_le i ({j,k,0} : C)
    have h2 := card_insert_le j ({k,0} : C)
    have h3 := card_insert_le k ({0} : C)
    rw [card_singleton] at h3
    obtain ⟨s,hs,ds⟩ := exists_subset_card_eq
      (show 2 ≤ (({i,j,k,0} : C)ᶜ).card by rw [card_compl,show Fintype.card I = 8 by rfl]; omega)
    have n (a) (ha : a ∈ ({i,j,k,0} : C)) : a ∉ s := fun hm => mem_compl.mp (hs hm) ha
    have si := n i (by simp)
    have sj := n j (by simp)
    have sk := n k (by simp)
    have sz := n 0 (by simp)
    have e (a b : I) (ha : a ∉ s) (hb : b ∉ s) (ab : a ≠ b) :=
      h (insert a (insert b s)) (by simp [ha,hb,ab,ds])
    have e1 := prod_delta A B i 0 j k ij.symm hj ik.symm hk s si sz sj sk
    have e2 := prod_delta D E i 0 j k ij.symm hj ik.symm hk s si sz sj sk
    unfold delta at e1 e2
    rw [te,vec]
    linarith [e i j si sj ij,e i k si sk ik,e 0 j sz sj hj.symm,e 0 k sz sk hk.symm]
  obtain ⟨d,hd⟩ := row_const T sy ht
  obtain ⟨c,hc⟩ := diag_bilin T d hd
  refine ⟨fun i => c i / 2,fun x hx => ?_⟩
  have eq := hc x hx
  rw [te] at eq
  simp only [← mul_div_assoc,← sum_div]
  linarith
end
end NLA.Statements.PF01.Eight.Slice
