import SP08Tail.Statement

/-!
The input: Biborski's endpoint theorem (Linear Algebra Appl. 632 (2022), Theorem 5), proved for every `a < 1`
(`biborski_general`) and specialized to `43/50 < a < 1` (`publishedInputsRight_verified`).
-/

set_option autoImplicit false

-- module Rayleigh
section
-- Rayleigh quotients and the spectrum of a real symmetric matrix.
namespace SP08Inputs
open Matrix
open scoped BigOperators MatrixOrder

noncomputable section
abbrev normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x
abbrev quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

lemma normSq_eq {n} (x : Fin n → ℝ) : normSq x = ∑ i, x i ^ 2 := by
  simp [normSq, dotProduct, pow_two]

lemma quadratic_order {n} {A B : Matrix (Fin n) (Fin n) ℝ} (hle : A ≤ B)
    (x : Fin n → ℝ) : quadratic A x ≤ quadratic B x := by
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simpa [quadratic, Matrix.sub_mulVec, dotProduct_sub] using h

lemma quadratic_scalar {n} (r : ℝ) (x : Fin n → ℝ) :
    quadratic (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r) x = r * normSq x := by
  simp [quadratic, normSq, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

lemma rayleigh_bounds {n} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (x : Fin n → ℝ) :
    sInf (spectrum ℝ A) * normSq x ≤ quadratic A x ∧
    quadratic A x ≤ sSup (spectrum ℝ A) * normSq x := by
  have hl := algebraMap_le_of_le_spectrum (a := A)
    (fun r hr => csInf_le A.finite_real_spectrum.bddBelow hr) ha
  have hu := le_algebraMap_of_spectrum_le (a := A)
    (fun r hr => le_csSup A.finite_real_spectrum.bddAbove hr) ha
  exact ⟨by simpa only [quadratic_scalar] using quadratic_order hl x,
         by simpa only [quadratic_scalar] using quadratic_order hu x⟩

lemma unit_eigenvector {n} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    ∃ x : Fin n → ℝ, normSq x = 1 ∧ A *ᵥ x = t • x := by
  rw [ha.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨j, rfl⟩ := ht
  refine ⟨⇑(ha.eigenvectorBasis j), ?_, ha.mulVec_eigenvectorBasis j⟩
  rw [normSq_eq, ← EuclideanSpace.real_norm_sq_eq, ha.eigenvectorBasis.orthonormal.1 j]
  norm_num

lemma spectrum_extremes {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) :
    sInf (spectrum ℝ A) ∈ spectrum ℝ A ∧ sSup (spectrum ℝ A) ∈ spectrum ℝ A := by
  have hne := Set.nonempty_of_mem (ha.eigenvalues_mem_spectrum_real ⟨0, hn⟩)
  exact ⟨hne.csInf_mem A.finite_real_spectrum, hne.csSup_mem A.finite_real_spectrum⟩

lemma quadratic_eigen {n} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {t : ℝ} (hx : A *ᵥ x = t • x) : quadratic A x = t * normSq x := by
  simp [quadratic, hx, normSq]

lemma positive_top {n} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (ha : ∀ i j, 0 ≤ A i j) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ normSq x = 1 ∧ A *ᵥ x = sSup (spectrum ℝ A) • x := by
  let r := sSup (spectrum ℝ A)
  obtain ⟨w, hw, he⟩ := unit_eigenvector hH (spectrum_extremes hn hH).2
  let x := fun i => |w i|
  have hx : normSq x = 1 := by simpa [normSq_eq, x] using hw
  have hle : quadratic A w ≤ quadratic A x := by
    unfold quadratic dotProduct Matrix.mulVec
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simpa [x, mul_left_comm, mul_comm, mul_assoc, abs_mul] using
      mul_le_mul_of_nonneg_left (le_abs_self (w i*w j)) (ha i j)
  have hs : quadratic A x = r * normSq x := by
    apply le_antisymm (rayleigh_bounds hH x).2
    simpa [quadratic_eigen he, hx, hw, r] using hle
  let C := algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r
  have hC : A ≤ C := le_algebraMap_of_spectrum_le (fun z hz => le_csSup A.finite_real_spectrum.bddAbove hz) hH
  have hzero : star x ⬝ᵥ ((C-A) *ᵥ x) = 0 := by
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    exact sub_eq_zero.mpr ((quadratic_scalar r x).trans hs.symm)
  have hem := (Matrix.le_iff.mp hC).dotProduct_mulVec_zero_iff.mp hzero
  rw [Matrix.sub_mulVec, sub_eq_zero] at hem
  refine ⟨x, fun i => abs_nonneg _, hx, ?_⟩
  simpa [C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using hem.symm

end
end SP08Inputs
end


namespace NLA.Statements.SP08
open Matrix _root_.SP08Inputs
open scoped MatrixOrder

private theorem eig_of_rayleigh_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {x : Fin n → ℝ} :
    (quadratic A x = sSup (spectrum ℝ A) * normSq x →
        A *ᵥ x = sSup (spectrum ℝ A) • x) ∧
    (quadratic A x = sInf (spectrum ℝ A) * normSq x →
        A *ᵥ x = sInf (spectrum ℝ A) • x) := by
  have htop := le_algebraMap_of_spectrum_le (a := A)
    (fun r hr => le_csSup A.finite_real_spectrum.bddAbove hr) hA
  have hbot := algebraMap_le_of_le_spectrum (a := A)
    (fun r hr => csInf_le A.finite_real_spectrum.bddBelow hr) hA
  constructor <;> intro hx
  · have hp := Matrix.le_iff.mp htop
    have hz := hp.dotProduct_mulVec_zero_iff (x := x)
    simp only [star_trivial, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hz
    change (sSup (spectrum ℝ A) * normSq x - quadratic A x = 0 ↔ _) at hz
    simp only [hx, sub_self, true_iff, sub_eq_zero] at hz
    exact hz.symm
  · have hp := Matrix.le_iff.mp hbot
    have hz := hp.dotProduct_mulVec_zero_iff (x := x)
    simp only [star_trivial, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hz
    change (quadratic A x - sInf (spectrum ℝ A) * normSq x = 0 ↔ _) at hz
    simp only [hx, sub_self, true_iff, sub_eq_zero] at hz
    exact hz

private theorem strict_spread {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {i j : Fin n} (hij : i ≠ j) (he : A i j ≠ 0) :
    0 < spread A := by
  have hmin := (spectrum_extremes (Nat.zero_lt_of_lt i.isLt) hA).1
  have hle := le_csSup A.finite_real_spectrum.bddAbove hmin
  by_contra! h
  have heq : sSup (spectrum ℝ A) = sInf (spectrum ℝ A) :=
    le_antisymm (sub_nonpos.mp h) hle
  let x : Fin n → ℝ := Pi.single j 1
  obtain ⟨hl, hu⟩ := rayleigh_bounds hA x
  have hx := (eig_of_rayleigh_eq hA).1 (le_antisymm hu (heq ▸ hl))
  have hi := congrFun hx i
  apply he
  simpa [x, Matrix.mulVec_single, Pi.single_apply, hij] using hi

private def bump {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i j 1 + Matrix.single j i 1

private theorem bump_apply_vec {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    bump i j *ᵥ x = Pi.single i (x j) + Pi.single j (x i) := by
  ext k
  simp [bump, Matrix.add_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]

private theorem quadratic_add_bump {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (t : ℝ) (x : Fin n → ℝ) :
    quadratic (A + t • bump i j) x = quadratic A x + t * (2 * x i * x j) := by
  simp [quadratic, Matrix.add_mulVec, Matrix.smul_mulVec, bump_apply_vec,
    dotProduct_add, dotProduct_smul, dotProduct_single]
  ring

private theorem box_bump {n : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : EntryInterval a A) (i j : Fin n) (t : ℝ)
    (ht : A i j + (if i = j then 2*t else t) ∈ Set.Icc a 1) :
    EntryInterval a (A + t • bump i j) := by
  have hsym : (A + t • bump i j).IsSymm := by
    have hb : (bump i j).IsSymm := by
      simp [bump, Matrix.IsSymm, add_comm]
    simp [Matrix.IsSymm, hA.1.eq, hb.eq]
  refine ⟨hsym, fun p q => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · by_cases hpq : i = p ∧ i = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simpa [bump, two_mul, mul_add] using ht
    · simpa [bump, Matrix.single_apply, hpq] using hA.2 p q
  · by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simpa [bump, Matrix.single_apply, hij, Ne.symm hij] using ht
    · by_cases hqp : j = p ∧ i = q
      · obtain ⟨rfl, rfl⟩ := hqp
        simpa [bump, Matrix.single_apply, hij, Ne.symm hij, ← hA.1.apply i j] using ht
      · simpa [bump, Matrix.single_apply, hpq, hqp] using hA.2 p q

private theorem same_rayleigh_gap {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n → ℝ} (hu : normSq u = 1) (hv : normSq v = 1) (hB : B.IsHermitian)
    (hgap : quadratic B u - quadratic B v = spread A) (hmax : spread B ≤ spread A) :
    B *ᵥ u = sSup (spectrum ℝ B) • u ∧ B *ᵥ v = sInf (spectrum ℝ B) • v ∧
    spread B = spread A := by
  have htop := (rayleigh_bounds hB u).2
  have hbot := (rayleigh_bounds hB v).1
  rw [hu, mul_one] at htop
  rw [hv, mul_one] at hbot
  have hmax' := hmax
  simp only [spread] at hmax' hgap
  exact ⟨(eig_of_rayleigh_eq hB).1 (by rw [hu, mul_one]; linarith),
    (eig_of_rayleigh_eq hB).2 (by rw [hv, mul_one]; linarith),
    le_antisymm hmax (by unfold spread; linarith)⟩

private theorem bump_eig_zero_coord {n : ℕ} {i j : Fin n} {d : ℝ} (hd : d ≠ 0)
    {x : Fin n → ℝ} (h : bump i j *ᵥ x = d • x) (hx : x i = 0) :
    x = 0 := by
  have hj : x j = 0 := by
    have hi := congrFun h i
    simp [bump_apply_vec, hx] at hi
    exact hi
  funext l
  have hl := congrFun h l
  exact (mul_eq_zero.mp (by simpa [bump_apply_vec, Pi.single_apply, hx, hj, eq_comm] using hl :
    d * x l = 0)).resolve_left hd

private theorem bump_common_eig_zero {n : ℕ} {i j : Fin n} {d : ℝ}
    {u v : Fin n → ℝ} (hu : normSq u = 1) (hv : normSq v = 1)
    (horth : u ⬝ᵥ v = 0) (h1 : bump i j *ᵥ u = d • u) (h2 : bump i j *ᵥ v = d • v) :
    u i = 0 ∧ v i = 0 := by
  have hd : d = 0 := by
    by_contra hne
    let x := u i • v - v i • u
    have hx : bump i j *ᵥ x = d • x := by
      simp [x, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2, smul_sub, smul_smul, mul_comm]
    have hxi : x i = 0 := by simp [x, mul_comm]
    have hz := bump_eig_zero_coord hne hx hxi
    have hdot := congrArg (fun z => z ⬝ᵥ v) hz
    change v ⬝ᵥ v = 1 at hv
    simp [x, sub_dotProduct, smul_dotProduct, hv, horth] at hdot
    have huz := bump_eig_zero_coord hne h1 hdot
    simp [huz, normSq] at hu
  subst d
  have hi₁ := congrFun h1 j
  have hi₂ := congrFun h2 j
  by_cases hij : j = i
  · subst j
    simp only [bump_apply_vec, Pi.add_apply, Pi.single_eq_same, zero_smul, Pi.zero_apply] at hi₁ hi₂
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by simpa [bump_apply_vec, Pi.single_apply, hij] using hi₁,
      by simpa [bump_apply_vec, Pi.single_apply, hij] using hi₂⟩

theorem biborski_general (a : ℝ) (ha : a < 1) : ∀ (n : ℕ), 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    EntryInterval a A → (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
    ∀ i j, A i j = a ∨ A i j = 1 := by
  intro n hn A hA hmax i j
  by_contra h
  push Not at h
  have hlo : a < A i j := lt_of_le_of_ne (hA.2 i j).1 (Ne.symm h.1)
  have hhi : A i j < 1 := lt_of_le_of_ne (hA.2 i j).2 h.2
  let ix : Fin n := ⟨0, by omega⟩
  let jx : Fin n := ⟨1, by omega⟩
  let J := candidate n 0 a
  have hJ := candidate_entryInterval n 0 a ha.le
  have hJpos : 0 < spread J := strict_spread (isHermitian_iff_isSymm.mpr hJ.1)
    (i := ix) (j := jx) (by intro he; have := congrArg Fin.val he; simp [ix, jx] at this) (by simp [J, candidate])
  have hpos := lt_of_lt_of_le hJpos (hmax J hJ)
  have hAH := isHermitian_iff_isSymm.mpr hA.1
  obtain ⟨hl, hh⟩ := spectrum_extremes (by omega) hAH
  obtain ⟨u, hu, hue⟩ := unit_eigenvector hAH hh
  obtain ⟨v, hv, hve⟩ := unit_eigenvector hAH hl
  have horth : u ⬝ᵥ v = 0 := by
    have hs := hAH.star_dotProduct_mulVec_comm u v
    simp only [star_trivial, hue, hve, dotProduct_smul, smul_eq_mul] at hs
    rw [dotProduct_comm v u] at hs
    have hh : sInf (spectrum ℝ A) ≠ sSup (spectrum ℝ A) := by
      unfold spread at hpos
      linarith
    exact (mul_eq_zero.mp (show (sInf (spectrum ℝ A) - sSup (spectrum ℝ A)) * (u ⬝ᵥ v) = 0 by
      linear_combination hs)).resolve_left (sub_ne_zero.mpr hh)
  have hgap : quadratic A u - quadratic A v = spread A := by
    simp [quadratic_eigen hue, quadratic_eigen hve, hu, hv, spread]
  have hbound (B : Matrix (Fin n) (Fin n) ℝ) (hB : EntryInterval a B) :
      quadratic B u - quadratic B v ≤ spread A := by
    have ht := (rayleigh_bounds (isHermitian_iff_isSymm.mpr hB.1) u).2
    have hb := (rayleigh_bounds (isHermitian_iff_isSymm.mpr hB.1) v).1
    rw [hu, mul_one] at ht
    rw [hv, mul_one] at hb
    exact (sub_le_sub ht hb).trans (hmax B hB)
  let step (p q : Fin n) (z : ℝ) := if p = q then (z - A p q)/2 else z - A p q
  have hstep (p q : Fin n) (z : ℝ) (hz : z ∈ Set.Icc a 1) :
      EntryInterval a (A + step p q z • bump p q) := by
    apply box_bump hA
    rwa [show A p q + (if p = q then 2 * step p q z else step p q z) = z by
      dsimp [step]
      split_ifs <;> ring]
  have hcalc (p q : Fin n) (t : ℝ) :
      quadratic (A + t • bump p q) u - quadratic (A + t • bump p q) v =
        spread A + t * (2*u p*u q - 2*v p*v q) := by
    rw [quadratic_add_bump, quadratic_add_bump, ← hgap]
    ring
  have hstepNeg : step i j a < 0 := by dsimp [step]; split_ifs <;> linarith
  have hstepPos : 0 < step i j 1 := by dsimp [step]; split_ifs <;> linarith
  have hcoef : 2*u i*u j - 2*v i*v j = 0 := by
    have h1 := hbound _ (hstep i j a ⟨le_rfl, ha.le⟩)
    have h2 := hbound _ (hstep i j 1 ⟨ha.le, le_rfl⟩)
    rw [hcalc] at h1 h2
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · linarith [mul_pos_of_neg_of_neg hstepNeg hneg]
    · linarith [mul_pos hstepPos hpos]
  let t := step i j 1
  let B := A + t • bump i j
  have hB : EntryInterval a B := hstep i j 1 ⟨ha.le, le_rfl⟩
  have ht : t ≠ 0 := ne_of_gt hstepPos
  have heq : quadratic B u - quadratic B v = spread A := by simp [B, hcalc, t, hcoef]
  obtain ⟨hBu, hBv, hs⟩ :=
    same_rayleigh_gap hu hv (isHermitian_iff_isSymm.mpr hB.1) heq (hmax B hB)
  let d := (sSup (spectrum ℝ B) - sSup (spectrum ℝ A))/t
  have hd : sInf (spectrum ℝ B) - sInf (spectrum ℝ A) = d*t := by
    dsimp [d]
    field_simp
    unfold spread at hs
    linarith
  have hd' : sSup (spectrum ℝ B) - sSup (spectrum ℝ A) = d*t := by
    dsimp [d]
    field_simp
  have hu' : bump i j *ᵥ u = d • u := by
    funext k
    have hk : ((A + t • bump i j) *ᵥ u) k = (sSup (spectrum ℝ B) • u) k :=
      congrFun hBu k
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hue, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hk ⊢
    apply (mul_right_inj' ht).mp
    have hm := congrArg (fun r => r*u k) hd'
    linear_combination hk + hm
  have hv' : bump i j *ᵥ v = d • v := by
    funext k
    have hk : ((A + t • bump i j) *ᵥ v) k = (sInf (spectrum ℝ B) • v) k :=
      congrFun hBv k
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hve, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hk ⊢
    apply (mul_right_inj' ht).mp
    have hm := congrArg (fun r => r*v k) hd
    linear_combination hk + hm
  obtain ⟨hui, hvi⟩ := bump_common_eig_zero hu hv horth hu' hv'
  have hu0 : u ≠ 0 := by intro h; simp [h, normSq] at hu
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    exact hu0 (funext h)
  have hik : i ≠ k := by intro h; subst k; exact hk hui
  let z : ℝ := if A i k = 1 then a else 1
  have hz : z ∈ Set.Icc a 1 := by dsimp [z]; split_ifs <;> constructor <;> linarith
  have hstep' : step i k z ≠ 0 := by
    simp only [step, hik, ite_false, sub_ne_zero, z]
    split_ifs with hz
    · rw [hz]; exact ne_of_lt ha
    · exact Ne.symm hz
  let C := A + step i k z • bump i k
  have hC : EntryInterval a C := hstep i k z hz
  have hc : quadratic C u - quadratic C v = spread A := by
    simp [C, hcalc, hui, hvi]
  have hCu := (same_rayleigh_gap hu hv (isHermitian_iff_isSymm.mpr hC.1) hc (hmax C hC)).1
  have hci := congrFun hCu i
  simp [C, Matrix.add_mulVec, Matrix.smul_mulVec, bump_apply_vec, hue, hui,
    hstep', hk] at hci




theorem biborskiEndpointsRight_verified : Published.BiborskiEndpointsRight :=
  fun a _ ha1 => biborski_general a ha1

theorem publishedInputsRight_verified : PublishedInputs := biborskiEndpointsRight_verified

example : ¬ (PublishedInputs → False) := fun h => h publishedInputsRight_verified

#print axioms publishedInputsRight_verified

end NLA.Statements.SP08
