import Mathlib
import PF01Proof.Defs

/-!
# FiveFrom 9: `M⁽⁹⁾` has no PSD factorization of size four

1. *Reduction* (`no_four_nine`, `Sym9.affine_side`, `affine_impossible`).
   - Complement the columns.
   - One family is affine, `a s = ∑_{i∈s} X i`, with independent `X i`; otherwise there would be eleven independent
     symmetric 4×4 matrices.
   - Restrict to the eight elements other than the last.
   - Normalize by `S = R0ᵀ R0`, where `S = ∑_{i<8} X i` is positive definite.
   - The complementary column sums are collinear, since the joint symmetric trace kernel has dimension at most one.
2. *Eight-element theorem* (`Normalized.impossible`).
   - Defects `P − P²` live only at the two extreme column sums.
   - An extremum of rank at most two is excluded by `thirdCut`, `threeSigns` and the two-plane lemma.
   - Otherwise all defects vanish on a plane `W`. Equal cut norms (`fourRestrictions`) give three independent
     differences `V i − V z` killing `W`, which the two-plane lemma excludes.
3. *Tail* (`fiveFrom_nine`): `M⁽ⁿ⁾` is a submatrix of `M⁽ⁿ⁺¹⁾`.

-/

namespace NLA.Statements.PF01.Nine

open Matrix Finset

noncomputable section

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-! ## Slices -/

/-- There is room to exchange two indices on a slice. -/
lemma room {n : ℕ} (u : Finset (Fin n)) (i j : Fin n) (k : ℕ) (hk : k + 2 ≤ u.card) :
    ∃ s ⊆ u, s.card = k ∧ i ∉ s ∧ j ∉ s := by
  have h := le_card_sdiff ({i,j} : Finset (Fin n)) u
  have b := card_insert_le i ({j} : Finset (Fin n))
  rw [card_singleton] at b
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (show k ≤ (u \ {i,j}).card by omega)
  refine ⟨s, fun a ha => (mem_sdiff.mp (hs ha)).1, hcard, ?_, ?_⟩
  · exact fun hi => (mem_sdiff.mp (hs hi)).2 (by simp)
  · exact fun hj => (mem_sdiff.mp (hs hj)).2 (by simp)

/-- Fixed-size subset sums separate coefficients in any real vector space. -/
lemma slice_linear {n : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    (u : Finset (Fin n)) (k : ℕ) (hk : k + 2 ≤ u.card) (f : Fin n → G)
    (h : ∀ s ⊆ u, s.card = k + 1 → ∑ i ∈ s, f i = 0) (i : Fin n) (hi : i ∈ u) :
    f i = 0 := by
  have hc (j : Fin n) (hj : j ∈ u) : f j = f i := by
    obtain ⟨s, hs, he, h₁, h₂⟩ := room u i j k hk
    have a := h (insert i s) (insert_subset hi hs) (by rw [card_insert_of_notMem h₁, he])
    have b := h (insert j s) (insert_subset hj hs) (by rw [card_insert_of_notMem h₂, he])
    rw [sum_insert h₁] at a
    rw [sum_insert h₂] at b
    exact add_right_cancel (b.trans a.symm)
  obtain ⟨s, hs, he⟩ := exists_subset_card_eq (show k + 1 ≤ u.card by omega)
  have hz := h s hs he
  rw [sum_eq_card_nsmul (fun j hj => hc j (hs hj)), he, ← Nat.cast_smul_eq_nsmul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)

/-! ## Positive semidefinite helpers -/

/-- A zero of a positive semidefinite quadratic form lies in its matrix kernel. -/
lemma quad_zero {A : Mat} (h : A.PosSemidef) {x : Fin 4 → ℝ} (hx : x ⬝ᵥ A *ᵥ x = 0) :
    A *ᵥ x = 0 :=
  h.dotProduct_mulVec_zero_iff.mp (by simpa using hx)

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
lemma quad_nonneg {A : Mat} (h : A.PosSemidef) (x : Fin 4 → ℝ) : 0 ≤ x ⬝ᵥ A *ᵥ x := by
  simpa using h.dotProduct_mulVec_nonneg x

/-- A kernel vector of a sum of two PSD matrices is killed by the first summand. -/
lemma sum_kill {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef) {x : Fin 4 → ℝ}
    (h : (A + B) *ᵥ x = 0) : A *ᵥ x = 0 := by
  apply quad_zero ha
  have e : x ⬝ᵥ (A + B) *ᵥ x = 0 := by rw [h, dotProduct_zero]
  rw [add_mulVec, dotProduct_add] at e
  linarith [quad_nonneg ha x, quad_nonneg hb x]

/-- A PSD matrix with trivial kernel is positive definite. -/
lemma pd_of_kernel {A : Mat} (h : A.PosSemidef) (hk : ∀ x, A *ᵥ x = 0 → x = 0) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos h.isHermitian (fun x hx => ?_)
  have h0 := quad_nonneg h x
  simp only [star_trivial]
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (hk x (quad_zero h h1.symm)) hx

/-- A positive definite matrix has trivial kernel. -/
lemma pd_kernel {A : Mat} (h : A.PosDef) {x : Fin 4 → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have := h.dotProduct_mulVec_pos hne
  simp [hx] at this

/-- Trace-orthogonal PSD matrices have zero product. -/
lemma product_zero {P Q : Mat} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : (P * Q).trace = 0) : P * Q = 0 := by
  open scoped MatrixOrder in
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  open scoped MatrixOrder in
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.nonneg
  simp only [star_eq_conjTranspose] at ht ⊢
  have hz : a * bᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc (aᴴ * a) bᴴ b, trace_mul_cycle] at ht
    simpa only [Matrix.mul_assoc] using ht
  rw [← Matrix.mul_assoc, Matrix.mul_assoc aᴴ a bᴴ, hz, Matrix.mul_zero, Matrix.zero_mul]

/-- For a real symmetric matrix, `tr(Z Z) = 0` forces `Z = 0`. -/
lemma sq_trace_zero {Z : Mat} (hs : Z.IsSymm) (h : (Z * Z).trace = 0) : Z = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  have : Zᴴ = Z := by
    rw [conjTranspose_eq_transpose_of_trivial]; exact hs.eq
  rwa [this]

/-! ## Dimension bounds by coordinates -/

/-- A linear map injective on the span of an independent family preserves independence. -/
lemma indep_map {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (Z : ι → V) (hl : LinearIndependent ℝ Z) (L : V →ₗ[ℝ] W)
    (good : ∀ g : ι → ℝ, L (∑ i, g i • Z i) = 0 → ∑ i, g i • Z i = 0) :
    LinearIndependent ℝ (L ∘ Z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp hl g
  apply good
  simpa only [map_sum, map_smul, Function.comp_apply] using hg

/-- A coordinate restriction of a matrix. -/
def coordL (p : Fin 4 × Fin 4 → Prop) : Mat →ₗ[ℝ] ({q // p q} → ℝ) where
  toFun Y q := Y q.1.1 q.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite sum of symmetric matrices is symmetric. -/
lemma sym_sum {ι : Type*} (s : Finset ι) (f : ι → Mat) (h : ∀ i ∈ s, (f i).IsSymm) :
    (∑ i ∈ s, f i).IsSymm := by
  unfold IsSymm
  rw [transpose_sum]
  exact sum_congr rfl (fun i hi => (h i hi).eq)

/-- A real linear combination of symmetric matrices is symmetric. -/
lemma sym_comb {ι : Type*} [Fintype ι] (Z : ι → Mat) (hs : ∀ i, (Z i).IsSymm) (g : ι → ℝ) :
    (∑ i, g i • Z i).IsSymm :=
  sym_sum _ _ (fun i _ => (hs i).smul _)

/-- At most ten independent real symmetric `4 × 4` matrices. -/
theorem sym_bound {ι : Type*} [Fintype ι] (Z : ι → Mat) (hs : ∀ i, (Z i).IsSymm)
    (hl : LinearIndependent ℝ Z) : Fintype.card ι ≤ 10 := by
  have h := (indep_map Z hl (coordL fun q => q.1 ≤ q.2) ?_).fintype_card_le_finrank
  · rw [Module.finrank_fintype_fun_eq_card] at h
    exact h.trans (by decide)
  intro g hg
  have hsy := sym_comb Z hs g
  set Y := ∑ i, g i • Z i
  ext i j
  rcases le_total i j with hij | hji
  · exact congrFun hg ⟨(i,j), hij⟩
  · rw [hsy.apply j i]
    exact congrFun hg ⟨(j,i), hji⟩

/-- Omitting one row and column leaves six upper triangular coordinates. -/
lemma off_card : ∀ k : Fin 4,
    Fintype.card {q : Fin 4 × Fin 4 // q.1 ≤ q.2 ∧ q.1 ≠ k ∧ q.2 ≠ k} = 6 := by decide

/-- At most six independent real symmetric `4 × 4` matrices share a nonzero kernel vector. -/
theorem kernel_bound {ι : Type*} [Fintype ι] (Z : ι → Mat) (hs : ∀ i, (Z i).IsSymm)
    (v : Fin 4 → ℝ) (hv : v ≠ 0) (hk : ∀ i, Z i *ᵥ v = 0)
    (hl : LinearIndependent ℝ Z) : Fintype.card ι ≤ 6 := by
  obtain ⟨k, hk0⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have h := (indep_map Z hl (coordL fun q => q.1 ≤ q.2 ∧ q.1 ≠ k ∧ q.2 ≠ k) ?_).fintype_card_le_finrank
  · rw [Module.finrank_fintype_fun_eq_card] at h
    exact h.trans (off_card k).le
  intro g hg
  have hsy := sym_comb Z hs g
  have hkv : (∑ i, g i • Z i) *ᵥ v = 0 := by
    simp only [sum_mulVec, smul_mulVec, hk, smul_zero, sum_const_zero]
  set Y := ∑ i, g i • Z i
  have off (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) : Y i j = 0 := by
    rcases le_total i j with hij | hji
    · exact congrFun hg ⟨(i,j), hij, hi, hj⟩
    · rw [hsy.apply j i]
      exact congrFun hg ⟨(j,i), hji, hj, hi⟩
  have col (i : Fin 4) (hi : i ≠ k) : Y i k = 0 := by
    have e := congrFun hkv i
    simp only [mulVec, dotProduct, Pi.zero_apply] at e
    rw [sum_eq_single k (fun j _ hj => by rw [off i j hi hj, zero_mul]) (by simp)] at e
    exact (mul_eq_zero.mp e).resolve_right hk0
  have diag : Y k k = 0 := by
    have e := congrFun hkv k
    simp only [mulVec, dotProduct, Pi.zero_apply] at e
    rw [sum_eq_single k (fun j _ hj => by rw [hsy.apply j k, col j hj, zero_mul]) (by simp)] at e
    exact (mul_eq_zero.mp e).resolve_right hk0
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; exact diag
  · subst hi; rw [hsy.apply j i]; exact col j hj
  · subst hj; exact col i hi
  · exact off i j hi hj

/-! ## The two-plane lemma -/

/-- Normal form: three independent symmetric matrices vanishing on the first two coordinates
cannot all be trace-orthogonal to a positive definite matrix. -/
lemma plane_normal (Z : Fin 3 → Mat) (hs : ∀ j, (Z j).IsSymm)
    (h0 : ∀ j i, Z j i 0 = 0) (h1 : ∀ j i, Z j i 1 = 0) (hl : LinearIndependent ℝ Z)
    (T : Mat) (hT : T.PosDef) (ht : ∀ j, (Z j * T).trace = 0) : False := by
  have h := (indep_map Z hl (coordL fun q => (q = (2,3) ∨ q = (3,3))) ?_).fintype_card_le_finrank
  · rw [Module.finrank_fintype_fun_eq_card] at h
    revert h
    decide
  intro g hg
  have hsy := sym_comb Z hs g
  have hz0 (i : Fin 4) : (∑ j, g j • Z j) i 0 = 0 := by
    simp [Matrix.sum_apply, h0]
  have hz1 (i : Fin 4) : (∑ j, g j • Z j) i 1 = 0 := by
    simp [Matrix.sum_apply, h1]
  have htr : ((∑ j, g j • Z j) * T).trace = 0 := by
    simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, ht, smul_zero,
      sum_const_zero]
  set Y := ∑ j, g j • Z j
  have a23 : Y 2 3 = 0 := congrFun hg ⟨(2,3), Or.inl rfl⟩
  have a33 : Y 3 3 = 0 := congrFun hg ⟨(3,3), Or.inr rfl⟩
  have r0 (j : Fin 4) : Y 0 j = 0 := by rw [hsy.apply j 0]; exact hz0 j
  have r1 (j : Fin 4) : Y 1 j = 0 := by rw [hsy.apply j 1]; exact hz1 j
  have a32 : Y 3 2 = 0 := by rw [hsy.apply 2 3]; exact a23
  have a22 : Y 2 2 = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, r0, r1, hz0, hz1, a23, a33,
      a32, zero_mul, add_zero, zero_add] at htr
    exact (mul_eq_zero.mp htr).resolve_right (ne_of_gt (hT.diag_pos))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [r0, r1, hz0, hz1, a22, a23, a32, a33]

/-- Extending two independent vectors of `ℝ⁴` to a basis. -/
lemma extend_two (k0 k1 : Fin 4 → ℝ) (hk : LinearIndependent ℝ ![k0, k1]) :
    ∃ G : Mat, IsUnit G ∧ G *ᵥ Pi.single 0 1 = k0 ∧ G *ᵥ Pi.single 1 1 = k1 := by
  have fr : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hk (by rw [fr]; norm_num)
  obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hx (by rw [fr]; norm_num)
  set v : Fin 4 → (Fin 4 → ℝ) := Fin.snoc (Fin.snoc ![k0, k1] x) y
  have hu : IsUnit (Matrix.of v) := linearIndependent_rows_iff_isUnit.mp hy
  refine ⟨(Matrix.of v)ᵀ, (isUnit_transpose _).mpr hu, ?_, ?_⟩
  · rw [mulVec_single_one]
    ext i
    rfl
  · rw [mulVec_single_one]
    ext i
    rfl

/-- **Two-plane lemma.** Three independent symmetric matrices killing two independent vectors
cannot all be trace-orthogonal to one positive definite matrix. -/
theorem plane_lemma (k0 k1 : Fin 4 → ℝ) (hk : LinearIndependent ℝ ![k0, k1])
    (Z : Fin 3 → Mat) (hs : ∀ j, (Z j).IsSymm) (h0 : ∀ j, Z j *ᵥ k0 = 0)
    (h1 : ∀ j, Z j *ᵥ k1 = 0) (hl : LinearIndependent ℝ Z)
    (T : Mat) (hT : T.PosDef) (ht : ∀ j, (Z j * T).trace = 0) : False := by
  obtain ⟨G, hG, g0, g1⟩ := extend_two k0 k1 hk
  obtain ⟨Gi, hGi, hiG⟩ : ∃ Gi : Mat, Gi * G = 1 ∧ G * Gi = 1 := by
    obtain ⟨u, rfl⟩ := hG
    exact ⟨↑u⁻¹, u.inv_mul, u.mul_inv⟩
  have hGt : Gᵀ * Giᵀ = 1 := by rw [← transpose_mul, hGi, transpose_one]
  have hGt' : Giᵀ * Gᵀ = 1 := by rw [← transpose_mul, hiG, transpose_one]
  apply plane_normal (fun j => Gᵀ * Z j * G) _ _ _ _ (Gi * T * Giᵀ) _ _
  · intro j
    unfold IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, (hs j).eq, Matrix.mul_assoc]
  · intro j i
    have e : (Gᵀ * Z j * G) *ᵥ Pi.single 0 1 = 0 := by
      rw [← mulVec_mulVec, g0, ← mulVec_mulVec, h0, mulVec_zero]
    have := congrFun e i
    rwa [mulVec_single_one] at this
  · intro j i
    have e : (Gᵀ * Z j * G) *ᵥ Pi.single 1 1 = 0 := by
      rw [← mulVec_mulVec, g1, ← mulVec_mulVec, h1, mulVec_zero]
    have := congrFun e i
    rwa [mulVec_single_one] at this
  · have key (X : Mat) : Giᵀ * (Gᵀ * X * G) * Gi = X := by
      calc Giᵀ * (Gᵀ * X * G) * Gi = (Giᵀ * Gᵀ) * X * (G * Gi) := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [hGt', hiG, Matrix.one_mul, Matrix.mul_one]
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp hl g
    have e := congrArg (fun X => Giᵀ * X * Gi) hg
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_zero, Matrix.zero_mul, key] at e
    exact e
  · have inj : Function.Injective fun v : Fin 4 → ℝ => v ᵥ* Gi := by
      intro a b hab
      have e := congrArg (fun w => w ᵥ* G) hab
      simpa only [vecMul_vecMul, hGi, vecMul_one] using e
    have := hT.mul_mul_conjTranspose_same (B := Gi) inj
    simpa only [conjTranspose_eq_transpose_of_trivial] using this
  · intro j
    have e : Gᵀ * Z j * G * (Gi * T * Giᵀ) = Gᵀ * (Z j * T) * Giᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc G Gi, hiG, Matrix.one_mul]
    rw [e, trace_mul_cycle, ← Matrix.mul_assoc, hGt', Matrix.one_mul, ht j]

/-! ## Kernels and orthogonal planes -/

/-- Either the kernel lies on a line, or it contains two independent vectors. -/
lemma ker_dichotomy (C : Mat) :
    (∃ a : Fin 4 → ℝ, ∀ x, C *ᵥ x = 0 → ∃ c : ℝ, x = c • a) ∨
      (∃ k0 k1 : Fin 4 → ℝ, LinearIndependent ℝ ![k0, k1] ∧ C *ᵥ k0 = 0 ∧ C *ᵥ k1 = 0) := by
  by_cases h : ∃ k0 k1 : Fin 4 → ℝ, LinearIndependent ℝ ![k0, k1] ∧ C *ᵥ k0 = 0 ∧ C *ᵥ k1 = 0
  · exact Or.inr h
  left
  by_cases hz : ∃ a : Fin 4 → ℝ, a ≠ 0 ∧ C *ᵥ a = 0
  · obtain ⟨a, ha, hca⟩ := hz
    refine ⟨a, fun x hx => ?_⟩
    by_contra hn
    apply h
    refine ⟨a, x, LinearIndependent.pair_iff.mpr ?_, hca, hx⟩
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right ha, rfl⟩
    · exfalso
      apply hn
      refine ⟨-s / t, ?_⟩
      have e : t • x = -(s • a) := eq_neg_of_add_eq_zero_right hst
      have e2 := congrArg (fun w => t⁻¹ • w) e
      simp only [smul_smul, inv_mul_cancel₀ ht, one_smul, smul_neg] at e2
      rw [e2, neg_div, neg_smul, div_eq_inv_mul]
  · refine ⟨0, fun x hx => ⟨0, ?_⟩⟩
    by_contra hne
    exact hz ⟨x, by simpa using hne, hx⟩

/-- Two independent vectors orthogonal to two given vectors. -/
lemma two_perp (a b : Fin 4 → ℝ) :
    ∃ w0 w1 : Fin 4 → ℝ, LinearIndependent ℝ ![w0, w1] ∧
      a ⬝ᵥ w0 = 0 ∧ b ⬝ᵥ w0 = 0 ∧ a ⬝ᵥ w1 = 0 ∧ b ⬝ᵥ w1 = 0 := by
  let Φ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (Matrix.of ![a, b]).mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range Φ) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa using this
  have hk : 2 ≤ Module.finrank ℝ (LinearMap.ker Φ) := by
    have := LinearMap.finrank_range_add_finrank_ker Φ
    simp only [Module.finrank_fin_fun] at this
    omega
  have h0 : LinearIndependent ℝ (Fin.elim0 : Fin 0 → LinearMap.ker Φ) :=
    linearIndependent_empty_type
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank h0 (by omega)
  obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hx (by omega)
  have hl := hy.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
  have hx0 : of ![a, b] *ᵥ (x : Fin 4 → ℝ) = 0 := x.property
  have hy0 : of ![a, b] *ᵥ (y : Fin 4 → ℝ) = 0 := y.property
  have ex0 := congrFun hx0 0
  have ex1 := congrFun hx0 1
  have ey0 := congrFun hy0 0
  have ey1 := congrFun hy0 1
  simp only [mulVec, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at ex0 ex1 ey0 ey1
  refine ⟨x, y, ?_, ex0, ex1, ey0, ey1⟩
  convert hl using 1
  funext i
  fin_cases i <;> rfl

/-- Differences against a fourth index of three distinct members of an independent family. -/
lemma diff_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → Mat)
    (hl : LinearIndependent ℝ V) (i1 i2 i3 z : ι) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3)
    (h23 : i2 ≠ i3) (h1z : i1 ≠ z) (h2z : i2 ≠ z) (h3z : i3 ≠ z) :
    LinearIndependent ℝ ![V i1 - V z, V i2 - V z, V i3 - V z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  let c : ι → ℝ := fun j => (if j = i1 then g 0 else 0) + (if j = i2 then g 1 else 0) +
    (if j = i3 then g 2 else 0) - (if j = z then g 0 + g 1 + g 2 else 0)
  have hc : ∑ j, c j • V j = 0 := by
    simp only [c, sub_smul, add_smul, ite_smul, zero_smul, sum_sub_distrib, sum_add_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte]
    rw [← hg]
    simp only [smul_sub]
    abel
  have z0 := Fintype.linearIndependent_iff.mp hl c hc
  have e1 := z0 i1
  have e2 := z0 i2
  have e3 := z0 i3
  simp only [c, h12, h13, h1z, h12.symm, h23, h2z, h13.symm, h23.symm, h3z, ↓reduceIte]
    at e1 e2 e3
  intro i
  fin_cases i
  · simpa using e1
  · simpa using e2
  · simpa using e3

/-! ## Defects -/

/-- If P and I − P annihilate the respective PSD factors Q and R by trace, then (P − P²)(Q + R) = 0.
-/
theorem defect_kills_sum {P Q R : Mat}
    (hp : P.PosSemidef) (hp' : (1-P).PosSemidef) (hq : Q.PosSemidef) (hr : R.PosSemidef)
    (ht : (P*Q).trace = 0) (ht' : ((1-P)*R).trace = 0) :
    (P-P*P)*(Q+R) = 0 := by
  have h := product_zero hp hq ht
  have h' := product_zero hp' hr ht'
  rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.mul_zero, sub_zero, zero_add,
      show P - P*P = P*(1-P) by rw [Matrix.mul_sub, Matrix.mul_one], Matrix.mul_assoc, h',
      Matrix.mul_zero]

section cube
variable {R : Type*} [Ring R]

/-- The failure of a matrix to be idempotent, measured by P − P². -/
def defect (P : R) : R := P - P*P

/-- The third finite difference of the defect vanishes, even for noncommuting increments. -/
theorem cube (P a b c : R) :
    defect P - defect (P+a) - defect (P+b) - defect (P+c) +
    defect (P+a+b) + defect (P+a+c) + defect (P+b+c) - defect (P+a+b+c) = 0 := by
  unfold defect
  noncomm_ring

/-- Vanishing of the defect times T at seven cube vertices forces it at the eighth. -/
theorem isolate (P a b c T : R)
    (ha : defect (P+a)*T = 0) (hb : defect (P+b)*T = 0) (hc : defect (P+c)*T = 0)
    (hab : defect (P+a+b)*T = 0) (hac : defect (P+a+c)*T = 0) (hbc : defect (P+b+c)*T = 0)
    (habc : defect (P+a+b+c)*T = 0) : defect P*T = 0 := by
  have h := congrArg (fun x => x*T) (cube P a b c)
  simpa only [sub_mul,add_mul,ha,hb,hc,hab,hac,hbc,habc,zero_mul,sub_zero,add_zero] using h
end cube

section swaps
open Finset
variable {R : Type*} [Ring R]

/-- A four-set with one designated member can be enumerated starting there. -/
private theorem listFour (I : Finset (Fin 8)) (a : Fin 8) (h : #I = 4) (ha : a ∈ I) :
    ∃ c e g, a ≠ c ∧ a ≠ e ∧ a ≠ g ∧ c ≠ e ∧ c ≠ g ∧ e ≠ g ∧ I = {a,c,e,g} := by
  have hc : #(I.erase a) = 3 := by rw [card_erase_of_mem ha,h]
  obtain ⟨c,e,g,ce,cg,eg,he⟩ := card_eq_three.mp hc
  have hn := notMem_erase a I
  rw [he] at hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨c,e,g,hn.1,hn.2.1,hn.2.2,ce,cg,eg,by rw [← he,insert_erase ha]⟩

/- No quadratic matrix defect multiplied by a fixed matrix can be supported
on just two unordered complementary cuts. J need only contain a crossing pair. -/
set_option maxHeartbeats 1000000 in
/-- If the product of the defect with T is supported on at most two cuts, it vanishes at the specified
cut. -/
theorem twoCuts (V : Fin 8 → R) (T : R) (I J : Finset (Fin 8)) (hi : #I = 4)
    (a b : Fin 8) (ai : a ∈ I) (bi : b ∉ I) (aj : a ∈ J) (bj : b ∈ J)
    (hsupp : ∀ K : Finset (Fin 8), #K = 4 → K ≠ I → K ≠ Iᶜ → K ≠ J → K ≠ Jᶜ →
       defect (∑ i ∈ K, V i)*T = 0) :
    defect (∑ i ∈ I, V i)*T = 0 := by
  obtain ⟨c,e,g,ac,ae,ag,ce,cg,eg,si⟩ := listFour I a hi ai
  have hc : #(Iᶜ) = 4 := by rw [card_compl,hi]; rfl
  obtain ⟨d,f,h,bd,bf,bh,df,dh,fh,sc⟩ := listFour Iᶜ b hc (mem_compl.mpr bi)
  have sep : ∀ x ∈ ({a,c,e,g} : Finset (Fin 8)), ∀ y ∈ ({b,d,f,h} : Finset (Fin 8)), x ≠ y := by
    rw [← si,← sc]
    exact fun x hx y hy he => mem_compl.mp hy (he ▸ hx)
  simp at sep
  have step (x y z : Fin 8) (hx : x = a ∨ x = b) (hy : y = c ∨ y = d)
      (hz : z = e ∨ z = f) (chg : x = b ∨ y = d ∨ z = f) :
      defect (V x + (V y + (V z + V g))) * T = 0 := by
    have xy : x ≠ y := by grind
    have xz : x ≠ z := by grind
    have xg : x ≠ g := by grind
    have yz : y ≠ z := by grind
    have yg : y ≠ g := by grind
    have zg : z ≠ g := by grind
    let K : Finset (Fin 8) := {x,y,z,g}
    have size : #K = 4 := by simp [K,xy,xz,xg,yz,yg,zg]
    have ne : K ≠ I := by
      intro heq
      have xb : b ∉ K := by rw [heq]; exact bi
      have yd : d ∉ K := by rw [heq,si]; simp; grind
      have zf : f ∉ K := by rw [heq,si]; simp; grind
      simp [K] at xb yd zf
      grind
    have nec : K ≠ Iᶜ := by
      intro heq
      have gk : g ∈ K := by simp [K]
      rw [heq] at gk
      exact mem_compl.mp gk (by simp [si])
    have nj : K ≠ J := by
      intro heq
      rw [← heq] at aj bj
      simp [K] at aj bj
      grind
    have njc : K ≠ Jᶜ := by
      intro heq
      have xk : x ∈ K := by simp [K]
      rw [heq] at xk
      exact mem_compl.mp xk (by rcases hx with rfl|rfl <;> assumption)
    simpa [K,xy,xz,xg,yz,yg,zg] using hsupp K size ne nec nj njc
  rw [si]
  simp only [sum_insert (show a ∉ ({c,e,g} : Finset (Fin 8)) by simp [ac,ae,ag]),
    sum_insert (show c ∉ ({e,g} : Finset (Fin 8)) by simp [ce,cg]),
    sum_insert (show e ∉ ({g} : Finset (Fin 8)) by simp [eg]),sum_singleton]
  apply isolate _ (V b - V a) (V d - V c) (V f - V e)
  · convert step b c e (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step a d e (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step a c f (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step b d e (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step b c f (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step a d f (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
  · convert step b d f (by simp) (by simp) (by simp) (by simp) using 1
    congr 2
    abel
/-- If the product is nonzero at I, there must be two further cuts, distinct
from I and from each other, on which it is nonzero. -/
theorem thirdCut (V : Fin 8 → R) (T : R) (I : Finset (Fin 8)) (hi : #I = 4)
    (hn : defect (∑ i ∈ I, V i) * T ≠ 0) :
    ∃ J K : Finset (Fin 8), #J = 4 ∧ #K = 4 ∧ J ≠ I ∧ J ≠ Iᶜ ∧ K ≠ I ∧ K ≠ Iᶜ ∧
      K ≠ J ∧ K ≠ Jᶜ ∧ defect (∑ i ∈ J, V i) * T ≠ 0 ∧ defect (∑ i ∈ K, V i) * T ≠ 0 := by
  have hc : #(Iᶜ) = 4 := by rw [card_compl,hi]; rfl
  have second : ∃ J : Finset (Fin 8), #J = 4 ∧ J ≠ I ∧ J ≠ Iᶜ ∧
      defect (∑ i ∈ J, V i)*T ≠ 0 := by
    by_contra hs
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #I by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(Iᶜ) by omega)
    refine hn (twoCuts V T I {a,b} hi a b ha (mem_compl.mp hb) (by simp) (by simp) ?_)
    intro K hk ki kic _ _
    by_contra nk
    exact hs ⟨K,hk,ki,kic,nk⟩
  obtain ⟨J,hj,ji,jic,nj⟩ := second
  have ha : ∃ a, a ∈ J ∧ a ∈ I := by
    by_contra! h
    exact jic (eq_of_subset_of_card_le (fun a h' => mem_compl.mpr (h a h')) (by omega))
  have hb : ∃ b, b ∈ J ∧ b ∉ I := by
    by_contra! h
    exact ji (eq_of_subset_of_card_le (fun b h' => h b h') (by omega))
  obtain ⟨a,aj,ai⟩ := ha
  obtain ⟨b,bj,bi⟩ := hb
  by_contra h
  refine hn (twoCuts V T I J hi a b ai bi aj bj ?_)
  intro K hk ki kic kj kjc
  by_contra nk
  exact h ⟨J,K,hj,hk,ji,jic,ki,kic,kj,kjc,nj,nk⟩

end swaps

/-! ## Equal cut norms -/

section geometry
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equal norms at the four corners of a parallelogram force perpendicular edge directions. -/
theorem rectangle (s a b c d : E) (t : ℝ)
    (h1 : ‖s + a + c‖ ^ 2 = t) (h2 : ‖s + a + d‖ ^ 2 = t)
    (h3 : ‖s + b + c‖ ^ 2 = t) (h4 : ‖s + b + d‖ ^ 2 = t) :
    ⟪a - b, c - d⟫ = 0 := by
  simp only [norm_add_sq_real, inner_add_left] at h1 h2 h3 h4
  simp only [inner_sub_left, inner_sub_right]
  linarith only [h1,h2,h3,h4]

abbrev Idx := Fin 8

/-- Differences on disjoint index pairs are orthogonal. -/
def DisjointOrthogonal (p : Idx → E) : Prop :=
  ∀ i j k l : Idx, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ⟪p i - p j, p k - p l⟫ = 0

variable [FiniteDimensional ℝ E]

/-- In dimension at most four, at least four indices give zero diagonal pairings against two fixed
anchors. -/
theorem manyZeros (p : Idx → E) (h : DisjointOrthogonal p)
    (dim : Module.finrank ℝ E ≤ 4) (z w : Idx) (hzw : z ≠ w) :
    4 ≤ #{i : Idx | ⟪p i - p z, p i - p w⟫ = 0} := by
  let d (i : Idx) := ⟪p i - p z, p i - p w⟫
  let s := univ.filter fun i => d i ≠ 0
  have good (i : s) : d i ≠ 0 := (mem_filter.mp i.property).2
  have nz (i : s) : i.val ≠ z := by
    intro he
    exact good i (by simp [d, he])
  have nw (i : s) : i.val ≠ w := by
    intro he
    exact good i (by simp [d, he])
  have lin : LinearIndependent ℝ (fun i : s => p i - p z) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hh := congrArg (fun x => ⟪x, p i - p w⟫) hg
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hh
    rw [sum_eq_single i] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (good i)
    · intro j _ hji
      rw [h j z i w (nz j) (fun e => hji (Subtype.ext e)) (nw j)
           (nz i).symm hzw (nw i), mul_zero]
    · simp
  have b : #s ≤ 4 := by simpa using lin.fintype_card_le_finrank.trans dim
  have r := card_filter_add_card_filter_not (s := (univ : Finset Idx)) (fun i => d i = 0)
  change 4 ≤ #{i : Idx | d i = 0}
  change #{i : Idx | d i = 0} + #s = 8 at r
  omega

/-- Among eight points in dimension at most four with orthogonal disjoint differences, four coincide.
-/
theorem fourCoincide (p : Idx → E) [DecidableEq E] (h : DisjointOrthogonal p)
    (dim : Module.finrank ℝ E ≤ 4) :
    ∃ z : Idx, 4 ≤ #{i : Idx | p i = p z} := by
  let d (i : Idx) := ⟪p i - p 0, p i - p 1⟫
  let s := univ.filter fun i => d i = 0
  have b : 4 ≤ #s := manyZeros p h dim 0 1 (by decide)
  have b' : 1 < #((s.erase 0).erase 1) := by
    rw [card_erase_of_mem (by simp [s,d]), card_erase_of_mem (by simp [s,d])]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp b'
  simp only [mem_erase, s, mem_filter, mem_univ, true_and] at hi hj
  obtain ⟨i1,i0,di⟩ := hi
  obtain ⟨j1,j0,dj⟩ := hj
  have ij := h i 0 j 1 i0 ne i1 j0.symm (by decide) j1
  have ji := h j 0 i 1 j0 ne.symm j1 i0.symm (by decide) i1
  have same : p i = p j := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [d, inner_sub_left, inner_sub_right] at di dj ij ji ⊢
    linarith only [di,dj,ij,ji]
  refine ⟨i, ?_⟩
  have a := manyZeros p h dim i j ne
  simpa only [← same, inner_self_eq_zero, sub_eq_zero] using a

omit [FiniteDimensional ℝ E] in
/-- Constant norms of the centered four-sums imply orthogonality of disjoint differences. -/
theorem fromCutNorms (p : Idx → E) (v : E) (t : ℝ)
    (hs : ∀ s : Finset Idx, #s = 4 → ‖v + ∑ i ∈ s, p i‖ ^ 2 = t) :
    DisjointOrthogonal p := by
  intro i j k l ij ik il jk jl kl
  let a : Finset Idx := {i,j,k,l}
  have hc : 2 ≤ #(aᶜ) := by
    rw [card_compl]
    simp [a,ij,ik,il,jk,jl,kl,Idx]
  obtain ⟨s,hsub,hs2⟩ := exists_subset_card_eq hc
  have aux (x y : Idx) (hx : x ∈ a) (hy : y ∈ a) (xy : x ≠ y) :
      ‖v + (∑ q ∈ s, p q) + p x + p y‖ ^ 2 = t := by
    have nx : x ∉ s := fun hh => mem_compl.mp (hsub hh) hx
    have ny : y ∉ s := fun hh => mem_compl.mp (hsub hh) hy
    have nxy : x ∉ insert y s := by simp [nx,xy]
    have H := hs (insert x (insert y s)) (by rw [card_insert_of_notMem nxy,
      card_insert_of_notMem ny, hs2])
    rw [sum_insert nxy, sum_insert ny] at H
    convert H using 3
    abel
  exact rectangle _ _ _ _ _ t (aux i k (by simp [a]) (by simp [a]) ik)
    (aux i l (by simp [a]) (by simp [a]) il)
    (aux j k (by simp [a]) (by simp [a]) jk)
    (aux j l (by simp [a]) (by simp [a]) jl)

omit [FiniteDimensional ℝ E] in
/-- Some linear combination of two finite configurations separates all distinct ordered pairs. -/
theorem separating (p q : Idx → E) :
    ∃ t : ℝ, ∀ i j : Idx, p i + t • q i = p j + t • q j →
      p i = p j ∧ q i = q j := by
  let bad (i j : Idx) := {t : ℝ | p i + t • q i = p j + t • q j ∧ q i ≠ q j}
  have small (i j : Idx) : (bad i j).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    have he : (x - y) • (q i - q j) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      have h1 := hx.1
      have h2 := hy.1
      rw [show x • q i = p j + x • q j - p i from eq_sub_of_add_eq' h1,
          show y • q i = p j + y • q j - p i from eq_sub_of_add_eq' h2]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx.2))
  obtain ⟨t,ht⟩ := (Set.finite_iUnion fun i => Set.finite_iUnion (small i)).exists_notMem
  refine ⟨t, fun i j he => ?_⟩
  have same : q i = q j := by
    by_contra ne
    exact ht (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,he,ne⟩⟩)
  rw [same] at he
  exact ⟨add_right_cancel he,same⟩

/-- Equal cut norms for all linear combinations force four indices to coincide in both configurations.
-/
theorem fourRestrictions (p q : Idx → E) [DecidableEq E] (dim : Module.finrank ℝ E ≤ 4)
    (hs : ∀ t : ℝ, ∃ (v : E) (r : ℝ), ∀ s : Finset Idx, #s = 4 →
      ‖v + ∑ i ∈ s, (p i + t • q i)‖ ^ 2 = r) :
    ∃ z : Idx, 4 ≤ #{i : Idx | p i = p z ∧ q i = q z} := by
  obtain ⟨t,ht⟩ := separating p q
  obtain ⟨v,r,h⟩ := hs t
  obtain ⟨z,hz⟩ := fourCoincide _ (fromCutNorms (fun i => p i + t • q i) v r h) dim
  refine ⟨z, hz.trans (card_le_card ?_)⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,ht i z (mem_filter.mp hi).2⟩

end geometry

/-! ## Sign words -/

/-- Any three sign words distinct up to a global flip are independent.
The coordinates may be the outputs of arbitrary linear functionals. -/
theorem threeSigns {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : Fin 3 → V) (f : Fin 8 → V →ₗ[ℝ] ℝ)
    (sign : ∀ j i, (f j (x i))^2 = 1)
    (both : ∀ i k, i ≠ k → (∃ j, f j (x i) = f j (x k)) ∧
       (∃ j, f j (x i) = -f j (x k))) : LinearIndependent ℝ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have he (j : Fin 8) :
      g 0 * f j (x 0) + g 1 * f j (x 1) + g 2 * f j (x 2) = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using congrArg (f j) hg
  have aux (a b : ℝ) (i k : Fin 3) (j : Fin 8)
      (hh : a * f j (x i) + b * f j (x k) = 0) : a^2 = b^2 := by
    have hsq := congrArg (fun r : ℝ => r^2) (eq_neg_of_add_eq_zero_left hh)
    simpa [mul_pow,sign] using hsq
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := both 0 1 (by decide)
  have plus := aux (g 0 + g 1) (g 2) 1 2 j (by rw [add_mul]; simpa [hj] using he j)
  have minus := aux (g 1 - g 0) (g 2) 1 2 k (by
    have hh := he k
    rw [hk,mul_neg] at hh
    rw [sub_mul]
    linarith)
  obtain ⟨⟨l,hl⟩,⟨m,hm⟩⟩ := both 0 2 (by decide)
  have plus' := aux (g 0 + g 2) (g 1) 2 1 l (by
    have hh := he l
    rw [hl] at hh
    rw [add_mul]
    linarith)
  have minus' := aux (g 2 - g 0) (g 1) 2 1 m (by
    have hh := he m
    rw [hm,mul_neg] at hh
    rw [sub_mul]
    linarith)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := both 1 2 (by decide)
  have plus'' := aux (g 1 + g 2) (g 0) 2 0 u (by
    have hh := he u
    rw [hu] at hh
    rw [add_mul]
    linarith)
  have minus'' := aux (g 2 - g 1) (g 0) 2 0 v (by
    have hh := he v
    rw [hv,mul_neg] at hh
    rw [sub_mul]
    linarith)
  have a : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
  have b : g 1 = 0 := by nlinarith [sq_nonneg (g 1),sq_nonneg (g 2)]
  have c : g 2 = 0 := by nlinarith [sq_nonneg (g 2)]
  intro i
  fin_cases i <;> assumption

/-! ## The normalized eight-element theorem

The rows are `P s = ∑_{i ∈ s} V i` and the columns `Q t`, both on the
4-subsets of `Fin 8`. -/

/-- Complement trace table: `tr(V i Q t) = 1` exactly when `i ∉ t`. -/
def miss (i : Fin 8) (t : Finset (Fin 8)) : ℝ := if i ∈ t then 0 else 1

/-- Trace against a fixed matrix, as a linear functional. -/
def trL (A : Mat) : Mat →ₗ[ℝ] ℝ where
  toFun Z := (A * Z).trace
  map_add' X Y := by rw [Matrix.mul_add, trace_add]
  map_smul' c X := by rw [Matrix.mul_smul, trace_smul]; rfl

/-- Independent row coefficients summing to I, with PSD four-sums and dual PSD columns whose
complementary sums are collinear. -/
structure Normalized (V : Fin 8 → Mat) (Q : Finset (Fin 8) → Mat) : Prop where
  symm : ∀ i, (V i).IsSymm
  total : ∑ i, V i = 1
  indep : LinearIndependent ℝ V
  psdP : ∀ s : Finset (Fin 8), s.card = 4 → (∑ i ∈ s, V i).PosSemidef
  psdQ : ∀ t : Finset (Fin 8), t.card = 4 → (Q t).PosSemidef
  pair : ∀ i (t : Finset (Fin 8)), t.card = 4 → (V i * Q t).trace = miss i t
  line : ∃ (C0 F : Mat) (u : Finset (Fin 8) → ℝ),
    ∀ t : Finset (Fin 8), t.card = 4 → Q t + Q tᶜ = C0 + u t • F

/-- The complement of a four-set in eight elements is a four-set. -/
lemma card_compl8 {t : Finset (Fin 8)} (cutSizeT : t.card = 4) : tᶜ.card = 4 := by
  rw [card_compl, cutSizeT]; rfl

/-- Two sets that are not complementary agree at some coordinate. -/
lemma cut_same {L L' : Finset (Fin 8)} (h : L ≠ L'ᶜ) : ∃ j, (j ∈ L ↔ j ∈ L') := by
  by_contra! hc
  apply h
  ext j
  rw [mem_compl]
  rcases hc j with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-- Distinct sets disagree at some coordinate. -/
lemma cut_diff {L L' : Finset (Fin 8)} (h : L ≠ L') : ∃ j, (j ∈ L ↔ j ∉ L') := by
  by_contra! hc
  apply h
  ext j
  rcases hc j with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-- Half-shifted row matrices have the norm of a reflection on the kernel of the defect. -/
lemma half_norm (P : Mat) (hs : P.IsSymm) (w : Fin 4 → ℝ) (hw : defect P *ᵥ w = 0) :
    ((P - (1/2 : ℝ) • (1 : Mat)) *ᵥ w) ⬝ᵥ ((P - (1/2 : ℝ) • (1 : Mat)) *ᵥ w) = (w ⬝ᵥ w) / 4 := by
  set N := P - (1/2 : ℝ) • (1 : Mat) with hN
  have hNs : Nᵀ = N := by
    rw [hN, transpose_sub, transpose_smul, transpose_one, hs.eq]
  have hsq : N * N = (1/4 : ℝ) • (1 : Mat) - defect P := by
    rw [hN]; unfold defect
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [dotProduct_mulVec, ← mulVec_transpose, hNs, mulVec_mulVec, hsq, sub_mulVec, hw, sub_zero,
    smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
  ring

/-- The squared Euclidean norm is the coordinate dot product with itself. -/
lemma norm_toLp_sq (x : Fin 4 → ℝ) :
    ‖(WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

namespace Normalized

variable {V : Fin 8 → Mat} {Q : Finset (Fin 8) → Mat}

/-- Complementary row sums add to the identity. -/
lemma P_compl (normalized : Normalized V Q) (t : Finset (Fin 8)) :
    ∑ i ∈ tᶜ, V i = 1 - ∑ i ∈ t, V i := by
  rw [← normalized.total, ← sum_add_sum_compl t V]
  abel

/-- A row sum and its identically indexed column have zero trace pairing. -/
lemma trace_self (normalized : Normalized V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    ((∑ i ∈ t, V i) * Q t).trace = 0 := by
  rw [Finset.sum_mul, trace_sum]
  apply sum_eq_zero
  intro i hi
  simp only [normalized.pair i t cutSizeT, miss, hi, ↓reduceIte]

/-- The row defect annihilates the corresponding complementary column sum. -/
lemma defect_C (normalized : Normalized V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    defect (∑ i ∈ t, V i) * (Q t + Q tᶜ) = 0 := by
  have hc := card_compl8 cutSizeT
  exact defect_kills_sum (normalized.psdP t cutSizeT) (by rw [← normalized.P_compl]; exact normalized.psdP _ hc) (normalized.psdQ t cutSizeT)
    (normalized.psdQ _ hc) (normalized.trace_self cutSizeT) (by rw [← normalized.P_compl]; exact normalized.trace_self hc)

/-- Each row coefficient pairs to one with every complementary column sum. -/
lemma trace_C (normalized : Normalized V Q) (i : Fin 8) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    (V i * (Q t + Q tᶜ)).trace = 1 := by
  rw [Matrix.mul_add, trace_add, normalized.pair i t cutSizeT, normalized.pair i _ (card_compl8 cutSizeT)]
  by_cases hi : i ∈ t <;> simp [miss, hi]

/-- Every partial sum of the row coefficients is symmetric. -/
lemma sym_P (normalized : Normalized V Q) (s : Finset (Fin 8)) : (∑ i ∈ s, V i).IsSymm :=
  sym_sum _ _ (fun i _ => normalized.symm i)

/-- The defect of each row sum is symmetric. -/
lemma sym_defect (normalized : Normalized V Q) (s : Finset (Fin 8)) :
    (defect (∑ i ∈ s, V i)).IsSymm := by
  have hs := (normalized.sym_P s).eq
  unfold defect IsSymm
  rw [transpose_sub, transpose_mul, hs]

/-- The column at each four-set is symmetric. -/
lemma sym_Q (normalized : Normalized V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) : (Q t).IsSymm :=
  (normalized.psdQ t cutSizeT).isHermitian.isSymm

/-- Each complementary column sum is positive semidefinite. -/
lemma psd_C (normalized : Normalized V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    (Q t + Q tᶜ).PosSemidef :=
  (normalized.psdQ t cutSizeT).add (normalized.psdQ _ (card_compl8 cutSizeT))

/-- The column factors have no common kernel vector. -/
lemma no_common_kernel (normalized : Normalized V Q) (x : Fin 4 → ℝ)
    (hx : ∀ t : Finset (Fin 8), t.card = 4 → Q t *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hxx : x ⬝ᵥ x ≠ 0 := fun h0 => hne (dotProduct_self_eq_zero.mp h0)
  set Pr : Mat := (1 : Mat) - (x ⬝ᵥ x)⁻¹ • vecMulVec x x with hPr
  have hPs : Prᵀ = Pr := by
    rw [hPr, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec]
  have hPx : Pr *ᵥ x = 0 := by
    rw [hPr, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i
    simp [hxx]
  have hQP (t : Finset (Fin 8)) (ht : t.card = 4) : Q t * Pr = Q t := by
    rw [hPr, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hx t ht]
    simp
  have hPQ (t : Finset (Fin 8)) (ht : t.card = 4) : Pr * Q t = Q t := by
    have e := congrArg transpose (hQP t ht)
    rwa [transpose_mul, hPs, (normalized.sym_Q ht).eq] at e
  let V' : Fin 8 → Mat := fun i => Pr * V i * Pr
  have hV's (i : Fin 8) : (V' i).IsSymm := by
    unfold IsSymm
    simp only [V', transpose_mul, hPs, (normalized.symm i).eq, Matrix.mul_assoc]
  have hV'k (i : Fin 8) : V' i *ᵥ x = 0 := by
    simp only [V', ← mulVec_mulVec, hPx, mulVec_zero]
  have hnl : ¬ LinearIndependent ℝ V' := by
    intro hl
    have := kernel_bound V' hV's x hne hV'k hl
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnl
  have tr (t : Finset (Fin 8)) (ht : t.card = 4) : ∑ i, g i * miss i t = 0 := by
    have e : ((∑ i, g i • V' i) * Q t).trace = 0 := by rw [hg, Matrix.zero_mul, trace_zero]
    rw [Finset.sum_mul, trace_sum] at e
    rw [← e]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← normalized.pair i t ht]
    congr 1
    have e1 : Pr * V i * Pr * Q t = Pr * (V i * Pr * Q t) := by simp only [Matrix.mul_assoc]
    have e2 : V i * Pr * Q t * Pr = V i * Q t := by
      rw [Matrix.mul_assoc (V i * Pr), hQP t ht, Matrix.mul_assoc, hPQ t ht]
    simp only [V']
    rw [e1, trace_mul_comm Pr, e2]
  apply hi0
  refine slice_linear univ 3 (by simp) g ?_ i0 (mem_univ _)
  intro s _ hs
  have e := tr sᶜ (card_compl8 hs)
  rw [← e]
  simp only [miss, mem_compl, mul_ite, mul_zero, mul_one, ite_not]
  rw [sum_ite_mem, univ_inter]

end Normalized

section eightMain

open Normalized

/-- Defects at one extremum of rank at most two are impossible. -/
lemma Normalized.low_rank {V : Fin 8 → Mat} {Q : Finset (Fin 8) → Mat} (normalized : Normalized V Q)
    (Cs Co : Mat) (hpd : (Cs + Co).PosDef)
    (hcls : ∀ t : Finset (Fin 8), t.card = 4 →
      defect (∑ i ∈ t, V i) = 0 ∨ Q t + Q tᶜ = Cs ∨ Q t + Q tᶜ = Co)
    (I : Finset (Fin 8)) (hI : I.card = 4) (hCI : Q I + Q Iᶜ = Cs)
    (hHI : defect (∑ i ∈ I, V i) ≠ 0)
    (k0 k1 : Fin 4 → ℝ) (hk : LinearIndependent ℝ ![k0, k1])
    (h0 : Cs *ᵥ k0 = 0) (h1 : Cs *ᵥ k1 = 0) : False := by
  have hIo : defect (∑ i ∈ I, V i) * Co ≠ 0 := by
    intro hz
    apply hHI
    have e : defect (∑ i ∈ I, V i) * (Cs + Co) = 0 := by
      rw [Matrix.mul_add, ← hCI, normalized.defect_C hI, hz, add_zero]
    exact hpd.isUnit.mul_left_eq_zero.mp e
  obtain ⟨J, K, hJ, hK, JI, JIc, KI, KIc, KJ, KJc, nJ, nK⟩ := thirdCut V Co I hI hIo
  have atS (L : Finset (Fin 8)) (hL : L.card = 4) (hn : defect (∑ i ∈ L, V i) * Co ≠ 0) :
      Q L + Q Lᶜ = Cs := by
    rcases hcls L hL with h0 | h1 | h2
    · exact absurd (by rw [h0, Matrix.zero_mul]) hn
    · exact h1
    · exact absurd (by rw [← h2, normalized.defect_C hL]) hn
  have kills (L : Finset (Fin 8)) (hL : L.card = 4) (hC : Q L + Q Lᶜ = Cs) (k : Fin 4 → ℝ)
      (hk : Cs *ᵥ k = 0) : (Q Lᶜ - Q L) *ᵥ k = 0 := by
    have hc := card_compl8 hL
    rw [← hC] at hk
    have a := sum_kill (normalized.psdQ L hL) (normalized.psdQ _ hc) hk
    rw [add_comm] at hk
    have b := sum_kill (normalized.psdQ _ hc) (normalized.psdQ L hL) hk
    rw [sub_mulVec, a, b, sub_zero]
  have fval (L : Finset (Fin 8)) (hL : L.card = 4) (j : Fin 8) :
      trL (V j) (Q Lᶜ - Q L) = if j ∈ L then 1 else -1 := by
    simp only [trL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_sub, trace_sub, normalized.pair j _ (card_compl8 hL), normalized.pair j L hL]
    by_cases hj : j ∈ L <;> simp [miss, hj]
  have both (L L' : Finset (Fin 8)) (hL : L.card = 4) (hL' : L'.card = 4) (d1 : L ≠ L')
      (d2 : L ≠ L'ᶜ) :
      (∃ j, trL (V j) (Q Lᶜ - Q L) = trL (V j) (Q L'ᶜ - Q L')) ∧
      (∃ j, trL (V j) (Q Lᶜ - Q L) = -trL (V j) (Q L'ᶜ - Q L')) := by
    obtain ⟨j, hj⟩ := cut_same d2
    obtain ⟨j', hj'⟩ := cut_diff d1
    refine ⟨⟨j, ?_⟩, ⟨j', ?_⟩⟩
    · rw [fval L hL, fval L' hL']
      by_cases a : j ∈ L
      · simp [a, hj.mp a]
      · simp [a, (not_congr hj).mp a]
    · rw [fval L hL, fval L' hL']
      by_cases a : j' ∈ L
      · simp [a, hj'.mp a]
      · have : j' ∈ L' := by by_contra c; exact a (hj'.mpr c)
        simp [a, this]
  have trz (L : Finset (Fin 8)) (hL : L.card = 4) : ((Q Lᶜ - Q L) * 1).trace = 0 := by
    rw [Matrix.mul_one, ← Matrix.one_mul (Q Lᶜ - Q L), ← normalized.total, Finset.sum_mul, trace_sum]
    have e (j : Fin 8) : ((V j) * (Q Lᶜ - Q L)).trace = if j ∈ L then 1 else -1 := fval L hL j
    simp only [e]
    rw [Finset.sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg, filter_mem_eq_inter, univ_inter]
    rw [show (univ.filter fun j => j ∉ L) = Lᶜ by ext; simp, card_compl8 hL, hL]
    norm_num
  have CI := hCI
  have CJ := atS J hJ nJ
  have CK := atS K hK nK
  let x : Fin 3 → Mat := ![Q Iᶜ - Q I, Q Jᶜ - Q J, Q Kᶜ - Q K]
  refine plane_lemma k0 k1 hk x ?_ ?_ ?_ ?_ 1 PosDef.one ?_
  · intro j
    fin_cases j <;>
      simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (normalized.sym_Q (card_compl8 hI)).sub (normalized.sym_Q hI)
    · exact (normalized.sym_Q (card_compl8 hJ)).sub (normalized.sym_Q hJ)
    · exact (normalized.sym_Q (card_compl8 hK)).sub (normalized.sym_Q hK)
  · intro j
    fin_cases j
    · exact kills I hI CI k0 h0
    · exact kills J hJ CJ k0 h0
    · exact kills K hK CK k0 h0
  · intro j
    fin_cases j
    · exact kills I hI CI k1 h1
    · exact kills J hJ CJ k1 h1
    · exact kills K hK CK k1 h1
  · apply threeSigns x (fun j => trL (V j))
    · intro j i
      fin_cases i <;>
        simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · rw [fval I hI]; split <;> norm_num
      · rw [fval J hJ]; split <;> norm_num
      · rw [fval K hK]; split <;> norm_num
    · intro i k hik
      have IJ : I ≠ J := fun e => JI e.symm
      have IJc : I ≠ Jᶜ := fun e => JIc (by rw [e, compl_compl])
      have IK : I ≠ K := fun e => KI e.symm
      have IKc : I ≠ Kᶜ := fun e => KIc (by rw [e, compl_compl])
      have JK : J ≠ K := fun e => KJ e.symm
      have JKc : J ≠ Kᶜ := fun e => KJc (by rw [e, compl_compl])
      fin_cases i <;> fin_cases k <;>
        simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
        first
        | exact absurd rfl hik
        | exact both I J hI hJ IJ IJc
        | exact both I K hI hK IK IKc
        | exact both J I hJ hI JI JIc
        | exact both J K hJ hK JK JKc
        | exact both K I hK hI KI KIc
        | exact both K J hK hJ KJ KJc
  · intro j
    fin_cases j
    · exact trz I hI
    · exact trz J hJ
    · exact trz K hK

/-- Normalized data with collinear complementary sums are impossible. -/
theorem Normalized.impossible {V : Fin 8 → Mat} {Q : Finset (Fin 8) → Mat}
    (normalized : Normalized V Q) : False := by
  obtain ⟨C0, F, u, hline⟩ := normalized.line
  let S4 : Finset (Finset (Fin 8)) := univ.filter fun t => t.card = 4
  have mS4 (t : Finset (Fin 8)) : t ∈ S4 ↔ t.card = 4 := by simp [S4]
  have hS4 : S4.Nonempty := ⟨{0,1,2,3}, (mS4 _).mpr (by decide)⟩
  obtain ⟨tm, htm, hmin⟩ := S4.exists_min_image u hS4
  obtain ⟨tM, htM, hmax⟩ := S4.exists_max_image u hS4
  rw [mS4] at htm htM
  set Cm := Q tm + Q tmᶜ with hCm
  set CM := Q tM + Q tMᶜ with hCM
  have psdm : Cm.PosSemidef := normalized.psd_C htm
  have psdM : CM.PosSemidef := normalized.psd_C htM
  -- A common kernel vector of the two extrema is killed by every column factor.
  have kill_all (x : Fin 4 → ℝ) (hm : Cm *ᵥ x = 0) (hM : CM *ᵥ x = 0) (t : Finset (Fin 8))
      (ht : t.card = 4) : (Q t + Q tᶜ) *ᵥ x = 0 := by
    have e1 : C0 *ᵥ x + u tm • (F *ᵥ x) = 0 := by
      rw [← smul_mulVec, ← add_mulVec, ← hline tm htm]; exact hm
    have e2 : C0 *ᵥ x + u tM • (F *ᵥ x) = 0 := by
      rw [← smul_mulVec, ← add_mulVec, ← hline tM htM]; exact hM
    rw [hline t ht, add_mulVec, smul_mulVec]
    have lo := hmin t ((mS4 t).mpr ht)
    have hi := hmax t ((mS4 t).mpr ht)
    by_cases heq : u tm = u tM
    · have : u t = u tm := le_antisymm (heq ▸ hi) lo
      rw [this]; exact e1
    · have hF : F *ᵥ x = 0 := by
        have e3 : (u tM - u tm) • (F *ᵥ x) = 0 := by
          rw [sub_smul]
          have := congrArg₂ (· - ·) e2 e1
          simpa using this
        exact (smul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr (Ne.symm heq))
      rw [hF, smul_zero, add_zero]
      rw [hF, smul_zero, add_zero] at e1
      exact e1
  have Tpd : (Cm + CM).PosDef := by
    apply pd_of_kernel (psdm.add psdM)
    intro x hx
    have hm := sum_kill psdm psdM hx
    rw [add_comm] at hx
    have hM := sum_kill psdM psdm hx
    apply normalized.no_common_kernel x
    intro t ht
    exact sum_kill (normalized.psdQ t ht) (normalized.psdQ _ (card_compl8 ht)) (kill_all x hm hM t ht)
  -- Strictly interior sums are positive definite.
  have interior (t : Finset (Fin 8)) (ht : t.card = 4) (h1 : u tm < u t) (h2 : u t < u tM) :
      (Q t + Q tᶜ).PosDef := by
    apply pd_of_kernel (normalized.psd_C ht)
    intro x hx
    have q (s : Finset (Fin 8)) (hs : s.card = 4) :
        x ⬝ᵥ (Q s + Q sᶜ) *ᵥ x = x ⬝ᵥ C0 *ᵥ x + u s * (x ⬝ᵥ F *ᵥ x) := by
      rw [hline s hs, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have qt := q t ht
    rw [hx, dotProduct_zero] at qt
    have qm := q tm htm
    have qM := q tM htM
    have nm := quad_nonneg psdm x
    have nM := quad_nonneg psdM x
    rw [← hCm] at qm
    rw [← hCM] at qM
    set α := x ⬝ᵥ C0 *ᵥ x
    set β := x ⬝ᵥ F *ᵥ x
    have key : (u tM - u t) * (x ⬝ᵥ Cm *ᵥ x) + (u t - u tm) * (x ⬝ᵥ CM *ᵥ x) = 0 := by
      rw [qm, qM]; linear_combination (u tm - u tM) * qt
    have a1 : 0 ≤ (u tM - u t) * (x ⬝ᵥ Cm *ᵥ x) := mul_nonneg (by linarith) nm
    have a2 : 0 ≤ (u t - u tm) * (x ⬝ᵥ CM *ᵥ x) := mul_nonneg (by linarith) nM
    have z1 : (u tM - u t) * (x ⬝ᵥ Cm *ᵥ x) = 0 := by linarith
    have z2 : (u t - u tm) * (x ⬝ᵥ CM *ᵥ x) = 0 := by linarith
    have hm := quad_zero psdm ((mul_eq_zero.mp z1).resolve_left (by linarith))
    have hM := quad_zero psdM ((mul_eq_zero.mp z2).resolve_left (by linarith))
    apply pd_kernel Tpd
    rw [add_mulVec, hm, hM, add_zero]
  -- Classification of defects.
  have hcls (t : Finset (Fin 8)) (ht : t.card = 4) :
      defect (∑ i ∈ t, V i) = 0 ∨ Q t + Q tᶜ = Cm ∨ Q t + Q tᶜ = CM := by
    by_cases e1 : u t = u tm
    · right; left; rw [hline t ht, hCm, hline tm htm, e1]
    by_cases e2 : u t = u tM
    · right; right; rw [hline t ht, hCM, hline tM htM, e2]
    left
    have lo := lt_of_le_of_ne (hmin t ((mS4 t).mpr ht)) (Ne.symm e1)
    have hi := lt_of_le_of_ne (hmax t ((mS4 t).mpr ht)) e2
    exact (interior t ht lo hi).isUnit.mul_left_eq_zero.mp (normalized.defect_C ht)
  have hcls' (t : Finset (Fin 8)) (ht : t.card = 4) :
      defect (∑ i ∈ t, V i) = 0 ∨ Q t + Q tᶜ = CM ∨ Q t + Q tᶜ = Cm := by
    rcases hcls t ht with a | b | c
    · exact Or.inl a
    · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl c)
  -- At each extremum, the defects vanish on the orthogonal complement of a line.
  have lineOf (Cs Co : Mat) (hpd : (Cs + Co).PosDef)
      (hc : ∀ t : Finset (Fin 8), t.card = 4 →
        defect (∑ i ∈ t, V i) = 0 ∨ Q t + Q tᶜ = Cs ∨ Q t + Q tᶜ = Co) :
      ∃ a : Fin 4 → ℝ, ∀ t : Finset (Fin 8), t.card = 4 → Q t + Q tᶜ = Cs →
        ∀ w, a ⬝ᵥ w = 0 → defect (∑ i ∈ t, V i) *ᵥ w = 0 := by
    by_cases hex : ∃ I : Finset (Fin 8), I.card = 4 ∧ Q I + Q Iᶜ = Cs ∧
        defect (∑ i ∈ I, V i) ≠ 0
    · obtain ⟨I, hI, hCI, hHI⟩ := hex
      rcases ker_dichotomy Cs with ⟨a, ha⟩ | ⟨k0, k1, hk, h0, h1⟩
      · refine ⟨a, fun t ht hCt w hw => ?_⟩
        set Hm := defect (∑ i ∈ t, V i)
        have hHs : Hmᵀ = Hm := (normalized.sym_defect t).eq
        have hCH : Cs * Hm = 0 := by
          have e := congrArg transpose (normalized.defect_C ht)
          rw [transpose_mul, transpose_zero, hHs, (normalized.psd_C ht).isHermitian.isSymm.eq, hCt] at e
          exact e
        set z := Hm *ᵥ w
        have hz : z ⬝ᵥ z = 0 := by
          obtain ⟨c, hc⟩ := ha (Hm *ᵥ z) (by rw [mulVec_mulVec, hCH, zero_mulVec])
          calc z ⬝ᵥ z = w ⬝ᵥ (Hm *ᵥ z) := by
                rw [dotProduct_mulVec, ← mulVec_transpose, hHs, dotProduct_comm]
            _ = 0 := by rw [hc, dotProduct_smul, dotProduct_comm, hw, smul_zero]
        exact dotProduct_self_eq_zero.mp hz
      · exact absurd (normalized.low_rank Cs Co hpd hc I hI hCI hHI k0 k1 hk h0 h1) id
    · refine ⟨0, fun t ht hCt w _ => ?_⟩
      simp only [not_exists, not_and, not_not] at hex
      rw [hex t ht hCt, zero_mulVec]
  obtain ⟨a, ha⟩ := lineOf Cm CM Tpd hcls
  obtain ⟨b, hb⟩ := lineOf CM Cm (by rw [add_comm]; exact Tpd) hcls'
  have Hw (t : Finset (Fin 8)) (ht : t.card = 4) (w : Fin 4 → ℝ) (hwa : a ⬝ᵥ w = 0)
      (hwb : b ⬝ᵥ w = 0) : defect (∑ i ∈ t, V i) *ᵥ w = 0 := by
    rcases hcls t ht with z | e | e
    · rw [z, zero_mulVec]
    · exact ha t ht e w hwa
    · exact hb t ht e w hwb
  -- The plane W and the equal-norm configuration.
  obtain ⟨w0, w1, hw, a0, b0, a1, b1⟩ := two_perp a b
  let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  let p : Fin 8 → EuclideanSpace ℝ (Fin 4) := fun i => e (V i *ᵥ w0)
  let q : Fin 8 → EuclideanSpace ℝ (Fin 4) := fun i => e (V i *ᵥ w1)
  have hs (s : ℝ) : ∃ (v : EuclideanSpace ℝ (Fin 4)) (r : ℝ), ∀ I : Finset (Fin 8),
      I.card = 4 → ‖v + ∑ i ∈ I, (p i + s • q i)‖ ^ 2 = r := by
    refine ⟨e (-(1/2 : ℝ) • (w0 + s • w1)), ((w0 + s • w1) ⬝ᵥ (w0 + s • w1)) / 4,
      fun I hI => ?_⟩
    have hW : defect (∑ i ∈ I, V i) *ᵥ (w0 + s • w1) = 0 := by
      apply Hw I hI
      · rw [dotProduct_add, dotProduct_smul, a0, a1, smul_zero, add_zero]
      · rw [dotProduct_add, dotProduct_smul, b0, b1, smul_zero, add_zero]
    have hv : e (-(1/2 : ℝ) • (w0 + s • w1)) + ∑ i ∈ I, (p i + s • q i) =
        e (((∑ i ∈ I, V i) - (1/2 : ℝ) • (1 : Mat)) *ᵥ (w0 + s • w1)) := by
      simp only [p, q, ← map_smul, ← map_add, ← map_sum]
      congr 1
      rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
      simp only [mulVec_add, mulVec_smul, sum_add_distrib, ← Finset.smul_sum]
      module
    rw [hv, norm_toLp_sq, half_norm _ (normalized.sym_P I) _ hW]
  obtain ⟨z, hz⟩ := fourRestrictions p q (by simp) hs
  have hinj : Function.Injective e := e.injective
  set sz := univ.filter fun i : Fin 8 => p i = p z ∧ q i = q z
  have zmem : z ∈ sz := by simp [sz]
  have h3 : 2 < (sz.erase z).card := by rw [card_erase_of_mem zmem]; omega
  obtain ⟨i1, i2, i3, m1, m2, m3, d12, d13, d23⟩ := two_lt_card_iff.mp h3
  have get (i : Fin 8) (hi : i ∈ sz.erase z) :
      i ≠ z ∧ (V i - V z) *ᵥ w0 = 0 ∧ (V i - V z) *ᵥ w1 = 0 := by
    rw [mem_erase] at hi
    obtain ⟨hne, hm⟩ := hi
    simp only [sz, mem_filter, mem_univ, true_and, p, q] at hm
    exact ⟨hne, by rw [sub_mulVec, hinj hm.1, sub_self], by rw [sub_mulVec, hinj hm.2, sub_self]⟩
  obtain ⟨n1, k10, k11⟩ := get i1 m1
  obtain ⟨n2, k20, k21⟩ := get i2 m2
  obtain ⟨n3, k30, k31⟩ := get i3 m3
  -- Three independent differences killing `W`.
  refine plane_lemma w0 w1 hw ![V i1 - V z, V i2 - V z, V i3 - V z] ?_ ?_ ?_
    (diff_indep V normalized.indep i1 i2 i3 z d12 d13 d23 n1 n2 n3) (Cm + CM) Tpd ?_
  · intro j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      exact (normalized.symm _).sub (normalized.symm z)
  · intro j
    fin_cases j
    · exact k10
    · exact k20
    · exact k30
  · intro j
    fin_cases j
    · exact k11
    · exact k21
    · exact k31
  · have two (j : Fin 8) : (V j * (Cm + CM)).trace = 2 := by
      show (V j * (Q tm + Q tmᶜ + (Q tM + Q tMᶜ))).trace = 2
      rw [Matrix.mul_add (V j) (Q tm + Q tmᶜ), trace_add, normalized.trace_C j htm, normalized.trace_C j htM]
      norm_num
    have tz (i : Fin 8) : ((V i - V z) * (Cm + CM)).trace = 0 := by
      rw [Matrix.sub_mul, trace_sub, two, two, sub_self]
    intro j
    fin_cases j
    · exact tz i1
    · exact tz i2
    · exact tz i3

end eightMain

/-! ## Reduction from order nine

Complementing the columns turns a size-four factorization of `M⁽⁹⁾` into two PSD families on the
4-subsets of `Fin 9` with `tr(a s * b t) = #(s \ t)`. -/

/-- Complement table on `Fin 9`. -/
def miss9 (i : Fin 9) (t : Finset (Fin 9)) : ℝ := if i ∈ t then 0 else 1

/-- Summing the missing-element indicators over s counts the elements of s outside t. -/
lemma miss9_sum (s t : Finset (Fin 9)) : ∑ i ∈ s, miss9 i t = ((s ∩ tᶜ).card : ℝ) := by
  have e (i : Fin 9) : miss9 i t = if i ∈ tᶜ then 1 else 0 := by
    by_cases hi : i ∈ t <;> simp [miss9, hi]
  rw [sum_congr rfl (fun i _ => e i), sum_boole, filter_mem_eq_inter]

/-- On the four-set slice the size of the set difference is symmetric in its two arguments. -/
lemma miss9_swap (s t : Finset (Fin 9)) (cutSize : s.card = 4) (cutSizeT : t.card = 4) :
    ∑ i ∈ s, miss9 i t = ∑ i ∈ t, miss9 i s := by
  rw [miss9_sum, miss9_sum]
  have e1 := card_sdiff_add_card_inter s t
  have e2 := card_sdiff_add_card_inter t s
  rw [sdiff_eq_inter_compl] at e1 e2
  rw [inter_comm t s] at e2
  exact_mod_cast (show (s ∩ tᶜ).card = (t ∩ sᶜ).card by omega)

/-- Sums over a slice complement, written with the complement table. -/
lemma sum_miss9_compl (g : Fin 9 → ℝ) (u : Finset (Fin 9)) :
    ∑ j, g j * miss9 j uᶜ = ∑ j ∈ u, g j := by
  simp only [miss9, mem_compl, mul_ite, mul_zero, mul_one, ite_not]
  rw [sum_ite_mem, univ_inter]

/-- The complement of a five-set in nine elements has size four. -/
lemma card_compl9 {u : Finset (Fin 9)} (hu : u.card = 5) : uᶜ.card = 4 := by
  rw [card_compl, hu]; rfl

/-- The complemented order-nine factorization, on the 4-subsets of `Fin 9` on both sides. -/
structure Sym9 (a b : Finset (Fin 9) → Mat) : Prop where
  psdA : ∀ s : Finset (Fin 9), s.card = 4 → (a s).PosSemidef
  psdB : ∀ t : Finset (Fin 9), t.card = 4 → (b t).PosSemidef
  entry : ∀ s t : Finset (Fin 9), s.card = 4 → t.card = 4 →
    (a s * b t).trace = ∑ i ∈ s, miss9 i t

namespace Sym9

variable {a b : Finset (Fin 9) → Mat}

/-- Interchanging the factors preserves the complemented trace table. -/
lemma flip (pairing : Sym9 a b) : Sym9 b a :=
  ⟨pairing.psdB, pairing.psdA, fun s t hs ht => by
    rw [trace_mul_comm, pairing.entry t s ht hs, miss9_swap t s ht hs]⟩

/-- A difference of rows realizes the difference of two missing-element indicators. -/
lemma difference (pairing : Sym9 a b) (i j : Fin 9) :
    ∃ D : Mat, D.IsSymm ∧
      (∀ t : Finset (Fin 9), t.card = 4 → (D * b t).trace = miss9 i t - miss9 j t) ∧
      ∀ Z : Mat, (∀ s : Finset (Fin 9), s.card = 4 → (Z * a s).trace = 0) →
        (Z * D).trace = 0 := by
  obtain ⟨r, _, hc, hi, hj⟩ := room univ i j 3 (by simp)
  have h₁ : (insert i r).card = 4 := by rw [card_insert_of_notMem hi, hc]
  have h₂ : (insert j r).card = 4 := by rw [card_insert_of_notMem hj, hc]
  refine ⟨a (insert i r) - a (insert j r),
    (pairing.psdA _ h₁).isHermitian.isSymm.sub (pairing.psdA _ h₂).isHermitian.isSymm, ?_, ?_⟩
  · intro t ht
    rw [Matrix.sub_mul, trace_sub, pairing.entry _ t h₁ ht, pairing.entry _ t h₂ ht, sum_insert hi,
      sum_insert hj]
    ring
  · intro Z hZ
    rw [Matrix.mul_sub, trace_sub, hZ _ h₁, hZ _ h₂, sub_zero]

/-- Dual coordinates from row differences. -/
lemma coords (pairing : Sym9 a b) : ∃ X : Fin 9 → Mat, (∀ i, (X i).IsSymm) ∧
    (∀ i (t : Finset (Fin 9)), t.card = 4 → (X i * b t).trace = miss9 i t) ∧
    (∀ Z : Mat, (∀ s : Finset (Fin 9), s.card = 4 → (Z * a s).trace = 0) →
      ∀ i, (Z * X i).trace = 0) := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show 4 ≤ (univ : Finset (Fin 9)).card by simp)
  choose D hd hp hz using pairing.difference
  refine ⟨fun i => (1/4 : ℝ) • (a s + ∑ j ∈ s, D i j), ?_, ?_, ?_⟩
  · exact fun i => ((pairing.psdA s hs).isHermitian.isSymm.add
      (sym_sum s (D i) (fun j _ => hd i j))).smul _
  · intro i t ht
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.add_mul, trace_add, pairing.entry s t hs ht,
      Finset.sum_mul, trace_sum]
    simp only [hp _ _ t ht, sum_sub_distrib, sum_const, hs, nsmul_eq_mul]
    push_cast
    ring
  · intro Z hZ i
    rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, hZ s hs, Matrix.mul_sum, trace_sum]
    simp only [hz _ _ Z hZ, sum_const_zero, add_zero, smul_zero]

/-- **Affine side.** One of the two families is affine in independent coefficients. Otherwise eleven independent symmetric matrices appear. -/
lemma affine_side (pairing : Sym9 a b) :
    (∃ X : Fin 9 → Mat, (∀ i, (X i).IsSymm) ∧
      (∀ i (t : Finset (Fin 9)), t.card = 4 → (X i * b t).trace = miss9 i t) ∧
      ∀ s : Finset (Fin 9), s.card = 4 → a s = ∑ i ∈ s, X i) ∨
    (∃ Y : Fin 9 → Mat, (∀ i, (Y i).IsSymm) ∧
      (∀ i (s : Finset (Fin 9)), s.card = 4 → (Y i * a s).trace = miss9 i s) ∧
      ∀ t : Finset (Fin 9), t.card = 4 → b t = ∑ i ∈ t, Y i) := by
  obtain ⟨X, hXs, hXb, hXz⟩ := pairing.coords
  obtain ⟨Y, hYs, hYa, hYz⟩ := pairing.flip.coords
  by_cases hA : ∀ s : Finset (Fin 9), s.card = 4 → a s = ∑ i ∈ s, X i
  · exact Or.inl ⟨X, hXs, hXb, hA⟩
  by_cases hB : ∀ t : Finset (Fin 9), t.card = 4 → b t = ∑ i ∈ t, Y i
  · exact Or.inr ⟨Y, hYs, hYa, hB⟩
  exfalso
  simp only [not_forall] at hA hB
  obtain ⟨s, hs, hne⟩ := hA
  obtain ⟨t, ht, hne'⟩ := hB
  set Z := a s - ∑ i ∈ s, X i with hZdef
  set W := b t - ∑ j ∈ t, Y j with hWdef
  have hZ0 : Z ≠ 0 := sub_ne_zero.mpr hne
  have hW0 : W ≠ 0 := sub_ne_zero.mpr hne'
  have hZs : Z.IsSymm := (pairing.psdA s hs).isHermitian.isSymm.sub (sym_sum _ _ (fun i _ => hXs i))
  have hWs : W.IsSymm := (pairing.psdB t ht).isHermitian.isSymm.sub (sym_sum _ _ (fun i _ => hYs i))
  have hZb (t' : Finset (Fin 9)) (ht' : t'.card = 4) : (Z * b t').trace = 0 := by
    rw [hZdef, Matrix.sub_mul, trace_sub, pairing.entry s t' hs ht', Finset.sum_mul, trace_sum]
    simp only [hXb _ t' ht', sub_self]
  have hZY (j : Fin 9) : (Z * Y j).trace = 0 := hYz Z hZb j
  have hZW : (Z * W).trace = 0 := by
    rw [hWdef, Matrix.mul_sub, trace_sub, hZb t ht, Matrix.mul_sum, trace_sum]
    simp only [hZY, sum_const_zero, sub_zero]
  have haW (s' : Finset (Fin 9)) (hs' : s'.card = 4) : (a s' * W).trace = 0 := by
    rw [hWdef, Matrix.mul_sub, trace_sub, pairing.entry s' t hs' ht, Matrix.mul_sum, trace_sum]
    have e (j : Fin 9) : (a s' * Y j).trace = miss9 j s' := by
      rw [trace_mul_comm, hYa j s' hs']
    simp only [e]
    rw [miss9_swap s' t hs' ht, sub_self]
  let F : Option (Option (Fin 9)) → Mat := fun o => match o with
    | none => Z
    | some none => W
    | some (some j) => Y j
  have hFs : ∀ o, (F o).IsSymm := by
    rintro (_ | _ | j)
    · exact hZs
    · exact hWs
    · exact hYs j
  have hFl : LinearIndependent ℝ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    simp only [Fintype.sum_option, F] at hg
    have e1 := congrArg (fun M => (Z * M).trace) hg
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, trace_add, trace_smul, trace_sum,
      hZW, hZY, smul_eq_mul, mul_zero, sum_const_zero, add_zero,
      trace_zero] at e1
    have hn : g none = 0 :=
      (mul_eq_zero.mp e1).resolve_right (fun h0 => hZ0 (sq_trace_zero hZs h0))
    rw [hn, zero_smul, zero_add] at hg
    have e2 (s' : Finset (Fin 9)) (hs' : s'.card = 4) :
        ∑ j, g (some (some j)) * miss9 j s' = 0 := by
      have := congrArg (fun M => (a s' * M).trace) hg
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, trace_add, trace_smul,
        trace_sum, haW s' hs', smul_eq_mul, mul_zero, zero_add,
        trace_zero] at this
      rw [← this]
      apply sum_congr rfl
      intro j _
      rw [trace_mul_comm, hYa j s' hs']
    have hc (j : Fin 9) : g (some (some j)) = 0 := by
      refine slice_linear univ 4 (by simp) (fun j => g (some (some j))) ?_ j (mem_univ _)
      intro u _ hu
      rw [← sum_miss9_compl, e2 uᶜ (card_compl9 hu)]
    simp only [hc, zero_smul, sum_const_zero, add_zero] at hg
    have hw : g (some none) = 0 := (smul_eq_zero.mp hg).resolve_right hW0
    rintro (_ | _ | j)
    · exact hn
    · exact hw
    · exact hc j
  have := sym_bound F hFs hFl
  simp at this

end Sym9

/-- The kernel of the nine trace functionals is at most a line. -/
lemma ker_line {ι : Type*} (X : Fin 9 → Mat) (hXs : ∀ i, (X i).IsSymm)
    (hXl : LinearIndependent ℝ X) (D : ι → Mat) (hDs : ∀ k, (D k).IsSymm)
    (hD : ∀ k i, (X i * D k).trace = 0) : ∃ F : Mat, ∀ k, ∃ u : ℝ, D k = u • F := by
  by_cases hz : ∀ k, D k = 0
  · exact ⟨0, fun k => ⟨0, by rw [hz k, smul_zero]⟩⟩
  simp only [not_forall] at hz
  obtain ⟨k1, hk1⟩ := hz
  refine ⟨D k1, fun k => ?_⟩
  by_contra hno
  simp only [not_exists] at hno
  have hpair : LinearIndependent ℝ ![D k1, D k] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hk1, rfl⟩
    · exfalso
      apply hno (-s / t)
      have e : t • D k = -(s • D k1) := eq_neg_of_add_eq_zero_right hst
      have e2 := congrArg (fun w => t⁻¹ • w) e
      simp only [smul_smul, inv_mul_cancel₀ ht, one_smul, smul_neg] at e2
      rw [e2, neg_div, neg_smul, div_eq_inv_mul]
  let G : Option (Option (Fin 9)) → Mat := fun o => match o with
    | none => D k1
    | some none => D k
    | some (some i) => X i
  have hGs : ∀ o, (G o).IsSymm := by
    rintro (_ | _ | i)
    · exact hDs k1
    · exact hDs k
    · exact hXs i
  have hGl : LinearIndependent ℝ G := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    simp only [Fintype.sum_option, G] at hg
    set Y := g none • D k1 + g (some none) • D k with hYdef
    have hY : -∑ i, g (some (some i)) • X i = Y := by
      rw [hYdef]
      rw [← add_assoc] at hg
      exact (eq_neg_of_add_eq_zero_left hg).symm
    have hXY (i : Fin 9) : (X i * Y).trace = 0 := by
      rw [hYdef, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul,
        trace_smul, hD, hD, smul_zero, smul_zero, add_zero]
    have htr : (Y * Y).trace = 0 := by
      calc (Y * Y).trace = (Y * -∑ i, g (some (some i)) • X i).trace := by rw [hY]
        _ = 0 := by
          simp only [Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul, trace_neg, trace_sum,
            trace_smul, trace_mul_comm Y, hXY, smul_zero, sum_const_zero, neg_zero]
    have hY0 : Y = 0 := sq_trace_zero (((hDs k1).smul _).add ((hDs k).smul _)) htr
    obtain ⟨g0, g1⟩ := LinearIndependent.pair_iff.mp hpair _ _ hY0
    rw [← add_assoc, ← hYdef, hY0, zero_add] at hg
    have hc := Fintype.linearIndependent_iff.mp hXl _ hg
    rintro (_ | _ | i)
    · exact g0
    · exact g1
    · exact hc i
  have := sym_bound G hGs hGl
  simp at this

/-! ### Restriction to `Fin 8` and normalization -/

/-- Subsets of `Fin 8` inside `Fin 9`, avoiding the last element. -/
def up (s : Finset (Fin 8)) : Finset (Fin 9) := s.map Fin.castSuccEmb

/-- The embedding into nine elements preserves cardinality. -/
lemma up_card (s : Finset (Fin 8)) : (up s).card = s.card := card_map _

/-- Membership of an old element is unchanged by the embedding. -/
lemma mem_up (i : Fin 8) (s : Finset (Fin 8)) : Fin.castSucc i ∈ up s ↔ i ∈ s := by
  simp [up]

/-- The ninth element lies outside every embedded set. -/
lemma last_up (s : Finset (Fin 8)) : Fin.last 8 ∉ up s := by
  intro h
  obtain ⟨x, _, hx⟩ := mem_map.mp h
  exact Fin.castSucc_ne_last x hx

/-- Sums over embedded sets can be evaluated on the original indices. -/
lemma sum_up (f : Fin 9 → Mat) (s : Finset (Fin 8)) :
    ∑ i ∈ up s, f i = ∑ i ∈ s, f (Fin.castSucc i) := by
  simp [up, sum_map]

/-- The missing-element indicator restricts to its eight-element analogue. -/
lemma miss9_up (i : Fin 8) (t : Finset (Fin 8)) : miss9 (Fin.castSucc i) (up t) = miss i t := by
  simp [miss9, miss, mem_up]

/-- The missing-element indicator of the ninth element is always one on embedded sets. -/
lemma miss9_last (t : Finset (Fin 8)) : miss9 (Fin.last 8) (up t) = 1 := by
  simp only [miss9, last_up t, ↓reduceIte]

/-- **One affine side is impossible**. -/
theorem affine_impossible (a b : Finset (Fin 9) → Mat) (X : Fin 9 → Mat)
    (psdA : ∀ s : Finset (Fin 9), s.card = 4 → (a s).PosSemidef)
    (psdB : ∀ t : Finset (Fin 9), t.card = 4 → (b t).PosSemidef)
    (hXs : ∀ i, (X i).IsSymm)
    (hXb : ∀ i (t : Finset (Fin 9)), t.card = 4 → (X i * b t).trace = miss9 i t)
    (haX : ∀ s : Finset (Fin 9), s.card = 4 → a s = ∑ i ∈ s, X i) : False := by
  -- The nine coefficients are independent.
  have hXl : LinearIndependent ℝ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have e (t : Finset (Fin 9)) (ht : t.card = 4) : ∑ i, g i * miss9 i t = 0 := by
      have := congrArg (fun M => (M * b t).trace) hg
      simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hXb _ t ht, smul_eq_mul,
        Matrix.zero_mul, trace_zero] at this
      exact this
    intro i
    refine slice_linear univ 4 (by simp) g ?_ i (mem_univ _)
    intro u _ hu
    rw [← sum_miss9_compl, e uᶜ (card_compl9 hu)]
  let Xr : Fin 8 → Mat := fun i => X (Fin.castSucc i)
  have hXrl : LinearIndependent ℝ Xr := hXl.comp _ (Fin.castSucc_injective 8)
  have hupc (s : Finset (Fin 8)) (hs : s.card = 4) : (up s).card = 4 := by rw [up_card, hs]
  have aup (s : Finset (Fin 8)) (hs : s.card = 4) : a (up s) = ∑ i ∈ s, Xr i := by
    rw [haX _ (hupc s hs), sum_up]
  set S := ∑ i, Xr i with hSdef
  have split (s : Finset (Fin 8)) (hs : s.card = 4) : S = a (up s) + a (up sᶜ) := by
    rw [aup s hs, aup sᶜ (card_compl8 hs), sum_add_sum_compl]
  obtain ⟨s0, hs0⟩ : ∃ s : Finset (Fin 8), s.card = 4 := ⟨{0,1,2,3}, by decide⟩
  have hSpsd : S.PosSemidef := by
    rw [split s0 hs0]
    exact (psdA _ (hupc s0 hs0)).add (psdA _ (hupc _ (card_compl8 hs0)))
  -- The total of the retained coefficients is positive definite.
  have hSpd : S.PosDef := by
    apply pd_of_kernel hSpsd
    intro v hv
    by_contra hne
    have hk (s : Finset (Fin 8)) (hs : s.card = 4) : a (up s) *ᵥ v = 0 := by
      rw [split s hs] at hv
      exact sum_kill (psdA _ (hupc s hs)) (psdA _ (hupc _ (card_compl8 hs))) hv
    have hx (i : Fin 8) : Xr i *ᵥ v = 0 := by
      refine slice_linear univ 3 (by simp) (fun i => Xr i *ᵥ v) ?_ i (mem_univ _)
      intro s _ hs
      rw [← sum_mulVec, ← aup s hs, hk s hs]
    have := kernel_bound Xr (fun i => hXs _) v hne hx hXrl
    simp at this
  -- Factor `S = R0ᵀ R0` with `R0` invertible.
  obtain ⟨R0, hR0⟩ : ∃ R0 : Mat, S = R0ᵀ * R0 := by
    open scoped MatrixOrder in
    obtain ⟨R0, hR0⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hSpsd.nonneg
    exact ⟨R0, by rw [hR0, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩
  have hdet : IsUnit R0.det := by
    have hu := hSpd.isUnit
    rw [hR0, Matrix.isUnit_iff_isUnit_det, det_mul, det_transpose] at hu
    exact isUnit_of_mul_isUnit_right hu
  set L := R0⁻¹ with hLdef
  have hRL : R0 * L = 1 := mul_nonsing_inv R0 hdet
  have hLR : L * R0 = 1 := nonsing_inv_mul R0 hdet
  have hLtRt : Lᵀ * R0ᵀ = 1 := by rw [← transpose_mul, hRL, transpose_one]
  have hRtLt : R0ᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLR, transpose_one]
  -- Complementary column sums lie on a line (the nine trace coordinates are constant).
  let Cb : Finset (Fin 8) → Mat := fun t => b (up t) + b (up tᶜ)
  have hCbval (t : Finset (Fin 8)) (ht : t.card = 4) (i : Fin 9) :
      (X i * Cb t).trace = if i = Fin.last 8 then 2 else 1 := by
    simp only [Cb]
    rw [Matrix.mul_add, trace_add, hXb i _ (hupc t ht), hXb i _ (hupc _ (card_compl8 ht))]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hl : Fin.castSucc j ≠ Fin.last 8 := Fin.castSucc_ne_last j
      rw [miss9_up, miss9_up]
      simp only [hl, ↓reduceIte]
      by_cases hj : j ∈ t <;> simp [miss, hj]
    · rw [miss9_last, miss9_last]
      norm_num
  have hCbs (t : Finset (Fin 8)) (ht : t.card = 4) : (Cb t).IsSymm :=
    (psdB _ (hupc t ht)).isHermitian.isSymm.add
      (psdB _ (hupc _ (card_compl8 ht))).isHermitian.isSymm
  obtain ⟨F, hF⟩ := ker_line X hXs hXl
    (fun t : {t : Finset (Fin 8) // t.card = 4} => Cb t.1 - Cb s0)
    (fun k => (hCbs k.1 k.2).sub (hCbs s0 hs0))
    (fun k i => by rw [Matrix.mul_sub, trace_sub, hCbval _ k.2, hCbval _ hs0, sub_self])
  choose u hu using hF
  -- The normalized data.
  let V : Fin 8 → Mat := fun i => Lᵀ * Xr i * L
  let Q : Finset (Fin 8) → Mat := fun t => R0 * b (up t) * R0ᵀ
  have back (Y : Mat) : R0ᵀ * (Lᵀ * Y * L) * R0 = Y := by
    calc R0ᵀ * (Lᵀ * Y * L) * R0 = (R0ᵀ * Lᵀ) * Y * (L * R0) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hRtLt, hLR, Matrix.one_mul, Matrix.mul_one]
  have hN : Normalized V Q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold IsSymm
      simp only [V, Xr, transpose_mul, transpose_transpose, (hXs _).eq, Matrix.mul_assoc]
    · calc ∑ i, V i = Lᵀ * S * L := by
            simp only [V, hSdef, Finset.mul_sum, Finset.sum_mul]
        _ = (Lᵀ * R0ᵀ) * (R0 * L) := by rw [hR0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLtRt, hRL, Matrix.one_mul]
    · apply Fintype.linearIndependent_iff.mpr
      intro g hg
      apply Fintype.linearIndependent_iff.mp hXrl g
      have e := congrArg (fun Y => R0ᵀ * Y * R0) hg
      simp only [V, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back,
        Matrix.mul_zero, Matrix.zero_mul] at e
      exact e
    · intro s hs
      have e : ∑ i ∈ s, V i = Lᴴ * a (up s) * L := by
        rw [aup s hs, conjTranspose_eq_transpose_of_trivial]
        simp only [V, Finset.mul_sum, Finset.sum_mul]
      rw [e]
      exact (psdA _ (hupc s hs)).conjTranspose_mul_mul_same L
    · intro t ht
      have e : Q t = R0 * b (up t) * R0ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial]
      rw [e]
      exact (psdB _ (hupc t ht)).mul_mul_conjTranspose_same R0
    · intro i t ht
      have e : V i * Q t = Lᵀ * (Xr i * b (up t) * R0ᵀ) := by
        simp only [V, Q, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc L R0, hLR, Matrix.one_mul]
      rw [e, trace_mul_comm, Matrix.mul_assoc (Xr i * b (up t)), hRtLt, Matrix.mul_one,
        hXb _ _ (hupc t ht), miss9_up]
    · refine ⟨R0 * Cb s0 * R0ᵀ, R0 * F * R0ᵀ,
        fun t => if ht : t.card = 4 then u ⟨t, ht⟩ else 0, fun t ht => ?_⟩
      have e := hu ⟨t, ht⟩
      simp only at e
      have e' : Cb t = Cb s0 + u ⟨t, ht⟩ • F := by rw [← e]; abel
      simp only [Q, ht, ↓reduceDIte]
      have e'' : R0 * b (up t) * R0ᵀ + R0 * b (up tᶜ) * R0ᵀ = R0 * Cb t * R0ᵀ := by
        simp only [Cb, Matrix.mul_add, Matrix.add_mul]
      rw [e'', e', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact hN.impossible

/-- **No size-four factorization at order nine.** -/
theorem no_four_nine : ¬ HasPSDFactorization (M 9) 4 := by
  rintro ⟨A, B, hA, hB, hAB⟩
  have rc (s : Finset (Fin 9)) (hs : s.card = 4) : s.card = 9 / 2 := by rw [hs]
  have cc (t : Finset (Fin 9)) (ht : t.card = 4) : tᶜ.card = 9 - 9 / 2 := by
    rw [card_compl, ht]; rfl
  let a : Finset (Fin 9) → Mat := fun s => if hs : s.card = 4 then A ⟨s, rc s hs⟩ else 0
  let b : Finset (Fin 9) → Mat := fun t => if ht : t.card = 4 then B ⟨tᶜ, cc t ht⟩ else 0
  have h : Sym9 a b := by
    refine ⟨fun s hs => ?_, fun t ht => ?_, fun s t hs ht => ?_⟩
    · simpa only [a, hs, ↓reduceDIte] using hA ⟨s, rc s hs⟩
    · simpa only [b, ht, ↓reduceDIte] using hB ⟨tᶜ, cc t ht⟩
    · simp only [a, b, hs, ht, ↓reduceDIte]
      rw [← hAB, M, miss9_sum]
  rcases h.affine_side with ⟨X, hXs, hXb, haX⟩ | ⟨Y, hYs, hYa, hbY⟩
  · exact affine_impossible a b X h.psdA h.psdB hXs hXb haX
  · exact affine_impossible b a Y h.psdB h.psdA hYs hYa hbY

/-! ## Restriction to smaller ground sets -/

/-- The new element is absent from every set embedded from the smaller ground set. -/
lemma last_fresh {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i, _, he⟩ := mem_map.mp h
  exact Fin.castSucc_ne_last i he

/-- Adding the new element on just one side embeds M at order n as a submatrix at order n + 1. -/
lemma embed_succ (n : ℕ) :
    ∃ (r : RowIdx n → RowIdx (n+1)) (c : ColIdx n → ColIdx (n+1)),
      ∀ i j, M n i j = M (n+1) (r i) (c j) := by
  by_cases h : (n+1)/2 = n/2
  · refine ⟨fun s => ⟨s.val.map Fin.castSuccEmb, by rw [card_map, s.property, h]⟩,
      fun t => ⟨insert (Fin.last n) (t.val.map Fin.castSuccEmb), by
        rw [card_insert_of_notMem (last_fresh _), card_map, t.property]
        omega⟩, ?_⟩
    intro i j
    simp only [M, inter_insert_of_notMem (last_fresh _), ← map_inter, card_map]
  · refine ⟨fun s => ⟨insert (Fin.last n) (s.val.map Fin.castSuccEmb), by
        rw [card_insert_of_notMem (last_fresh _), card_map, s.property]
        omega⟩,
      fun t => ⟨t.val.map Fin.castSuccEmb, by rw [card_map, t.property]; omega⟩, ?_⟩
    intro i j
    simp only [M, insert_inter_of_notMem (last_fresh _), ← map_inter, card_map]

/-- A size-k factorization restricts from order n + 1 to order n. -/
theorem restrict_succ {n k : ℕ} (h : HasPSDFactorization (M (n+1)) k) :
    HasPSDFactorization (M n) k := by
  obtain ⟨r, c, he⟩ := embed_succ n
  obtain ⟨A, B, ha, hb, hp⟩ := h
  exact ⟨A ∘ r, B ∘ c, fun i => ha _, fun j => hb _,
    fun i j => (he i j).trans (hp _ _)⟩

/-- `M⁽ⁿ⁾` has no PSD factorization of size four for any `n ≥ 9`. -/
theorem fiveFrom_nine : NLA.Statements.PF01.FiveFrom 9 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact no_four_nine
  | succ n _ ih => exact fun h => ih (restrict_succ h)

end

end NLA.Statements.PF01.Nine
