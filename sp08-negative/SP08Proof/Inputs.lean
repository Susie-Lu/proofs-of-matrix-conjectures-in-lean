import SP08Proof.Statement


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

-- module SpectralCoordinates
section
namespace SP08Inputs
open Matrix
open scoped BigOperators Matrix

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with eigenvalues f in a specified real orthonormal basis. -/
def spectralMatrix (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) : Matrix ι ι ℝ :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal f)

theorem spectralMatrix_eq {A : Matrix ι ι ℝ} (ha : A.IsHermitian) :
    A = spectralMatrix ha.eigenvectorUnitary ha.eigenvalues := by
  simpa [spectralMatrix,Function.comp_def] using ha.spectral_theorem

theorem spectralMatrix_symm (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) :
    (spectralMatrix U f).IsSymm := by
  have h : star (spectralMatrix U f) = spectralMatrix U f := by
    unfold spectralMatrix
    rw [← map_star]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.star_apply, diagonal_apply, h, Ne.symm]
  ext i j
  exact congrFun (congrFun h i) j

theorem spectralMatrix_sqsum (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) :
    (∑ i, ∑ j, (spectralMatrix U f i j)^2) = ∑ i, (f i)^2 := by
  let B := spectralMatrix U f
  have hsym : ∀ i j, B j i = B i j := fun i j => congrFun (congrFun (spectralMatrix_symm U f) i) j
  calc
    _ = (B*B).trace := by
      unfold trace diag
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro j _
      change B i j ^ 2 = B i j * B j i
      rw [hsym i j,pow_two]
    _ = (spectralMatrix U (fun i => (f i)^2)).trace := by
      dsimp only [B,spectralMatrix]
      rw [← map_mul, diagonal_mul_diagonal]; simp [pow_two]
    _ = _ := by
      rw [spectralMatrix, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
      simp

/-- Components in the chosen eigenbasis. -/
def eigCoord (U : Matrix.unitaryGroup ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  (star (U : Matrix ι ι ℝ)) *ᵥ v

theorem eigCoord_dot (U : Matrix.unitaryGroup ι ℝ) (v z : ι → ℝ) :
    eigCoord U v ⬝ᵥ eigCoord U z = v ⬝ᵥ z := by
  change ((U : Matrix ι ι ℝ)ᵀ *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℝ)ᵀ *ᵥ z) = _
  rw [dotProduct_transpose_mulVec, mulVec_mulVec]
  change z ⬝ᵥ (((U : Matrix ι ι ℝ)*star (U : Matrix ι ι ℝ)) *ᵥ v) = _
  rw [← Unitary.coe_star,Unitary.coe_mul_star_self,one_mulVec,dotProduct_comm]

theorem eigCoord_apply {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (v : ι → ℝ) (i : ι) :
    eigCoord ha.eigenvectorUnitary (A *ᵥ v) i =
    ha.eigenvalues i * eigCoord ha.eigenvectorUnitary v i := by
  let U := ha.eigenvectorUnitary
  have he : A = spectralMatrix U ha.eigenvalues := spectralMatrix_eq ha
  change (star (U : Matrix ι ι ℝ) *ᵥ (A *ᵥ v)) i = _
  calc
    _ = (star (U : Matrix ι ι ℝ) *ᵥ (spectralMatrix U ha.eigenvalues *ᵥ v)) i :=
      congrArg (fun M => (star (U : Matrix ι ι ℝ) *ᵥ (M *ᵥ v)) i) he
    _ = _ := by
      simp only [spectralMatrix,Unitary.conjStarAlgAut_apply, ← mulVec_mulVec]
      rw [mulVec_mulVec, Unitary.coe_star_mul_self,one_mulVec]
      exact mulVec_diagonal _ _ _

end
end SP08Inputs
end

-- module Complement
section
namespace SP08Inputs
open Matrix
open scoped BigOperators

noncomputable section

def boxMatrix {n : ℕ} (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => 1-b*H i j

def defect {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((∑ i, ∑ j, (H i j)^2) - ∑ i, ∑ j, H i j) / (n:ℝ)^2

lemma box_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (b : ℝ) : (boxMatrix b H).IsHermitian := by
  ext i j
  have he := congrFun (congrFun hH j) i
  have h : H i j = H j i := by simpa using he
  simpa [boxMatrix] using congrArg (fun z : ℝ => 1-b*z) h.symm

lemma box_mulVec {n : ℕ} (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    boxMatrix b H *ᵥ v = (fun _ => ∑ i, v i) - b • (H *ᵥ v) := by
  ext i
  simp [boxMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

lemma sum_entries_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h0 : H ≠ 0) (hH0 : ∀ i j, 0 ≤ H i j) : 0 < ∑ i, ∑ j, H i j := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hh
    exact h0 (by ext i j; exact hh i j)
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hH0 i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hH0 i j)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hH0 i j) hij.symm⟩⟩

/-- The Perron eigenvector normalized to have coordinate sum one. -/
theorem complement_perron {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (h0 : H ≠ 0)
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1) :
    let μ := sSup (spectrum ℝ H)
    0 < μ ∧ (∀ z ∈ spectrum ℝ (boxMatrix b H), 0 ≤ z+b*μ) ∧
      ∃ y : Fin n → ℝ, (∑ i, y i) = 1 ∧ μ*(y ⬝ᵥ y) ≤ 1 ∧
        boxMatrix b H *ᵥ y + (b*μ) • y = (fun _ => 1) := by
  classical
  dsimp only
  let μ := sSup (spectrum ℝ H)
  have hμ : 0 < μ := by
    have hr := (rayleigh_bounds hH (fun _ => (1:ℝ))).2
    have hs := sum_entries_pos h0 hH0
    simp [quadratic, normSq, Matrix.mulVec, dotProduct] at hr
    change 0 < sSup (spectrum ℝ H)
    by_contra! hnμ
    exact (not_le_of_gt hs) (hr.trans (mul_nonpos_of_nonpos_of_nonneg hnμ (Nat.cast_nonneg n)))
  refine ⟨hμ, ?_, ?_⟩
  · intro z hz
    obtain ⟨v,hv,he⟩ := unit_eigenvector (box_hermitian hH b) hz
    have h := (rayleigh_bounds hH v).2
    rw [hv, mul_one] at h
    have hs : v ⬝ᵥ (fun _ => ∑ i, v i) = (∑ i, v i)^2 := by
      simp [dotProduct, ← Finset.sum_mul,pow_two]
    have hq := quadratic_eigen he
    rw [hv, mul_one, quadratic, box_mulVec, dotProduct_sub, dotProduct_smul, hs] at hq
    change (∑ i, v i)^2 - b * quadratic H v = z at hq
    change 0 ≤ z+b*sSup (spectrum ℝ H)
    linarith only [hq, sq_nonneg (∑ i, v i), mul_le_mul_of_nonneg_left h hb.le]
  · obtain ⟨q,hq,hunit,he⟩ := positive_top hn hH hH0
    have hnq : ∃ i, 0 < q i := by
      by_contra! h
      have hz : q = 0 := funext fun i => le_antisymm (h i) (hq i)
      simp [hz,normSq] at hunit
    have hs : 0 < ∑ i, q i := Finset.sum_pos' (fun i _ => hq i) (by
      obtain ⟨i,hi⟩ := hnq; exact ⟨i,Finset.mem_univ _,hi⟩)
    let y := (∑ i, q i)⁻¹ • q
    have hy (i) : 0 ≤ y i := mul_nonneg (inv_nonneg.mpr hs.le) (hq i)
    have hsum : ∑ i, y i = 1 := by simp [y,← Finset.mul_sum,hs.ne']
    have he' : H *ᵥ y = μ • y := by
      dsimp [y]; rw [mulVec_smul,he,smul_comm]
    have hbound (i) : (H *ᵥ y) i ≤ 1 := calc
      _ ≤ ∑ j, y j := Finset.sum_le_sum fun j _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH1 i j) (hy j)
      _ = _ := hsum
    refine ⟨y, hsum, ?_, ?_⟩
    · calc μ*(y ⬝ᵥ y) = y ⬝ᵥ (H *ᵥ y) := by rw [he']; exact (dotProduct_smul μ y y).symm
           _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => by
             simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound i) (hy i)
           _ = _ := hsum
    · rw [box_mulVec, hsum, he', smul_smul, sub_add_cancel]

/-- Spectral moments of the shifted matrix and its exact Frobenius defect. -/
theorem complement_measure {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (h0 : H ≠ 0)
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1) :
    let A := boxMatrix b H
    let HA := box_hermitian hH b
    ∃ m : ℝ, 0 < m ∧ ∃ τ : Fin n → ℝ,
      let X := fun i => HA.eigenvalues i / (n:ℝ) + b*m
      (∀ i, 0 ≤ X i) ∧ (∀ i, 0 ≤ τ i) ∧ m*(∑ i, τ i) ≤ 1 ∧
      (∑ i, X i*τ i) = 1 ∧ (∑ i, (X i)^2*τ i) = 1 ∧
      b^2*defect H = (∑ i, (X i-b*m)^2) - 1 +
        (2-b)*(1+b*m-∑ i, (X i)^3*τ i) := by
  classical
  dsimp only
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hμ,hshift,y,hy,hmass,hyA⟩ := complement_perron hn hb hH h0 hH0 hH1
  let μ := sSup (spectrum ℝ H)
  let A := boxMatrix b H
  let HA := box_hermitian hH b
  let U := HA.eigenvectorUnitary
  let o : Fin n → ℝ := fun _ => 1
  let Y := eigCoord U y
  let O := eigCoord U o
  let X := fun i => HA.eigenvalues i/n+b*(μ/n)
  have hXY (i) : (n:ℝ)*X i*Y i = O i := by
    have he := congrArg (fun v => eigCoord U v i) hyA
    have hlin : eigCoord U (A *ᵥ y + (b*μ) • y) i =
        eigCoord U (A *ᵥ y) i + (b*μ) * Y i := by simp [eigCoord,Y,mulVec_add,mulVec_smul]
    change eigCoord U (A *ᵥ y + (b*μ) • y) i = O i at he
    rw [hlin,eigCoord_apply HA y i] at he
    have hs : (n:ℝ)*X i = HA.eigenvalues i+b*μ := by dsimp [X]; field_simp <;> ring
    rw [hs]
    change HA.eigenvalues i * Y i + (b*μ) * Y i = O i at he
    linarith only [he]
  have hYO : (∑ i, Y i * O i) = 1 := by
    change eigCoord U y ⬝ᵥ eigCoord U o = _
    rw [eigCoord_dot]
    simpa [dotProduct,o] using hy
  have hOO : (∑ i, (O i)^2) = n := by
    simpa only [dotProduct, ← sq, o,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,O] using eigCoord_dot U o o
  have hYO3 : (∑ i, HA.eigenvalues i*(O i)^2) = ∑ i, ∑ j, A i j := calc
    _ = eigCoord U o ⬝ᵥ eigCoord U (A *ᵥ o) := by
      unfold dotProduct; apply Finset.sum_congr rfl; intro i _
      rw [eigCoord_apply HA o i]; dsimp only [O,U]; ring
    _ = _ := by rw [eigCoord_dot]; simp [o, dotProduct,Matrix.mulVec]
  have hF : (∑ i, (HA.eigenvalues i)^2) = ∑ i, ∑ j, (A i j)^2 := by
    have he := spectralMatrix_sqsum U HA.eigenvalues
    rw [← spectralMatrix_eq HA] at he
    exact he.symm
  refine ⟨μ/n, div_pos hμ hn', fun i => (n:ℝ)*(Y i)^2, ?_, fun i => by positivity, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ X i
    have hs : X i = (HA.eigenvalues i+b*μ)/n := by dsimp [X]; rw [add_div,mul_div_assoc]
    rw [hs]
    exact div_nonneg (hshift _ (HA.eigenvalues_mem_spectrum_real i)) hn'.le
  · rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hn'.ne']
    have h := eigCoord_dot U y y
    simpa only [dotProduct, ← sq,Y] using (show μ*(eigCoord U y ⬝ᵥ eigCoord U y) ≤ 1 by rwa [h])
  · rw [← hYO]; apply Finset.sum_congr rfl; intro i _
    change X i *((n:ℝ)*Y i^2) = _
    rw [← hXY]; ring
  · calc
      _ = ∑ i, (O i)^2/n := by
        apply Finset.sum_congr rfl; intro i _
        change X i ^2 * ((n:ℝ)*Y i^2) = _
        rw [← hXY]; field_simp <;> ring
      _ = 1 := by rw [← Finset.sum_div,hOO,div_self hn'.ne']
  · have h3 : (∑ i, X i^3*((n:ℝ)*Y i^2)) =
          (∑ i, HA.eigenvalues i*(O i)^2)/(n:ℝ)^2+b*(μ/n) := calc
      _ = ∑ i, (HA.eigenvalues i*(O i)^2/(n:ℝ)^2 + b*μ*(O i)^2/(n:ℝ)^2) := by
        apply Finset.sum_congr rfl; intro i _
        rw [← hXY]; dsimp [X]; field_simp <;> ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
                    ← Finset.mul_sum,hOO]; field_simp
    change b^2*defect H =
      (∑ i, (X i-b*(μ/n))^2) - 1 +
        (2-b)*(1+b*(μ/n)-∑ i, X i^3*((n:ℝ)*Y i^2))
    have heig : (∑ i, (X i-b*(μ/n))^2) = (∑ i, (HA.eigenvalues i)^2)/(n:ℝ)^2 := by
      simp [X,div_pow,Finset.sum_div]
    rw [h3,hYO3,heig,hF]
    have hsum : (∑ i, ∑ j, A i j) = (n:ℝ)^2-b*(∑ i, ∑ j, H i j) := by
      simp [A,boxMatrix,Finset.sum_sub_distrib,← Finset.mul_sum,pow_two]
    have hsq : (∑ i, ∑ j, (A i j)^2) =
        (n:ℝ)^2-2*b*(∑ i, ∑ j, H i j)+b^2*(∑ i, ∑ j, (H i j)^2) := by
      have he (i j : Fin n) : (A i j)^2 = 1-2*b*H i j+b^2*(H i j)^2 := by
        dsimp [A,boxMatrix]; ring
      simp [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,pow_two]
    rw [hsum,hsq]
    unfold defect
    field_simp <;> ring

end
end SP08Inputs
end

-- module Crossing
section
namespace SP08Inputs
open Matrix NLA.Statements.SP08
open scoped BigOperators

noncomputable section

lemma smul_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (s : ℝ) : (s • H).IsHermitian := by
  ext i j
  have he := congrFun (congrFun hH i) j
  simpa using congrArg (fun z : ℝ => s*z) (show H j i = H i j by simpa using he)

lemma abs_quadratic_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1)
    {v : Fin n → ℝ} (hv : normSq v = 1) : |quadratic H v| ≤ (n:ℝ)^2 := by
  have hv1 (i : Fin n) : |v i| ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun i => (v i)^2)
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)) (Finset.mem_univ i)
    rw [← normSq_eq, hv] at hh
    have he := sq_abs (v i)
    nlinarith only [hh,he,abs_nonneg (v i)]
  change |∑ i, v i * (∑ j, H i j * v j)| ≤ _
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ i, |∑ j, v i * (H i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * (H i j * v j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (hH0 i j)]
      simpa using mul_le_mul (hv1 i) (show H i j * |v j| ≤ 1 by
        simpa using mul_le_mul (hH1 i j) (hv1 j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1))
        (mul_nonneg (hH0 i j) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp [pow_two]

lemma quadratic_difference {n : ℕ} (b s t : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    quadratic (boxMatrix b (s • H)) v - quadratic (boxMatrix b (t • H)) v =
      b*(t-s)*quadratic H v := by
  simp only [quadratic, box_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Continuity along the segment, from unit Rayleigh maximizers and minimizers. -/
theorem continuous_box_spread {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1) :
    Continuous (fun s : ℝ => spread (boxMatrix b (s • H))) := by
  let A := fun s : ℝ => boxMatrix b (s • H)
  have hA (s : ℝ) : (A s).IsHermitian := box_hermitian (smul_hermitian hH s) b
  let C := b*(n:ℝ)^2
  have hC : 0 ≤ C := by positivity
  have hq (s t : ℝ) (v : Fin n → ℝ) (hv : normSq v = 1) :
      |quadratic (A s) v - quadratic (A t) v| ≤ C*|s-t| := by
    change |quadratic (boxMatrix b (s • H)) v - quadratic (boxMatrix b (t • H)) v| ≤ _
    rw [quadratic_difference, abs_mul, abs_mul, abs_of_pos hb, abs_sub_comm t s]
    dsimp [C]
    calc
      _ ≤ (b*|s-t|)*(n:ℝ)^2 := mul_le_mul_of_nonneg_left (abs_quadratic_le hH0 hH1 hv) (by positivity)
      _ = _ := by ring
  have hle (s t : ℝ) : spread (A s) - spread (A t) ≤ 2*C*|s-t| := by
    obtain ⟨hlo,hhi⟩ := spectrum_extremes hn (hA s)
    obtain ⟨u,hu,heu⟩ := unit_eigenvector (hA s) hhi
    obtain ⟨v,hv,hev⟩ := unit_eigenvector (hA s) hlo
    have hqu := quadratic_eigen heu
    have hqv := quadratic_eigen hev
    rw [hu,mul_one] at hqu
    rw [hv,mul_one] at hqv
    have hru := (rayleigh_bounds (hA t) u).2
    have hrv := (rayleigh_bounds (hA t) v).1
    rw [hu,mul_one] at hru
    rw [hv,mul_one] at hrv
    have hdu := (abs_le.mp (hq s t u hu)).2
    have hdv := (abs_le.mp (hq s t v hv)).1
    unfold spread
    linarith only [hqu,hqv,hru,hrv,hdu,hdv]
  change Continuous (fun s => spread (A s))
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε/(2*C+1), by positivity, ?_⟩
  intro t ht
  simp only [Real.dist_eq] at ht ⊢
  have hδ := (lt_div_iff₀ (by positivity : 0 < 2*C+1)).mp ht
  have hlt : 2*C*|t-s| < ε := by nlinarith only [hδ,abs_nonneg (t-s)]
  have hneg := hle s t
  rw [abs_sub_comm s t] at hneg
  exact abs_lt.mpr ⟨by linarith only [hneg,hlt], (hle t s).trans_lt hlt⟩

lemma box_zero_spread_le {n : ℕ} (hn : 0 < n) (b : ℝ) :
    spread (boxMatrix b (0 : Matrix (Fin n) (Fin n) ℝ)) ≤ n := by
  let A := boxMatrix b (0 : Matrix (Fin n) (Fin n) ℝ)
  have hA : A.IsHermitian := box_hermitian (by simp [Matrix.IsHermitian]) b
  have hEig (z : ℝ) (hz : z ∈ spectrum ℝ A) : z=0 ∨ z=n := by
    obtain ⟨v,hv,he⟩ := unit_eigenvector hA hz
    have he' (i : Fin n) : (∑ j, v j) = z*v i := by
      have hi := congrFun he i
      simpa [A,box_mulVec] using hi
    by_cases hsum : (∑ i, v i) = 0
    · left
      by_contra hz
      have hh : v = 0 := by
        ext i
        have hi := he' i
        rw [hsum] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hz
      simp [hh,normSq] at hv
    · right
      have heq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n)))
        rfl (fun i _ => he' i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum] at heq
      exact ((mul_left_inj' hsum).mp heq).symm
  obtain ⟨hlo,hhi⟩ := spectrum_extremes hn hA
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hmin : 0 ≤ sInf (spectrum ℝ A) := by rcases hEig _ hlo with h | h <;> rw [h] <;> positivity
  have hmax : sSup (spectrum ℝ A) ≤ n := by rcases hEig _ hhi with h | h <;> rw [h] <;> positivity
  change sSup (spectrum ℝ A) - sInf (spectrum ℝ A) ≤ n
  linarith only [hmin,hmax]

lemma scaled_defect_neg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h0 : H ≠ 0) (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : defect (s • H) < 0 := by
  have hsum := sum_entries_pos h0 hH0
  have hS : (∑ i, ∑ j, (H i j)^2) ≤ ∑ i, ∑ j, H i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith only [mul_nonneg (hH0 i j) (sub_nonneg.mpr (hH1 i j))]
  have hsq : 0 ≤ (∑ i, ∑ j, (H i j)^2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hS (sq_nonneg s)
  have h2 := mul_neg_of_neg_of_pos (sub_neg.mpr hs1) (mul_pos hs0 hsum)
  have hnum : s^2*(∑ i, ∑ j, (H i j)^2)-s*(∑ i, ∑ j, H i j) < 0 := by
    nlinarith only [h1,h2]
  have hn : 0 < (n:ℝ) := by
    have : n ≠ 0 := by
      intro he
      subst n
      exact h0 (by ext i; exact Fin.elim0 i)
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold defect
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- A strict overshoot yields a point at the target with strictly negative defect. -/
theorem strict_crossing {n : ℕ} (hn : 0 < n) {b M : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hMb : (4-b)*M = 1)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1)
    (hover : 2*(n:ℝ)*Real.sqrt M < spread (boxMatrix b H)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      spread (boxMatrix b (s • H)) = 2*(n:ℝ)*Real.sqrt M ∧ defect (s • H) < 0 := by
  let f := fun s : ℝ => spread (boxMatrix b (s • H))
  have hs := Real.sq_sqrt hM.le
  have hs0 := Real.sqrt_nonneg M
  have hs1 : 1 < 2*Real.sqrt M := by
    have h1 : (1:ℝ)/4 < M := by nlinarith only [hMb,mul_pos hb hM]
    nlinarith only [hs, hs0, h1]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hstart : f 0 < 2*(n:ℝ)*Real.sqrt M := by
    have he : f 0 ≤ n := by simpa [f] using box_zero_spread_le hn b
    linarith only [he,mul_lt_mul_of_pos_left hs1 hn']
  have hend : 2*(n:ℝ)*Real.sqrt M < f 1 := by simpa [f] using hover
  have hHne : H ≠ 0 := by
    intro hz
    have he : f 1 = f 0 := by simp [f,hz]
    linarith only [hstart,hend,he]
  obtain ⟨s,hsI,he⟩ := (intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (continuous_box_spread hn hb hH hH0 hH1).continuousOn)
      (show 2*(n:ℝ)*Real.sqrt M ∈ Set.Icc (f 0) (f 1) from ⟨hstart.le,hend.le⟩)
  have hslo : 0 < s := by
    refine lt_of_le_of_ne hsI.1 ?_
    intro h
    rw [← h] at he
    exact (ne_of_lt hstart) he
  have hshi : s < 1 := by
    refine lt_of_le_of_ne hsI.2 ?_
    intro h
    rw [h] at he
    exact (ne_of_gt hend) he
  exact ⟨s,hslo,hshi,he,scaled_defect_neg hHne hH0 hH1 hslo hshi⟩

end
end SP08Inputs
end

-- module Scalar
section
namespace SP08Inputs

lemma parameter_positive {b : ℝ} (hb : (5 - Real.sqrt 17) / 2 ≤ b) : 0 < b := by
  have hs := Real.sq_sqrt (show 0 ≤ (17 : ℝ) by norm_num)
  have h0 := Real.sqrt_nonneg 17
  have h5 : Real.sqrt 17 < 5 := by nlinarith
  linarith

/-- The two quadratic certificates of the Perron–Moment argument. -/
theorem scalar_certificate {b m c M : ℝ}
    (hb : (5 - Real.sqrt 17) / 2 ≤ b) (hb2 : b ≤ 2)
    (hm : 0 < m) (hM : 0 < M) (hMb : (4-b)*M = 1) (hc : 0 ≤ c^2-M) :
    let g := 2-b
    let t := b*m
    let R := 2*c-1-(c^2-M)/m
    let E := 2*(c-t)^2+g*(c-1)^2+g*t-2*g*M
    0 ≤ E+g*t*R ∧ (0 < R → g^2*R^2/4 ≤ E+g*t*R) := by
  dsimp only
  let g := 2-b
  let t := b*m
  let R := 2*c-1-(c^2-M)/m
  let E := 2*(c-t)^2+g*(c-1)^2+g*t-2*g*M
  change 0 ≤ E+g*t*R ∧ (0 < R → g^2*R^2/4 ≤ E+g*t*R)
  let h := c-2*M
  let k := m-M
  let Q := (b^2-3*b+4)*h^2-2*b^2*h*k+2*b^2*k^2
  have hb0 := parameter_positive hb
  have hg : 0 ≤ g := sub_nonneg.mpr hb2
  have hR : m*R = m*(2*c-1)-(c^2-M) := by
    dsimp [R]
    field_simp
  have hexp : E+g*t*R = Q := by
    rw [show g*t*R = g*b*(m*R) by dsimp [t]; ring, hR]
    dsimp [Q,E,g,t,h,k]
    linear_combination (2-b)*(-2*M+2*c-1) * hMb
  have hmR : m*R = M*(b*k-2*h)+2*h*k-h^2 := by
    rw [hR]
    dsimp [h,k]
    linear_combination (m-M) * hMb
  have hA : g^2*h^2 ≤ Q := by
    have hnn : 0 ≤ b*((h-b*k)^2+b*g*k^2) := by positivity
    dsimp only [Q,g] at *
    nlinarith only [hnn]
  have hbpoly : b^2-5*b+2 ≤ 0 := by
    have hs := Real.sq_sqrt (show 0 ≤ (17 : ℝ) by norm_num)
    have h1 : 0 ≤ b-(5-Real.sqrt 17)/2 := sub_nonneg.mpr hb
    have h2 : b-(5+Real.sqrt 17)/2 ≤ 0 := by linarith [Real.sqrt_nonneg 17]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos h1 h2, hs]
  have hB : g^2*(b*k-2*h)^2/4 ≤ Q := by
    have hdisc : b*(b-4)*(b-2)*(b^2-5*b+2)*k^2 ≤ 0 := by
      have h4 : b-4 ≤ 0 := by linarith
      have h2 : b-2 ≤ 0 := sub_nonpos.mpr hb2
      have hp : 0 ≤ b*(b-4)*(b-2) := by
        rw [mul_assoc]
        exact mul_nonneg hb0.le (mul_nonneg_of_nonpos_of_nonpos h4 h2)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hbpoly) (sq_nonneg k)
    have hsq : 0 ≤ b*(h+(g^2-2*b)*k/2)^2 := by positivity
    dsimp only [Q,g] at *
    nlinarith only [hsq, hdisc]
  rw [hexp]
  refine ⟨le_trans (by positivity) hA, fun hRp => ?_⟩
  have hmax : R ≤ max (2*|h|) (b*k-2*h) := by
    by_cases hk : k ≤ 0
    · have hmM : m ≤ M := by simpa [k, sub_nonpos] using hk
      have hf := div_le_div_of_nonneg_left hc hm hmM
      have haux : 2*c-1-(c^2-M)/M = -2*h-h^2/M := by
        apply (mul_left_inj' hM.ne').mp
        dsimp [h]
        field_simp <;> ring
      have hrle : R ≤ -2*h-h^2/M := by dsimp [R]; linarith only [hf,haux]
      exact hrle.trans (le_trans (by linarith [neg_le_abs h, div_nonneg (sq_nonneg h) hM.le])
        (le_max_left _ _))
    · have hk0 : 0 < k := lt_of_not_ge hk
      apply (mul_le_mul_iff_right₀ hm).mp
      rw [hmR]
      have hleft := mul_le_mul_of_nonneg_left
        (le_max_right (2*|h|) (b*k-2*h)) hM.le
      have hright := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_abs_self h) (by norm_num : (0:ℝ) ≤ 2)).trans
          (le_max_left (2*|h|) (b*k-2*h))) hk0.le
      nlinarith only [hleft,hright,sq_nonneg h, show m=M+k by dsimp [k]; ring]
  rcases le_total (2*|h|) (b*k-2*h) with hle | hle
  · rw [max_eq_right hle] at hmax
    have hs := pow_le_pow_left₀ hRp.le hmax 2
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg g), hB]
  · rw [max_eq_left hle] at hmax
    have hs := pow_le_pow_left₀ hRp.le hmax 2
    rw [mul_pow, sq_abs] at hs
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg g), hA]

end SP08Inputs
end

-- module Moments
section
namespace SP08Inputs
open scoped BigOperators

noncomputable section

def momentKernel {ι : Type*} (X : ι → ℝ) (c d : ℝ) (i : ι) : ℝ :=
  (c+d-X i)*(X i-(c-d))

def bulk {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ℝ)
    (p q : ι) (t : ℝ) : ℝ :=
  ∑ i, if i=p ∨ i=q then 0 else (X i-t)^2

/-- The exact identity is valid at any half-spread d. -/
theorem perturbed_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (X τ : ι → ℝ)
    {p q : ι} (hpq : p ≠ q) {b c d t D : ℝ}
    (hp : X p = c+d) (hq : X q = c-d)
    (mom1 : (∑ i, X i*τ i) = 1) (mom2 : (∑ i, (X i)^2*τ i) = 1)
    (hF : b^2*D = (∑ i, (X i-t)^2)-1+(2-b)*(1+t-∑ i, (X i)^3*τ i)) :
    let G := ∑ i, X i*(momentKernel X c d i*τ i)
    let g := 2-b
    b^2*D = 2*(c-t)^2+g*(c-1)^2+g*t+(2-g)*d^2-1+bulk X p q t+g*G := by
  classical
  dsimp only
  have heG : (∑ i, X i*(momentKernel X c d i*τ i)) =
      2*c-(∑ i, (X i)^3*τ i)-(c^2-d^2) := calc
    _ = ∑ i, (2*c*((X i)^2*τ i)-(X i)^3*τ i-(c^2-d^2)*(X i*τ i)) := by
      apply Finset.sum_congr rfl; intro i _; dsimp [momentKernel]; ring
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mom1, mom2, mul_one]
  have hs : (∑ i, (X i-t)^2) = 2*(c-t)^2+2*d^2+bulk X p q t := by
    have he (i : ι) : (X i-t)^2 =
        (if i=p then (X p-t)^2 else 0) + (if i=q then (X q-t)^2 else 0) +
          (if i=p ∨ i=q then 0 else (X i-t)^2) := by
      by_cases h1 : i=p
      · subst i; simp [hpq]
      · by_cases h2 : i=q
        · subst i; simp [Ne.symm hpq]
        · simp [h1,h2]
    calc
      _ = ∑ i, ((if i=p then (X p-t)^2 else 0) + (if i=q then (X q-t)^2 else 0) +
          (if i=p ∨ i=q then 0 else (X i-t)^2)) :=
        Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by
        simp only [bulk, Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        rw [hp,hq]
        ring
  rw [hF,hs,heG]
  ring

/-- An index contributing positively to the kernel moment must be interior. -/
theorem kernel_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (X τ : ι → ℝ)
    {p q : ι} {c d m t : ℝ} (hm : 0 < m) (hl : 0 ≤ c-d)
    (hp : X p = c+d) (hq : X q = c-d)
    (hb : ∀ i, c-d ≤ X i ∧ X i ≤ c+d)
    (ht : ∀ i, 0 ≤ τ i) (hmass : m*(∑ i, τ i) ≤ 1)
    (mom1 : (∑ i, X i*τ i) = 1) (mom2 : (∑ i, (X i)^2*τ i) = 1) :
    let G := ∑ i, X i*(momentKernel X c d i*τ i)
    let R := 2*c-1-(c^2-d^2)/m
    0 ≤ bulk X p q t ∧ 0 ≤ G ∧
      (0 < R → ∃ r : ℝ, c-d < r ∧ r < c+d ∧
        r*R ≤ G ∧ (r-t)^2 ≤ bulk X p q t) := by
  classical
  dsimp only
  let K := momentKernel X c d
  let W := fun i => K i*τ i
  let G := ∑ i, X i*W i
  let R := 2*c-1-(c^2-d^2)/m
  change 0 ≤ bulk X p q t ∧ 0 ≤ G ∧
      (0 < R → ∃ r : ℝ, c-d < r ∧ r < c+d ∧
        r*R ≤ G ∧ (r-t)^2 ≤ bulk X p q t)
  have hR : m*R = m*(2*c-1)-(c^2-d^2) := by
    dsimp [R]; field_simp
  have hK (i) : 0 ≤ W i := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hb i).2) (sub_nonneg.mpr (hb i).1)) (ht i)
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => mul_nonneg (hl.trans (hb i).1) (hK i)
  have heH : (∑ i, W i) = 2*c-1-(c^2-d^2)*(∑ i, τ i) := calc
    _ = ∑ i, (2*c*(X i*τ i)-(X i)^2*τ i-(c^2-d^2)*τ i) := by
      apply Finset.sum_congr rfl; intro i _; dsimp [W,K,momentKernel]; ring
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mom1, mom2, mul_one]
  have hxl : 0 ≤ c^2-d^2 := by
    linarith only [mul_nonneg hl (hp ▸ hl.trans (hb p).1)]
  have hRH : R ≤ ∑ i, W i := by
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [hR, heH]
    nlinarith only [mul_nonneg hxl (sub_nonneg.mpr hmass)]
  have hbulk (i : ι) : 0 ≤ if i=p ∨ i=q then 0 else (X i-t)^2 := by
    split <;> positivity
  refine ⟨Finset.sum_nonneg (fun i _ => hbulk i), hG, ?_⟩
  intro hRp
  let S := Finset.univ.filter (fun i => 0 < W i)
  have hS : S.Nonempty := by
    by_contra h
    have hw (i : ι) : W i = 0 := by
      apply le_antisymm _ (hK i)
      exact le_of_not_gt (fun hi => h ⟨i, by simp [S,hi]⟩)
    have hzero : (∑ i, W i) = 0 := by simp [hw]
    linarith only [hzero,hRH,hRp]
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S X hS
  have hjw : 0 < W j := (Finset.mem_filter.mp hj).2
  have hjlo : c-d < X j := by
    refine lt_of_le_of_ne (hb j).1 ?_
    intro he
    simpa [W,K,momentKernel,← he] using hjw
  have hjhi : X j < c+d := by
    refine lt_of_le_of_ne (hb j).2 ?_
    intro he
    simpa [W,K,momentKernel,he] using hjw
  have hjp : j ≠ p := fun h => (ne_of_lt hjhi) (h ▸ hp)
  have hjq : j ≠ q := fun h => (ne_of_gt hjlo) (h ▸ hq)
  refine ⟨X j,hjlo,hjhi,?_,?_⟩
  · calc
      X j*R ≤ X j*(∑ i, W i) := mul_le_mul_of_nonneg_left hRH (hl.trans hjlo.le)
      _ ≤ G := by
        unfold G
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : 0 < W i
        · exact mul_le_mul_of_nonneg_right (hmin i (by simp [S,hi])) (hK i)
        · simp [le_antisymm (le_of_not_gt hi) (hK i)]
  · unfold bulk
    have hh := Finset.single_le_sum (f := fun i => if i=p ∨ i=q then 0 else (X i-t)^2)
      (fun i (_ : i ∈ Finset.univ) => hbulk i) (Finset.mem_univ j)
    simpa [hjp,hjq] using hh

/-- At the target spread the Frobenius defect cannot be negative. -/
theorem defect_at_target {ι : Type*} [Fintype ι] [DecidableEq ι] (X τ : ι → ℝ)
    {p q : ι} (hpq : p ≠ q) {b c d m M D : ℝ}
    (hb : (5-Real.sqrt 17)/2 ≤ b) (hb2 : b ≤ 2)
    (hm : 0 < m) (hM : 0 < M) (hMb : (4-b)*M = 1)
    (hdM : d^2 = M) (hl : 0 ≤ c-d)
    (hp : X p = c+d) (hq : X q = c-d)
    (hX : ∀ i, c-d ≤ X i ∧ X i ≤ c+d)
    (ht : ∀ i, 0 ≤ τ i) (hmass : m*(∑ i, τ i) ≤ 1)
    (mom1 : (∑ i, X i*τ i) = 1) (mom2 : (∑ i, (X i)^2*τ i) = 1)
    (hF : b^2*D = (∑ i, (X i-b*m)^2)-1+(2-b)*(1+b*m-∑ i, (X i)^3*τ i)) :
    0 ≤ b^2*D := by
  let g := 2-b
  let t := b*m
  let G := ∑ i, X i*(momentKernel X c d i*τ i)
  let R := 2*c-1-(c^2-M)/m
  let E := 2*(c-t)^2+g*(c-1)^2+g*t-2*g*M
  have hg : 0 ≤ g := sub_nonneg.mpr hb2
  have hxl : 0 ≤ c^2-M := by
    rw [← hdM]
    have hupper : 0 ≤ c+d := hp ▸ hl.trans (hX p).1
    nlinarith only [mul_nonneg hl hupper]
  obtain ⟨hbulk,hG,hinter⟩ := kernel_moment (t := t) X τ hm hl hp hq hX ht hmass mom1 mom2
  rw [hdM] at hinter
  change 0 ≤ G at hG
  change (0 < R → ∃ r, c-d < r ∧ r < c+d ∧ r*R ≤ G ∧ (r-t)^2 ≤ bulk X p q t) at hinter
  obtain ⟨hQ,hQsq⟩ := scalar_certificate hb hb2 hm hM hMb hxl
  change 0 ≤ E+g*t*R at hQ
  change 0 < R → g^2*R^2/4 ≤ E+g*t*R at hQsq
  have hid := perturbed_identity X τ hpq hp hq mom1 mom2 hF
  dsimp only at hid
  rw [hdM] at hid
  have he : b^2*D = E+bulk X p q t+g*G := by
    dsimp [E,g,t,G]
    rw [hid]
    linear_combination hMb
  by_cases hr : 0 < R
  · obtain ⟨r,_,_,hrG,hrbulk⟩ := hinter hr
    rw [he]
    nlinarith only [hrbulk,mul_le_mul_of_nonneg_left hrG hg,hQsq hr,sq_nonneg (r-t+g*R/2)]
  · have ht0 : 0 ≤ t := mul_nonneg (parameter_positive hb).le hm.le
    rw [he]
    linarith only [hQ,hbulk,mul_nonneg hg hG,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg ht0) (le_of_not_gt hr)]

end
end SP08Inputs
end

-- module Final
section
namespace SP08Inputs
open Matrix NLA.Statements.SP08
open scoped BigOperators

/-- A box matrix at the target spread cannot have a negative defect. -/
theorem box_defect_at_target {n : ℕ} (hn : 0 < n) {b M : ℝ}
    (hb : (5-Real.sqrt 17)/2 ≤ b) (hb2 : b ≤ 2) (hM : 0 < M)
    (hMb : (4-b)*M = 1) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (h0 : H ≠ 0) (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1)
    (hsp : spread (boxMatrix b H) = 2*(n:ℝ)*Real.sqrt M) :
    0 ≤ defect H := by
  classical
  have hb0 := parameter_positive hb
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let A := boxMatrix b H
  let HA := box_hermitian hH b
  obtain ⟨m,hm,τ,hX0,hτ,hmass,hmom1,hmom2,hF⟩ := complement_measure hn hb0 hH h0 hH0 hH1
  let X := fun i => HA.eigenvalues i / (n:ℝ) + b*m
  let u := sSup (spectrum ℝ A)/(n:ℝ)+b*m
  let l := sInf (spectrum ℝ A)/(n:ℝ)+b*m
  let c := (u+l)/2
  let d := Real.sqrt M
  have hd : 0 < d := Real.sqrt_pos.2 hM
  have hgap : u-l = 2*d := by
    have eq : u-l = spread A/(n:ℝ) := by
      dsimp [u,l,spread]
      rw [sub_div]
      ring
    rw [eq]
    change spread A = 2*(n:ℝ)*d at hsp
    rw [hsp]
    field_simp
  have huc : u = c+d := by dsimp [c]; linarith only [hgap]
  have hlc : l = c-d := by dsimp [c]; linarith only [hgap]
  obtain ⟨hlo,hhi⟩ := spectrum_extremes hn HA
  rw [HA.spectrum_real_eq_range_eigenvalues] at hlo hhi
  obtain ⟨p,hp⟩ := hhi
  obtain ⟨q,hq⟩ := hlo
  rw [← HA.spectrum_real_eq_range_eigenvalues] at hp hq
  have hp' : X p = c+d := by dsimp [X]; rw [hp]; exact huc
  have hq' : X q = c-d := by dsimp [X]; rw [hq]; exact hlc
  have hpq : p ≠ q := by
    intro he
    rw [he,hq'] at hp'
    linarith only [hp',hd]
  have hl0 : 0 ≤ c-d := by rw [← hq']; exact hX0 q
  have hX (i : Fin n) : c-d ≤ X i ∧ X i ≤ c+d := by
    rw [← hlc, ← huc]
    exact ⟨add_le_add
      (div_le_div_of_nonneg_right
        (csInf_le A.finite_real_spectrum.bddBelow (HA.eigenvalues_mem_spectrum_real i)) hn'.le) le_rfl,
      add_le_add
        (div_le_div_of_nonneg_right
          (le_csSup A.finite_real_spectrum.bddAbove (HA.eigenvalues_mem_spectrum_real i)) hn'.le) le_rfl⟩
  have hr := defect_at_target X τ hpq hb hb2 hm hM hMb (Real.sq_sqrt hM.le) hl0
    hp' hq' hX hτ hmass hmom1 hmom2 hF
  exact nonneg_of_mul_nonneg_right hr (sq_pos_of_pos hb0)

theorem perronMomentBound : PerronMomentBound := by
  intro n hn a ha0 ha1 A hA
  have hn0 : 0 < n := by omega
  let b := 1-a
  have hb : (5-Real.sqrt 17)/2 ≤ b := by dsimp [b]; linarith only [ha1]
  have hb2 : b ≤ 2 := by dsimp [b]; linarith only [ha0]
  have hb0 := parameter_positive hb
  have hb4 : 0 < 4-b := by linarith only [hb2]
  let M := 1/(4-b)
  have hM : 0 < M := by positivity
  have hMb : (4-b)*M = 1 := by dsimp [M]; field_simp
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j => (1-A i j)/b
  have hH : H.IsHermitian := by
    ext i j
    have he := congrFun (congrFun hA.1 i) j
    change star ((1-A j i)/b) = (1-A i j)/b
    rw [star_trivial, show A j i = A i j by simpa using he]
  have hH0 (i j : Fin n) : 0 ≤ H i j := div_nonneg (sub_nonneg.mpr (hA.2 i j).2) hb0.le
  have hH1 (i j : Fin n) : H i j ≤ 1 := by
    apply (div_le_iff₀ hb0).2
    have hr := (hA.2 i j).1
    dsimp [b]
    linarith only [hr]
  have hbox : boxMatrix b H = A := by
    ext i j
    dsimp [boxMatrix,H]
    field_simp <;> ring
  have ht : 2*(n:ℝ)*Real.sqrt M = 2*(n:ℝ)/Real.sqrt (3+a) := by
    have he : 4-b = 3+a := by dsimp [b]; ring
    dsimp [M]
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one, he]
    ring
  rw [← ht, ← hbox]
  by_contra! hover
  obtain ⟨s,hs0,hs1,hs,hdef⟩ := strict_crossing hn0 hb0 hM hMb hH hH0 hH1 hover
  have hsH : (s • H).IsHermitian := smul_hermitian hH s
  have hsH0 (i j : Fin n) : 0 ≤ (s • H) i j := mul_nonneg hs0.le (hH0 i j)
  have hsH1 (i j : Fin n) : (s • H) i j ≤ 1 := by
    change s*H i j ≤ 1
    simpa using mul_le_mul hs1.le (hH1 i j) (hH0 i j) (by norm_num : (0:ℝ) ≤ 1)
  have hne : s • H ≠ 0 := by
    intro he
    rw [he] at hdef
    simp [defect] at hdef
  exact (not_le_of_gt hdef) (box_defect_at_target hn0 hb hb2 hM hMb hsH hne hsH0 hsH1 hs)

end SP08Inputs


example : NLA.Statements.SP08.PerronMomentBound := SP08Inputs.perronMomentBound
#print axioms SP08Inputs.perronMomentBound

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


theorem biborskiEndpointsNeg_verified : Published.BiborskiEndpointsNeg :=
  fun a _ ha1 => biborski_general a (by linarith)

theorem publishedInputs_verified : PublishedInputs :=
  ⟨SP08Inputs.perronMomentBound, biborskiEndpointsNeg_verified⟩

example : ¬ (PublishedInputs → False) := fun h => h publishedInputs_verified


end NLA.Statements.SP08
