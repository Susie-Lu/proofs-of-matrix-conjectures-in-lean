import PF01Proof.Plane
namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module
noncomputable section
namespace Pair

/-- Congruence normalizes the total to I, preserving the pairings and any collinearity of column sums.
-/
theorem normalize_aux (a b : Finset (Fin 8) → Mat) (X : Fin 8 → Mat)
    (psdA : ∀ s : Finset (Fin 8), s.card = 4 → (a s).PosSemidef)
    (psdB : ∀ t : Finset (Fin 8), t.card = 4 → (b t).PosSemidef)
    (hXs : ∀ i, (X i).IsSymm)
    (hXb : ∀ i (t : Finset (Fin 8)), t.card = 4 → (X i * b t).trace = miss i t)
    (haX : ∀ s : Finset (Fin 8), s.card = 4 → a s = ∑ i ∈ s, X i) : ∃ V Q, Plane V Q ∧ (Line b → Line Q) := by
  have hXl := independent hXb
  set S := ∑ i, X i with hSdef
  have split (s : Finset (Fin 8)) (hs : s.card = 4) : S = a s + a sᶜ := by
    rw [haX s hs, haX sᶜ (card_compl8 hs), sum_add_sum_compl]
  obtain ⟨s0, hs0⟩ : ∃ s : Finset (Fin 8), s.card = 4 := ⟨{0,1,2,3}, by decide⟩
  have hSpsd : S.PosSemidef := by
    rw [split s0 hs0]
    exact (psdA _ hs0).add (psdA _ (card_compl8 hs0))
  -- The total of the retained coefficients is positive definite.
  have hSpd : S.PosDef := by
    apply pd_of_kernel hSpsd
    intro v hv
    by_contra hne
    have hk (s : Finset (Fin 8)) (hs : s.card = 4) : a s *ᵥ v = 0 := by
      rw [split s hs] at hv
      exact sum_kill (psdA _ hs) (psdA _ (card_compl8 hs)) hv
    have hx (i : Fin 8) : X i *ᵥ v = 0 := by
      refine slice_linear univ 3 (by simp) (fun i => X i *ᵥ v) ?_ i (mem_univ _)
      intro s _ hs
      rw [← sum_mulVec, ← haX s hs, hk s hs]
    have := kernel_bound X (fun i => hXs _) v hne hx hXl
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
  let V : Fin 8 → Mat := fun i => Lᵀ * X i * L
  let Q : Finset (Fin 8) → Mat := fun t => R0 * b t * R0ᵀ
  have back (Y : Mat) : R0ᵀ * (Lᵀ * Y * L) * R0 = Y := by
    calc R0ᵀ * (Lᵀ * Y * L) * R0 = (R0ᵀ * Lᵀ) * Y * (L * R0) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hRtLt, hLR, Matrix.one_mul, Matrix.mul_one]
  refine ⟨V,Q,?_,?_⟩
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold IsSymm
      simp only [V, transpose_mul, transpose_transpose, (hXs _).eq, Matrix.mul_assoc]
    · calc ∑ i, V i = Lᵀ * S * L := by
            simp only [V, hSdef, Finset.mul_sum, Finset.sum_mul]
        _ = (Lᵀ * R0ᵀ) * (R0 * L) := by rw [hR0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLtRt, hRL, Matrix.one_mul]
    · apply Fintype.linearIndependent_iff.mpr
      intro g hg
      apply Fintype.linearIndependent_iff.mp hXl g
      have e := congrArg (fun Y => R0ᵀ * Y * R0) hg
      simp only [V, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back,
        Matrix.mul_zero, Matrix.zero_mul] at e
      exact e
    · intro s hs
      have e : ∑ i ∈ s, V i = Lᴴ * a s * L := by
        rw [haX s hs, conjTranspose_eq_transpose_of_trivial]
        simp only [V, Finset.mul_sum, Finset.sum_mul]
      rw [e]
      exact (psdA _ hs).conjTranspose_mul_mul_same L
    · intro t ht
      have e : Q t = R0 * b t * R0ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial]
      rw [e]
      exact (psdB _ ht).mul_mul_conjTranspose_same R0
    · intro i t ht
      have e : V i * Q t = Lᵀ * (X i * b t * R0ᵀ) := by
        simp only [V, Q, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc L R0, hLR, Matrix.one_mul]
      rw [e, trace_mul_comm, Matrix.mul_assoc (X i * b t), hRtLt, Matrix.mul_one,
        hXb _ _ ht]
  -- Congruence acts linearly on the line of complementary column sums.
  · rintro ⟨C,F,u,hu⟩
    refine ⟨R0 * C * R0ᵀ, R0 * F * R0ᵀ, u, fun t ht => ?_⟩
    have e := congrArg (fun Y => R0 * Y * R0ᵀ) (hu t ht)
    simpa only [Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using e

/-- An eight-dimensional span admits normalized data preserving any collinearity of opposite sums. -/
theorem normalize {a b : Family} (pairing : Pair a b) (rowDim : dim a = 8) : ∃ V Q, Plane V Q ∧ (Line b → Line Q) := by
  have hz : extra a b = ⊥ := Submodule.finrank_eq_zero.mp (by have := pairing.split_dim; omega)
  obtain ⟨X,hs,hb,hm⟩ := pairing.coords
  apply normalize_aux a b X pairing.psdA pairing.psdB hs hb
  intro s hc
  have e := pairing.correction hb hm s hc
  rwa [hz, Submodule.mem_bot, sub_eq_zero] at e

/-- An eight-dimensional row span precludes collinear complementary column sums. -/
theorem no_line {a b : Family} (pairing : Pair a b) (rowDim : dim a = 8) : ¬ Line b := by
  obtain ⟨V,Q,data,preservesLine⟩ := pairing.normalize rowDim
  intro collinear
  exact Normalized.impossible (V := V) (Q := Q)
    ⟨data.symm, data.total, data.indep, data.psdP, data.psdQ, data.pair, preservesLine collinear⟩

end Pair

/-- The normalized row coefficients have a symmetric trace-dual family. -/
lemma Plane.duals {V : Fin 8 → Mat} {Q : Family} (planeData : Plane V Q) :
    ∃ Y : Fin 8 → Mat, (∀ i, (Y i).IsSymm) ∧
      ∀ i j, (V i * Y j).trace = if i = j then 1 else 0 := by
  have hp : Pair (fun s => ∑ i ∈ s, V i) Q := by
    refine ⟨planeData.psdP,planeData.psdQ,?_⟩
    intro s t hs ht
    simp only [Finset.sum_mul,trace_sum,planeData.pair _ _ ht]
  obtain ⟨X,hx,hb,_⟩ := hp.flip.coords
  obtain ⟨s,hs⟩ : ∃ s : Cut, s.card = 4 := ⟨{0,1,2,3},by decide⟩
  let T := Q s + Q sᶜ
  refine ⟨fun j => (1/4 : ℝ) • T - X j,
    fun j => (((planeData.sym_Q hs).add (planeData.sym_Q (card_compl8 hs))).smul _).sub (hx j),?_⟩
  intro i j
  apply sub_eq_zero.mp
  refine slice_linear univ 3 (by simp)
    (fun k => (V k * ((1/4 : ℝ) • T - X j)).trace - if k = j then 1 else 0) ?_ i (mem_univ _)
  intro t _ ht
  rw [sum_sub_distrib, ← trace_sum, ← Finset.sum_mul, Matrix.mul_sub, trace_sub,
    Matrix.mul_smul,trace_smul,trace_mul_comm _ (X j),hb j t ht,Finset.sum_mul, trace_sum]
  simp only [T,planeData.trace_C _ hs, sum_const,ht,nsmul_eq_mul,smul_eq_mul]
  by_cases hj : j ∈ t <;> norm_num [miss,hj]
end
end NLA.Statements.PF01.Eight
