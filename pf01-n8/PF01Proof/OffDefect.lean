import PF01Proof.Axis
import PF01Proof.Rigidity
namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
variable {p : Fin 8 → D} {a b : Family} {X Y : Fin 8 → Mat} {Z W T : Mat} {f g : Cut → ℝ}

/-- There is a positive definite matrix orthogonal to every difference of dual coordinates. -/
lemma Pair.pd_test (pairing : Pair a b) {U : Fin 8 → Mat}
    (hu : ∀ i (t : Cut), t.card = 4 → (U i * a t).trace = miss i t) :
    ∃ S : Mat, S.PosDef ∧ ∀ i j, ((U i - U j) * S).trace = 0 := by
  classical
  let A (s : Cut) := a s + a sᶜ
  let B := univ.filter (fun s : Cut => s.card = 4)
  have mem (s : Cut) : s ∈ B ↔ s.card = 4 := by simp [B]
  have ps (s : Cut) (hs : s ∈ B) : (A s).PosSemidef :=
    (pairing.psdA _ ((mem s).mp hs)).add (pairing.psdA _ (card_compl8 ((mem s).mp hs)))
  refine ⟨∑ s ∈ B, A s,?_,?_⟩
  · apply pd_of_kernel (posSemidef_sum B ps)
    intro x hx
    by_contra xn
    have kill (s : Cut) (hs : s.card = 4) : a s *ᵥ x = 0 := by
      have hm := (mem s).mpr hs
      rw [← add_sum_erase _ _ hm] at hx
      exact sum_kill (pairing.psdA _ hs) (pairing.psdA _ (card_compl8 hs))
        (sum_kill (ps s hm) (posSemidef_sum _ fun i hi => ps i (mem_erase.mp hi).2) hx)
    obtain ⟨L,hl,hb,hm⟩ := pairing.coords
    have hk (i) : L i *ᵥ x = 0 := by
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i)
      rw [← hc,sum_mulVec]
      exact sum_eq_zero fun j _ => by rw [smul_mulVec,kill _ j.property,smul_zero]
    have := kernel_bound L hl x xn hk (Pair.independent hb)
    simp at this
  intro i j
  rw [Matrix.mul_sum,trace_sum]
  apply sum_eq_zero
  intro s hs
  have ht := (mem s).mp hs
  have e (k) : (U k * A s).trace = 1 := by
    unfold A
    rw [Matrix.mul_add,trace_add,hu _ _ ht,hu _ _ (card_compl8 ht)]
    by_cases hk : k ∈ s <;> simp [miss,hk]
  rw [Matrix.sub_mul,trace_sub,e,e,sub_self]

/-- With positive definite total S, the defects P − P S⁻¹ P on good cuts have trivial common kernel.
-/
lemma defect_off (wide : Wide p) {S : Mat} (hSpd : S.PosDef) (hSdef : S = ∑ i, X i)
    (hXs : ∀ i, (X i).IsSymm) (hXl : LinearIndependent ℝ X)
    (hT : T.PosDef) (ho : ∀ i j, ((X i - X j) * T).trace = 0)
    (w : Vec) (hw : ∀ s, Good p s →
      ((∑ i ∈ s, X i) - (∑ i ∈ s, X i) * S⁻¹ * (∑ i ∈ s, X i)) *ᵥ w = 0) : w = 0 := by
  have hSpsd := hSpd.posSemidef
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
  have back (Y : Mat) : R0ᵀ * (Lᵀ * Y * L) * R0 = Y := by
    calc R0ᵀ * (Lᵀ * Y * L) * R0 = (R0ᵀ * Lᵀ) * Y * (L * R0) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hRtLt, hLR, Matrix.one_mul, Matrix.mul_one]
  have inj : Function.Injective fun v : Vec => v ᵥ* R0 := by
    intro v₁ v₂ he
    have e := congrArg (fun z => z ᵥ* L) he
    simpa only [vecMul_vecMul,hRL,vecMul_one] using e
  have pd : (R0 * T * R0ᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hT.mul_mul_conjTranspose_same (B := R0) inj
  have e : R0 *ᵥ w = 0 := by
    refine full_defect V ?_ ?_ ?_ _ pd ?_ _ ?_
    · intro i
      unfold IsSymm
      simp only [V, transpose_mul, transpose_transpose, (hXs _).eq, Matrix.mul_assoc]
    · apply Fintype.linearIndependent_iff.mpr
      intro g hg
      apply Fintype.linearIndependent_iff.mp hXl g
      have e := congrArg (fun Y => R0ᵀ * Y * R0) hg
      simp only [V, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back,
        Matrix.mul_zero, Matrix.zero_mul] at e
      exact e
    · calc ∑ i, V i = Lᵀ * S * L := by
            simp only [V, hSdef, Finset.mul_sum, Finset.sum_mul]
        _ = (Lᵀ * R0ᵀ) * (R0 * L) := by rw [hR0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLtRt, hRL, Matrix.one_mul]
    · intro i j
      have e : (V i - V j) * (R0 * T * R0ᵀ) =
          Lᵀ * ((X i - X j) * T) * R0ᵀ := by
        unfold V
        rw [← Matrix.sub_mul,← Matrix.mul_sub]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc L R0,hLR,Matrix.one_mul]
      rw [e,trace_mul_cycle,← Matrix.mul_assoc,hRtLt,Matrix.one_mul,ho]
    · intro s hs
      apply cube_continue ℝ p wide.total wide.large V (fun A => defect A *ᵥ (R0 *ᵥ w)) _ _ s hs
      · intro x y z q
        have he := congrArg (fun A : Mat => A *ᵥ (R0 *ᵥ w)) (cube x y z q)
        simpa only [sub_mulVec,add_mulVec,zero_mulVec] using he
      intro t ht hn
      let A := ∑ i ∈ t, X i
      have he : ∑ i ∈ t, V i = Lᵀ * A * L := by simp only [V,A,Finset.sum_mul,Finset.mul_sum]
      have hLL : L * Lᵀ = S⁻¹ := by
        apply hSpd.isUnit.mul_left_cancel
        rw [mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSpd.isUnit),
          hR0,Matrix.mul_assoc,← Matrix.mul_assoc R0,hRL,Matrix.one_mul,hRtLt]
      have ed : defect (Lᵀ * A * L) = Lᵀ * (A - A * S⁻¹ * A) * L := by
        rw [← hLL]
        simp only [defect,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      rw [he,ed,mulVec_mulVec,Matrix.mul_assoc _ L,hLR,Matrix.mul_one,← mulVec_mulVec,
        show (A - A * S⁻¹ * A) *ᵥ w = 0 from hw _ ⟨ht,hn⟩,mulVec_zero]
  have he := congrArg (fun y => L *ᵥ y) e
  simpa only [mulVec_mulVec,hLR,one_mulVec,mulVec_zero] using he
end
end NLA.Statements.PF01.Eight
