import PF01Proof.Dimensions
import PF01Proof.Rigidity
import PF01Proof.Cube
import PF01Proof.Proportional

namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

/-- Normalized row coefficients and dual PSD columns without any collinearity hypothesis. -/
structure Plane (V : Fin 8 → Mat) (Q : Finset (Fin 8) → Mat) : Prop where
  symm : ∀ i, (V i).IsSymm
  total : ∑ i, V i = 1
  indep : LinearIndependent ℝ V
  psdP : ∀ s : Finset (Fin 8), s.card = 4 → (∑ i ∈ s, V i).PosSemidef
  psdQ : ∀ t : Finset (Fin 8), t.card = 4 → (Q t).PosSemidef
  pair : ∀ i (t : Finset (Fin 8)), t.card = 4 → (V i * Q t).trace = miss i t
namespace Plane

variable {V : Fin 8 → Mat} {Q : Finset (Fin 8) → Mat}

/-- Complementary row sums add to the identity. -/
lemma P_compl (planeData : Plane V Q) (t : Finset (Fin 8)) :
    ∑ i ∈ tᶜ, V i = 1 - ∑ i ∈ t, V i := by
  rw [← planeData.total, ← sum_add_sum_compl t V]
  abel

/-- A row sum and its identically indexed column have zero trace pairing. -/
lemma trace_self (planeData : Plane V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    ((∑ i ∈ t, V i) * Q t).trace = 0 := by
  rw [Finset.sum_mul, trace_sum]
  apply sum_eq_zero
  intro i hi
  simp only [planeData.pair i t cutSizeT, miss, hi, ↓reduceIte]

/-- The row defect annihilates the corresponding complementary column sum. -/
lemma defect_C (planeData : Plane V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    defect (∑ i ∈ t, V i) * (Q t + Q tᶜ) = 0 := by
  have hc := card_compl8 cutSizeT
  exact defect_kills_sum (planeData.psdP t cutSizeT) (by rw [← planeData.P_compl]; exact planeData.psdP _ hc) (planeData.psdQ t cutSizeT)
    (planeData.psdQ _ hc) (planeData.trace_self cutSizeT) (by rw [← planeData.P_compl]; exact planeData.trace_self hc)

/-- Each row coefficient pairs to one with every complementary column sum. -/
lemma trace_C (planeData : Plane V Q) (i : Fin 8) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    (V i * (Q t + Q tᶜ)).trace = 1 := by
  rw [Matrix.mul_add, trace_add, planeData.pair i t cutSizeT, planeData.pair i _ (card_compl8 cutSizeT)]
  by_cases hi : i ∈ t <;> simp [miss, hi]

/-- The column at each four-set is symmetric. -/
lemma sym_Q (planeData : Plane V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) : (Q t).IsSymm :=
  (planeData.psdQ t cutSizeT).isHermitian.isSymm

/-- Each complementary column sum is positive semidefinite. -/
lemma psd_C (planeData : Plane V Q) {t : Finset (Fin 8)} (cutSizeT : t.card = 4) :
    (Q t + Q tᶜ).PosSemidef :=
  (planeData.psdQ t cutSizeT).add (planeData.psdQ _ (card_compl8 cutSizeT))

/-- Multiplying a complementary column sum by the corresponding row gives the complementary column. -/
lemma split_product (planeData : Plane V Q) {s : Cut} (cutSize : s.card = 4) :
    (∑ i ∈ s, V i) * (Q s + Q sᶜ) = Q sᶜ := by
  have a := product_zero (planeData.psdP _ cutSize) (planeData.psdQ _ cutSize) (planeData.trace_self cutSize)
  have hc := card_compl8 cutSize
  have b := product_zero (planeData.psdP _ hc) (planeData.psdQ _ hc) (planeData.trace_self hc)
  rw [planeData.P_compl, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at b
  rw [Matrix.mul_add,a,zero_add,← b]

variable {K E : Type} [Field K] [CharZero K] [AddCommGroup E]
  [Module K E] [FiniteDimensional K E]
/-- On the good cuts of a wide configuration the column sums have trivial common kernel. -/
lemma no_kernel_off (planeData : Plane V Q) (p : Fin 8 → E)
    (hp : ∑ i, p i = 0) (big : 3 ≤ finrank K (diffs K p univ)) (x : Fin 4 → ℝ)
    (hx : ∀ t : Finset (Fin 8), t.card = 4 → ∑ i ∈ t, p i ≠ 0 → Q t *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hxx : x ⬝ᵥ x ≠ 0 := fun h0 => hne (dotProduct_self_eq_zero.mp h0)
  set Pr : Mat := (1 : Mat) - (x ⬝ᵥ x)⁻¹ • vecMulVec x x with hPr
  have hPs : Prᵀ = Pr := by
    rw [hPr, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec]
  have hPx : Pr *ᵥ x = 0 := by
    rw [hPr, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i
    simp [hxx]
  have hQP (t : Finset (Fin 8)) (ht : t.card = 4) (nt : ∑ i ∈ t, p i ≠ 0) : Q t * Pr = Q t := by
    rw [hPr, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hx t ht nt]
    simp
  have hPQ (t : Finset (Fin 8)) (ht : t.card = 4) (nt : ∑ i ∈ t, p i ≠ 0) : Pr * Q t = Q t := by
    have e := congrArg transpose (hQP t ht nt)
    rwa [transpose_mul, hPs, (planeData.sym_Q ht).eq] at e
  let V' : Fin 8 → Mat := fun i => Pr * V i * Pr
  have hV's (i : Fin 8) : (V' i).IsSymm := by
    unfold IsSymm
    simp only [V', transpose_mul, hPs, (planeData.symm i).eq, Matrix.mul_assoc]
  have hV'k (i : Fin 8) : V' i *ᵥ x = 0 := by
    simp only [V', ← mulVec_mulVec, hPx, mulVec_zero]
  have hnl : ¬ LinearIndependent ℝ V' := by
    intro hl
    have := kernel_bound V' hV's x hne hV'k hl
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnl
  have tr (t : Finset (Fin 8)) (ht : t.card = 4) (nt : ∑ i ∈ t, p i ≠ 0) : ∑ i, g i * miss i t = 0 := by
    have e : ((∑ i, g i • V' i) * Q t).trace = 0 := by rw [hg, Matrix.zero_mul, trace_zero]
    rw [Finset.sum_mul, trace_sum] at e
    rw [← e]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← planeData.pair i t ht]
    congr 1
    have e1 : Pr * V i * Pr * Q t = Pr * (V i * Pr * Q t) := by simp only [Matrix.mul_assoc]
    have e2 : V i * Pr * Q t * Pr = V i * Q t := by
      rw [Matrix.mul_assoc (V i * Pr), hQP t ht nt, Matrix.mul_assoc, hPQ t ht nt]
    simp only [V']
    rw [e1, trace_mul_comm Pr, e2]
  apply hi0
  refine slice_linear univ 3 (by simp) g ?_ i0 (mem_univ _)
  intro s _ hs
  apply cube_continue K p hp (fun U hm => big.trans (Submodule.finrank_mono
    (diffs_le 0 fun i _ => U.sub_mem (hm i) (hm 0)))) g id _ _ s hs
  · intros
    simp only [id]
    abel
  · intro t ht hn
    have nz : ∑ i ∈ tᶜ, p i ≠ 0 := by
      intro he
      apply hn
      have he' := sum_add_sum_compl t p
      rwa [he, add_zero, hp] at he'
    have he := tr tᶜ (card_compl8 ht) nz
    rwa [sum_miss_compl] at he

/-- Constant action of the column sums on a vector over all good cuts forces the vector to vanish. -/
theorem no_constant_action (planeData : Plane V Q) (p : Fin 8 → E) (hp : ∑ i, p i = 0)
    (big : 3 ≤ finrank K (diffs K p univ)) (x w : Vec)
    (hc : ∀ s : Cut, s.card = 4 → ∑ i ∈ s, p i ≠ 0 → (Q s + Q sᶜ) *ᵥ x = w) : x = 0 := by
  classical
  let F (s : Cut) := Q s + Q sᶜ
  let B := univ.filter (fun s : Cut => s.card = 4 ∧ ∑ i ∈ s, p i ≠ 0)
  have mem (s : Cut) : s ∈ B ↔ s.card = 4 ∧ ∑ i ∈ s, p i ≠ 0 := by simp [B]
  have ps (s : Cut) (hs : s ∈ B) : (F s).PosSemidef := planeData.psd_C ((mem _).mp hs).1
  have pd : (∑ s ∈ B, F s).PosDef := by
    apply pd_of_kernel (posSemidef_sum B ps)
    intro v hv
    apply planeData.no_kernel_off p hp big
    intro t ht hn
    have hm := (mem t).mpr ⟨ht,hn⟩
    rw [← add_sum_erase _ _ hm] at hv
    have hh := sum_kill (ps t hm) (posSemidef_sum _ (fun s hs => ps s (mem_erase.mp hs).2)) hv
    exact sum_kill (planeData.psdQ _ ht) (planeData.psdQ _ (card_compl8 ht)) hh
  have wz : w = 0 := by
    apply full_defect V planeData.symm planeData.indep planeData.total _ pd
    · intro i j
      rw [Matrix.mul_sum, trace_sum]
      apply sum_eq_zero
      intro s hs
      have h4 := ((mem s).mp hs).1
      unfold F
      rw [Matrix.sub_mul,trace_sub,planeData.trace_C i h4,planeData.trace_C j h4,sub_self]
    · intro t ht
      apply cube_continue K p hp (fun U hm => big.trans (Submodule.finrank_mono
        (diffs_le 0 fun i _ => U.sub_mem (hm i) (hm 0)))) V (fun A => defect A *ᵥ w) _ _ t ht
      · intro a b c d
        have he := congrArg (fun A : Mat => A *ᵥ w) (cube a b c d)
        simpa only [sub_mulVec,add_mulVec,zero_mulVec] using he
      · intro s hs hn
        rw [← hc s hs hn,mulVec_mulVec,planeData.defect_C hs,zero_mulVec]
  apply planeData.no_kernel_off p hp big
  intro t ht hn
  exact sum_kill (planeData.psdQ _ ht) (planeData.psdQ _ (card_compl8 ht)) ((hc t ht hn).trans wz)

end Plane
end
end NLA.Statements.PF01.Eight
