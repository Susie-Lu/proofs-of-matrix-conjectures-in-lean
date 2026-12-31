import PF01Proof.OffDefect
namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
variable {p : Fin 8 → D} {a b : Family} {X Y : Fin 8 → Mat} {Z W T : Mat} {f g : Cut → ℝ}

/-- On a kernel vector of the axis the correction term disappears. -/
lemma Axis.action {z : Vec} (rowAxis : Axis a b X Z f) (hz : Z *ᵥ z = 0)
    {s : Cut} (cutSize : s.card = 4) : a s *ᵥ z = (∑ i ∈ s, X i) *ᵥ z := by
  rw [rowAxis.rep s cutSize,add_mulVec,smul_mulVec,hz,smul_zero,add_zero]

/-- On a kernel vector of the axis each complementary sum acts as the coefficient total. -/
lemma Axis.sum_action {z : Vec} (rowAxis : Axis a b X Z f) (hz : Z *ᵥ z = 0)
    {s : Cut} (cutSize : s.card = 4) : (a s + a sᶜ) *ᵥ z = (∑ i, X i) *ᵥ z := by
  rw [rowAxis.sums cutSize,add_mulVec,smul_mulVec,hz,smul_zero,add_zero]

omit [Module ℝ D] [FiniteDimensional ℝ D] in
/-- With fixed opposite sum T, the opposite factor acts on the transported kernel vector by T times
the complementary row. -/
lemma Pair.singular_action (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colFixed : FixedSum p b T)
    {z : Vec} (hz : Z *ᵥ z = 0) {s : Cut} (hs : Good p s) :
    b s *ᵥ ((∑ i, X i) *ᵥ z) = T *ᵥ (a sᶜ *ᵥ z) := by
  rw [← rowAxis.sum_action hz hs.1,mulVec_mulVec,pairing.flip.cross hs.1,colFixed _ hs,← mulVec_mulVec]

omit [Module ℝ D] [FiniteDimensional ℝ D] in
/-- Failure of kernel transport makes the opposite corrections linear on good cuts. -/
lemma Pair.singular_correct (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colFixed : FixedSum p b T) {z : Vec} (hz : Z *ᵥ z = 0)
    (hn : W *ᵥ ((∑ i, X i) *ᵥ z) ≠ 0) :
    ∃ c : Fin 8 → ℝ, ∀ s, Good p s → g s = ∑ i ∈ s, c i := by
  let S := ∑ i, X i
  let w := S *ᵥ z
  let H := W *ᵥ w
  obtain ⟨j,hj⟩ : ∃ j, H j ≠ 0 := by by_contra! e; exact hn (funext e)
  let B := fun i => (1/4 : ℝ) • S - X i
  let r := fun i => T * B i - Y i * S
  refine ⟨fun i => (r i *ᵥ z) j / H j,?_⟩
  intro s hs
  have e : ∑ i ∈ s, B i = ∑ i ∈ sᶜ, X i := by
    unfold B
    rw [sum_sub_distrib,sum_const,hs.1,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,one_smul]
    unfold S
    rw [← sum_add_sum_compl s X]
    abel
  have eq : g s • H = (∑ i ∈ s, r i) *ᵥ z := by
    have he : b s *ᵥ w = T *ᵥ (a sᶜ *ᵥ z) := pairing.singular_action rowAxis colFixed hz hs
    rw [colAxis.rep s hs.1,add_mulVec,smul_mulVec,rowAxis.action hz (card_compl8 hs.1)] at he
    unfold r
    rw [sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,e,sub_mulVec,
      ← mulVec_mulVec,← mulVec_mulVec,← he,add_sub_cancel_left]
  rw [← Finset.sum_div,eq_div_iff hj,← Finset.sum_apply,← sum_mulVec]
  exact congrFun eq j

/-- With the opposite sum fixed on good cuts the coefficient total sends ker Z into ker W. -/
theorem Pair.singular_kernel (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wide : Wide p) (colFixed : FixedSum p b T) {z : Vec} (hz : Z *ᵥ z = 0) :
    W *ᵥ ((∑ i, X i) *ᵥ z) = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := pairing.singular_correct rowAxis colAxis colFixed hz hn
  let U := fun i => Y i + c i • W
  have sym (i) : (U i).IsSymm :=
    (pairing.flip.sym (colAxis.mem i)).add ((pairing.flip.sym colAxis.ext.1).smul _)
  have coord (i) (s : Cut) (hs : s.card = 4) : (U i * a s).trace = miss i s := by
    unfold U
    rw [Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,colAxis.ext.2 _ hs,smul_zero,
      add_zero,colAxis.coord _ _ hs]
  have liftU (s) (hs : Good p s) : ∑ i ∈ s, U i = b s := by
    unfold U
    rw [sum_add_distrib,← Finset.sum_smul,← hc s hs,colAxis.rep _ hs.1]
  have sumU : T = ∑ i, U i := by
    obtain ⟨s,hs⟩ := wide.exists_good
    rw [← sum_add_sum_compl s U,liftU s hs,liftU _ (wide.compl hs),colFixed s hs]
  obtain ⟨A,hA,ho⟩ := pairing.pd_test coord
  let w := (∑ i, X i) *ᵥ z
  have pd := pairing.flip.fixed_pd wide colFixed
  have wz : w = 0 := by
    refine defect_off wide pd sumU sym (Pair.independent coord) hA ho w ?_
    intro s hs
    rw [liftU s hs,sub_mulVec,← mulVec_mulVec]
    have he : b s *ᵥ w = T *ᵥ (a sᶜ *ᵥ z) := pairing.singular_action rowAxis colFixed hz hs
    have he' : b s *ᵥ w = b s *ᵥ (a sᶜ *ᵥ z) := by
      unfold w
      rw [← rowAxis.sum_action hz hs.1,add_mulVec,mulVec_add,mulVec_mulVec,pairing.flip.zero_self hs.1,
        zero_mulVec,zero_add]
    rw [he,← mulVec_mulVec,mulVec_mulVec (a sᶜ *ᵥ z),nonsing_inv_mul T
      ((Matrix.isUnit_iff_isUnit_det T).mp pd.isUnit),one_mulVec,← he',← he,sub_self]
  exact hn (by change W *ᵥ w = 0; rw [wz,mulVec_zero])

end
end NLA.Statements.PF01.Eight
