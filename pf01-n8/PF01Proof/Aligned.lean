import PF01Proof.Ranks
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- Under the projection bound the coefficient total maps ker Z onto ker W. -/
lemma null_onto (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) {w : Vec} (hw : W *ᵥ w = 0) :
    ∃ z : Vec, Z *ᵥ z = 0 ∧ (∑ i, X i) *ᵥ z = w := by
  let F := (∑ i, X i).mulVecLin.restrict (p := nulls Z) (q := nulls W)
    (fun _ hx => first_kernel pairing rowAxis colAxis d hx)
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    exact Subtype.ext (Axis.total_inj pairing rowAxis z.property (congrArg Subtype.val hz))
  have eq : LinearMap.range F = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,LinearMap.finrank_range_of_inj hi]
    exact (equal_null pairing rowAxis colAxis).ge
  obtain ⟨z,hz⟩ := LinearMap.range_eq_top.mp eq ⟨w,hw⟩
  exact ⟨z.val,z.property,congrArg Subtype.val hz⟩

/-- Nonzero compression in one direction forces nonzero compression in the other under the singular
hypotheses. -/
lemma reverse_nonzero (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) (hn : Z*W*Z ≠ 0) : W*Z*W ≠ 0 := by
  intro he
  have eq : Z*W = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [zero_mulVec]
    have hw : W *ᵥ ((Z*W) *ᵥ x) = 0 := by
      rw [mulVec_mulVec,← Matrix.mul_assoc,he,zero_mulVec]
    obtain ⟨z,hz,ez⟩ := null_onto pairing rowAxis colAxis d hw
    obtain ⟨s,hs⟩ : ∃ s : Cut, s.card = 4 := ⟨{0,1,2,3},by decide⟩
    have e : z ⬝ᵥ ((a s + a sᶜ) *ᵥ z) = 0 := by
      rw [rowAxis.sum_action hz hs,ez,← mulVec_mulVec,(pairing.sym rowAxis.ext.1).dotProduct_mulVec_comm,hz,
        dotProduct_zero]
    rw [← ez,← rowAxis.sum_action hz hs]
    exact quad_zero ((pairing.psdA _ hs).add (pairing.psdA _ (card_compl8 hs))) e
  exact hn (by rw [eq,Matrix.zero_mul])

variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
variable {p : Fin 8 → D} {T : Mat}

/-- The transport identity on kernel vectors continues from good cuts to all cuts. -/
lemma continue_null (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wide : Wide p) (colFixed : FixedSum p b T) {z : Vec} (hz : Z *ᵥ z = 0)
    {s : Cut} (cutSize : s.card = 4) :
    b s *ᵥ ((∑ i, X i) *ᵥ z) = T *ᵥ (a sᶜ *ᵥ z) := by
  let w := (∑ i, X i) *ᵥ z
  have hw : W *ᵥ w = 0 := pairing.singular_kernel rowAxis colAxis wide colFixed hz
  let r := fun i => Y i *ᵥ w + T *ᵥ (X i *ᵥ z) - (1/4 : ℝ) • (T *ᵥ w)
  have eq (t : Cut) (ht : t.card = 4) :
      ∑ i ∈ t, r i = b t *ᵥ w - T *ᵥ (a tᶜ *ᵥ z) := by
    have ew : w = a t *ᵥ z + a tᶜ *ᵥ z := by
      rw [← add_mulVec,rowAxis.sum_action hz ht]
    unfold r
    rw [sum_sub_distrib,sum_add_distrib,← sum_mulVec,← colAxis.action hw ht,← mulVec_sum,
      ← sum_mulVec,← rowAxis.action hz ht,sum_const,ht,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,one_smul]
    rw [ew,mulVec_add T]
    abel
  have er : ∀ i, r i = 0 := by
    apply wide.detect
    intro t ht
    rw [eq t ht.1]
    exact sub_eq_zero.mpr (pairing.singular_action rowAxis colFixed hz ht)
  apply sub_eq_zero.mp
  rw [← eq s cutSize]
  exact sum_eq_zero (fun i _ => er i)

/-- The complementary sum equals T wherever the axis acts nontrivially on the tested vector. -/
lemma fixed_at_action (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wide : Wide p) (colFixed : FixedSum p b T) {z : Vec} (hz : Z *ᵥ z = 0)
    {s : Cut} (cutSize : s.card = 4) (hn : W *ᵥ (a s *ᵥ z) ≠ 0) :
    b s + b sᶜ = T := by
  obtain ⟨t,ht⟩ := wide.exists_good
  have e := continue_null pairing rowAxis colAxis wide colFixed hz (card_compl8 cutSize)
  rw [compl_compl,← rowAxis.sum_action hz (card_compl8 cutSize),mulVec_mulVec,pairing.flip.cross (card_compl8 cutSize),
    compl_compl,add_comm (b sᶜ),← mulVec_mulVec,← colFixed t ht,colAxis.sums cutSize,colAxis.sums ht.1,
    add_mulVec,add_mulVec,smul_mulVec,smul_mulVec] at e
  have he : offset g s = offset g t := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (by rw [sub_smul,add_left_cancel e,sub_self] :
      (offset g s - offset g t) • (W *ᵥ (a s *ᵥ z)) = 0)).resolve_right hn
  rw [← colFixed t ht,colAxis.sums cutSize,colAxis.sums ht.1,he]

/-- Under the reverse projection bound, Tx in ker Z implies x in ker W. -/
lemma fixed_reflect (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wide : Wide p) (colFixed : FixedSum p b T)
    (d : finrank ℝ (firstSpace b a W Z) ≤ 5)
    {x : Vec} (hx : Z *ᵥ (T *ᵥ x) = 0) : W *ᵥ x = 0 := by
  obtain ⟨w,hw,ew⟩ := null_onto pairing.flip colAxis rowAxis d hx
  obtain ⟨s,hs⟩ := wide.exists_good
  have eq : T *ᵥ w = T *ᵥ x := by
    exact (congrArg (fun A : Mat => A *ᵥ w) (colFixed s hs).symm).trans ((colAxis.sum_action hw hs.1).trans ew)
  rwa [← mulVec_injective_of_isUnit (pairing.flip.fixed_pd wide colFixed).isUnit eq]

end
end NLA.Statements.PF01.Eight
