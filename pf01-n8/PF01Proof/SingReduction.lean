import PF01Proof.Invertible
import PF01Proof.Blocks
import PF01Proof.Aligned
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- In the rank-three case the first projection has dimension at most five. -/
lemma first_three (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (nulls Z) = 1) :
    finrank ℝ (firstSpace a b Z W) ≤ 5 :=
  rank_three_bound (pairing.sym rowAxis.ext.1) (Pair.ortho rowAxis.ext colAxis.ext.1)
    d ((equal_null pairing rowAxis colAxis).symm.trans d) (first_sol pairing rowAxis colAxis)
    (fun _ hp _ hz => first_zero pairing rowAxis colAxis hz hp)

/-- For singular Z with nonzero compression the first projection has dimension at most five. -/
lemma first_small (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hz : ¬ IsUnit Z) (hn : Z*W*Z ≠ 0) :
    finrank ℝ (firstSpace a b Z W) ≤ 5 := by
  rcases singular_cases pairing rowAxis hz with d|d
  · exact first_three pairing rowAxis colAxis d
  exact rank_two_bound (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1)
    d ((equal_null pairing rowAxis colAxis).symm.trans d) hn (fun _ hp => first_symm pairing hp)
    (fun _ hp => first_trace colAxis hp) (fun _ hp _ he => first_zero pairing rowAxis colAxis he hp)

/-- For a singular direction the compression ZWZ vanishes. -/
theorem compression_zero (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (hz : ¬ IsUnit Z) : Z*W*Z = 0 := by
  by_contra hn
  have da := first_small pairing rowAxis colAxis hz hn
  have db := first_small pairing.flip colAxis rowAxis (fun hw => hz (unit_of_unit pairing rowAxis colAxis hw))
    (reverse_nonzero pairing rowAxis colAxis da hn)
  obtain ⟨L,dl,T,ht⟩ := first_fixed pairing rowAxis colAxis da
  obtain ⟨K,dk,S,hs⟩ := first_fixed pairing.flip colAxis rowAxis db
  have hp := wide_blocks pairing rowAxis colAxis rowDim hz hn da
  refine pairing.no_fixed (S := S) (T := T) hp ?_ ?_
  · intro s good
    obtain ⟨z,hz',ne⟩ := block_witness rowAxis good
    have hw := first_kernel pairing rowAxis colAxis da hz'
    have nz : Z *ᵥ (b sᶜ *ᵥ ((∑ i, X i) *ᵥ z)) ≠ 0 := by
      rw [continue_null pairing rowAxis colAxis (wide_center _ dl) ht hz' (card_compl8 good.1),compl_compl]
      exact fun e => ne (fixed_reflect pairing rowAxis colAxis (wide_center _ dl) ht db e)
    have eq := fixed_at_action pairing.flip colAxis rowAxis (wide_center _ dk) hs hw (card_compl8 good.1) nz
    rwa [compl_compl,add_comm] at eq
  · intro s good
    obtain ⟨z,hz',ne⟩ := block_witness rowAxis good
    exact fixed_at_action pairing rowAxis colAxis (wide_center _ dl) ht hz' good.1 ne

/-- Singular directions have nullity exactly two. -/
theorem null_two (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (hz : ¬ IsUnit Z) : finrank ℝ (nulls Z) = 2 := by
  rcases singular_cases pairing rowAxis hz with d|d
  · apply False.elim
    apply rank_three_nonzero d ((equal_null pairing rowAxis colAxis).symm.trans d)
    rintro _ ⟨x,rfl⟩
    change (Z*W) *ᵥ (Z *ᵥ x) = 0
    rw [mulVec_mulVec,compression_zero pairing rowAxis colAxis rowDim hz,zero_mulVec]
  exact d

/-- Under the vanishing compressions and rank conditions the product has rank at most one. -/
lemma product_dim (hs : Z.IsSymm) (ht : W.IsSymm)
    (zNullity : finrank ℝ (nulls Z) = 2) (he : W*Z*W = 0) :
    finrank ℝ (LinearMap.range (Z*W).mulVecLin) ≤ 1 := by
  let U := LinearMap.range (Z*W).mulVecLin
  have inc : U ≤ LinearMap.range Z.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact ⟨W *ᵥ x,mulVec_mulVec x Z W⟩
  by_contra! b
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    have aux := null_rank Z
    rw [zNullity] at aux
    exact (Nat.le_of_add_le_add_right (show _ + 2 ≤ 2 + 2 from aux.le)).trans b)
  have e : W*Z = 0 := by
    apply Matrix.mulVec_injective
    funext x
    have hm : Z *ᵥ x ∈ U := by rw [eq]; exact ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hm
    change (Z*W) *ᵥ y = Z *ᵥ x at hy
    rw [← mulVec_mulVec,← hy,mulVec_mulVec,← Matrix.mul_assoc,he,zero_mulVec,zero_mulVec]
  have ee := congrArg transpose e
  rw [transpose_mul,hs.eq,ht.eq,transpose_zero] at ee
  rw [ee] at b
  have er : LinearMap.range (0 : Mat).mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact zero_mulVec x
  rw [er,finrank_bot] at b
  contradiction

/-- Singular directions both have rank two, both compressions vanish and the product has rank at most
one. -/
theorem singular_reduction (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (hz : ¬ IsUnit Z) :
    finrank ℝ (nulls Z) = 2 ∧ finrank ℝ (nulls W) = 2 ∧
    Z*W*Z = 0 ∧ W*Z*W = 0 ∧ finrank ℝ (LinearMap.range (Z*W).mulVecLin) ≤ 1 := by
  have d := null_two pairing rowAxis colAxis rowDim hz
  have e := compression_zero pairing.flip colAxis rowAxis colDim (fun hw => hz (unit_of_unit pairing rowAxis colAxis hw))
  exact ⟨d,(equal_null pairing rowAxis colAxis).symm.trans d,compression_zero pairing rowAxis colAxis rowDim hz,e,
    product_dim (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1) d e⟩

end
end NLA.Statements.PF01.Eight
