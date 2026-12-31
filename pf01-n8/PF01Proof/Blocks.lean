import PF01Proof.Ranks
import PF01Proof.Comm
import PF01Proof.RankTwo
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The first-span matrices sending ker Z into ker W. -/
def blocks (a : Family) (Z W : Mat) : Submodule ℝ Mat where
  carrier := {P | P ∈ space a ∧ ∀ z : Vec, Z *ᵥ z = 0 → W *ᵥ (P *ᵥ z) = 0}
  zero_mem' := ⟨(space a).zero_mem,by simp⟩
  add_mem' := fun hp hq => ⟨(space a).add_mem hp.1 hq.1,fun z hz => by
    rw [add_mulVec,mulVec_add,hp.2 z hz,hq.2 z hz,add_zero]⟩
  smul_mem' := fun c P hp => ⟨(space a).smul_mem c hp.1,fun z hz => by
    rw [smul_mulVec,mulVec_smul,hp.2 z hz,smul_zero]⟩

/-- A singular axis has nullity one or two. -/
lemma singular_cases (pairing : Pair a b) (rowAxis : Axis a b X Z f) (hz : ¬ IsUnit Z) :
    finrank ℝ (nulls Z) = 1 ∨ finrank ℝ (nulls Z) = 2 := by
  have det : Z.det = 0 := by
    by_contra he
    exact hz ((Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr he))
  obtain ⟨z,zn,hz'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  have ne : finrank ℝ (nulls Z) ≠ 0 := by
    intro e
    have hm : z ∈ nulls Z := hz'
    rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at hm
    exact zn hm
  have := Axis.null_bound pairing rowAxis
  omega

/-- Under singularity and nonzero compression the kernel restriction leaves at most six dimensions in
the first span. -/
lemma blocks_bound (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hz : ¬ IsUnit Z) (hn : Z*W*Z ≠ 0) : finrank ℝ (blocks a Z W) ≤ 6 := by
  let U := blocks a Z W
  have hs : ∀ P ∈ U, P.IsSymm := fun _ hp => pairing.sym hp.1
  have ht : ∀ P ∈ U, (W*P).trace = 0 := fun _ hp => Pair.ortho colAxis.ext hp.1
  have hw : ∀ P ∈ U, ∀ z : Vec, Z *ᵥ z = 0 → W *ᵥ (P *ᵥ z) = 0 := fun _ hp => hp.2
  rcases singular_cases pairing rowAxis hz with d|d
  · have ne : nulls Z ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at d; contradiction
    obtain ⟨z,hz',zn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have e := eval_one_dim hs (fun P hp => hw P hp z hz')
    rw [← equal_null pairing rowAxis colAxis,d] at e
    have lt : (U ⊓ vanishing z : Submodule ℝ Mat) < vanishing z := by
      refine lt_of_le_not_ge inf_le_right ?_
      intro rev
      obtain ⟨P,hp,hk,nt⟩ := trace_test (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1) hn
      exact nt (ht _ (rev (show P ∈ vanishing z from ⟨hp,hk z hz'⟩)).1)
    have bnd := (Submodule.finrank_lt_finrank_of_lt lt).trans_le (vanishing_bound zn)
    exact e.trans (Nat.add_le_add_left (Nat.le_of_lt_succ bnd) 1)
  · exact (rank_two_bound (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1) d
      ((equal_null pairing rowAxis colAxis).symm.trans d) hn hs ht hw).trans (by decide)

/-- Modulo the kernel-preserving subspace the coefficients form a wide configuration. -/
lemma wide_blocks (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (hz : ¬ IsUnit Z) (hn : Z*W*Z ≠ 0)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) :
    Wide (fun i => (blocks a Z W).mkQ (X i)) := by
  let U := blocks a Z W
  let p := fun i => U.mkQ (X i)
  have hz' : Z ∈ U := ⟨rowAxis.ext.1,fun z e => by rw [e,mulVec_zero]⟩
  have ht : ∑ i, p i = 0 := by
    unfold p
    rw [← map_sum]
    exact (Submodule.Quotient.mk_eq_zero U).mpr
      ⟨rowAxis.total_mem,fun _ e => first_kernel pairing rowAxis colAxis d e⟩
  refine ⟨ht,?_⟩
  let V := diffs ℝ p univ
  have each (i : Fin 8) : p i ∈ V := by
    have hm : ∑ j, (p i - p j) ∈ V :=
      V.sum_mem fun j _ => diff_mem p (mem_univ i) (mem_univ j)
    rw [sum_sub_distrib,ht,sub_zero,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ] at hm
    have := V.smul_mem (↑(8:ℕ) : ℝ)⁻¹ hm
    rwa [inv_smul_smul₀ (by norm_num : (↑(8:ℕ) : ℝ) ≠ 0)] at this
  let F := U.mkQ.domRestrict (space a)
  have ir : LinearMap.range F ≤ V := by
    unfold F
    rw [LinearMap.range_domRestrict]
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change U.mkQ (a s.val) ∈ V
    have he : U.mkQ Z = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hz'
    rw [rowAxis.rep _ s.property,map_add,map_sum,map_smul,he,smul_zero,add_zero]
    exact V.sum_mem (fun i _ => each i)
  have ik : (LinearMap.ker F).map (space a).subtype ≤ U := by
    rintro _ ⟨P,hp,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero U).mp hp
  have hk := (Submodule.finrank_mono ik).trans (blocks_bound pairing rowAxis colAxis hz hn)
  rw [Submodule.finrank_map_subtype_eq] at hk
  have e := F.finrank_range_add_finrank_ker
  change finrank ℝ (space a) = 9 at rowDim
  rw [rowDim] at e
  exact le_trans (show 3 ≤ finrank ℝ (LinearMap.range F) by omega) (Submodule.finrank_mono ir)

/-- A good cut in the block quotient has a row failing to send ker Z into ker W. -/
lemma block_witness (rowAxis : Axis a b X Z f) {s : Cut}
    (hs : Good (fun i => (blocks a Z W).mkQ (X i)) s) :
    ∃ z : Vec, Z *ᵥ z = 0 ∧ W *ᵥ (a s *ᵥ z) ≠ 0 := by
  by_contra! hn
  apply hs.2
  rw [← map_sum]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(space a).sum_mem (fun i _ => rowAxis.mem i),fun z hz => ?_⟩
  rw [← rowAxis.action hz hs.1,hn z hz]

end
end NLA.Statements.PF01.Eight
