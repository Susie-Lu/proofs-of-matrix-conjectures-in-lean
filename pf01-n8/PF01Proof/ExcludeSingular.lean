import PF01Proof.SingReduction
import PF01Proof.Joint
import PF01Proof.Orientation
import PF01Proof.Overlap
import PF01Proof.NotNested
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The support size and overlap conditions in the zero-product case contradict each other. -/
lemma sets_contradict {I J K : Cut} (di : I.card = 3) (dj : (J ∩ K).card = 0)
    (e : (I \ J).card ≤ 1) (f : (I \ K).card ≤ 1) : False := by
  have d1 := card_sdiff_add_card_inter I J
  have d2 := card_sdiff_add_card_inter I K
  have d3 := card_union_add_card_inter (I ∩ J) (I ∩ K)
  have d4 : ((I ∩ J) ∪ (I ∩ K)).card ≤ I.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have d5 : ((I ∩ J) ∩ (I ∩ K)).card ≤ (J ∩ K).card := by
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨(mem_inter.mp h1).2,(mem_inter.mp h2).2⟩
  omega

/-- Singular directions cannot have zero product. -/
theorem zero_impossible (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) (zNullity : finrank ℝ (nulls Z) = 2) (wNullity : finrank ℝ (nulls W) = 2)
    (e : Z*W = 0) : False := by
  have e' := congrArg transpose e
  rw [transpose_mul,(pairing.sym rowAxis.ext.1).eq,(pairing.flip.sym colAxis.ext.1).eq,transpose_zero] at e'
  obtain ⟨r,q,lr,ez⟩ := independent_dyad pairing rowAxis colAxis zNullity
  obtain ⟨c,d,lc,ew⟩ := independent_dyad pairing.flip colAxis rowAxis wNullity
  obtain ⟨hr,hq⟩ := dyad_killed lr ez e'
  obtain ⟨hc,hd⟩ := dyad_killed lc ew e
  have rn : r ≠ 0 := lr.ne_zero 0
  have qn : q ≠ 0 := lr.ne_zero 1
  have cn : c ≠ 0 := lc.ne_zero 0
  have dn : d ≠ 0 := lc.ne_zero 1
  obtain ⟨z,I,hi⟩ := active_action pairing rowAxis colAxis ew cn hd
  obtain ⟨z',I',hi'⟩ := active_action pairing rowAxis colAxis (ew.trans (dyad_comm _ _)) dn hc
  obtain ⟨w,J,hj⟩ := active_action pairing.flip colAxis rowAxis ez rn hq
  obtain ⟨w',K,hk⟩ := active_action pairing.flip colAxis rowAxis (ez.trans (dyad_comm _ _)) qn hr
  exact sets_contradict (joint_sets pairing rowAxis colAxis lc hc hd hi' hi).2.1
    (joint_sets pairing.flip colAxis rowAxis lr hr hq hk hj).2.2
    (overlap pairing rowAxis colAxis colDim (ez.trans (dyad_comm _ _)) rn hd hr hi hk)
    (overlap pairing rowAxis colAxis colDim ez qn hd hq hi hj)

/-- Singular directions with vanishing compressions cannot have nonzero product. -/
theorem nonzero_impossible (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9)
    (zNullity : finrank ℝ (nulls Z) = 2) (wNullity : finrank ℝ (nulls W) = 2)
    (ez : Z*W*Z = 0) (ew : W*Z*W = 0) (hn : Z*W ≠ 0) : False := by
  obtain ⟨r,q,c,d,rn,qn,cn,dn,z,w,hq,hd,cr,dq⟩ :=
    oriented (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1) zNullity wNullity ez ew hn
  obtain ⟨_,_,hi⟩ := active_action pairing rowAxis colAxis w cn hd
  obtain ⟨_,_,hj⟩ := active_action pairing.flip colAxis rowAxis z rn hq
  exact not_nested pairing rowAxis colAxis rowDim w dn hd hq hi hj dq
    (nested pairing rowAxis colAxis colDim z w qn hd hq hi hj (by rw [cr]; exact one_ne_zero))

/-- Both nine-dimensional spans force the first direction to be invertible. -/
theorem axis_unit (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) : IsUnit Z := by
  by_contra hn
  obtain ⟨dz,dw,ez,ew,_⟩ := singular_reduction pairing rowAxis colAxis rowDim colDim hn
  by_cases he : Z*W = 0
  · exact zero_impossible pairing rowAxis colAxis colDim dz dw he
  exact nonzero_impossible pairing rowAxis colAxis rowDim colDim dz dw ez ew he

/-- The trace-zero condition forces the large eigenspace of ZW to have dimension exactly three. -/
theorem triple_exact (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hw : IsUnit W) : ∃ c : ℝ, finrank ℝ (Intertwine.eig (Z*W) c) = 3 := by
  obtain ⟨c,hc⟩ := triple_of_unit pairing rowAxis colAxis hw
  refine ⟨c,le_antisymm ?_ hc⟩
  by_contra! hbig
  have eq : Intertwine.eig (Z*W) c = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top]
    exact le_trans (show finrank ℝ Intertwine.C4 ≤ 4 by simp [Intertwine.C4]) hbig
  have he : Z*W = c • (1 : Mat) := by
    apply Matrix.mulVec_injective
    funext x
    rw [smul_mulVec,one_mulVec]
    exact Intertwine.mem_eig.mp (by rw [eq]; trivial)
  have ht := Pair.ortho rowAxis.ext colAxis.ext.1
  rw [he,trace_smul,smul_eq_mul] at ht
  have cz := (mul_eq_zero.mp ht).resolve_right (by norm_num)
  rw [cz,zero_smul] at he
  exact rowAxis.nz (hw.mul_right_cancel (he.trans (Matrix.zero_mul W).symm))

/-- The assertion excluding invertible directions with a three-dimensional eigenspace of ZW. -/
def ExcludeTriple : Prop :=
  ∀ {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ},
    Pair a b → Axis a b X Z f → Axis b a Y W g → dim a = 9 → dim b = 9 →
    IsUnit Z → IsUnit W → ∀ c : ℝ, finrank ℝ (Intertwine.eig (Z*W) c) = 3 → False

/-- The full lower bound is equivalent to excluding the triple eigenspace case. -/
theorem fiveFrom_eight_iff_triple : FiveFrom 8 ↔ ExcludeTriple := by
  constructor
  · intro hf a b X Y Z W f g h
    exact (hf 8 le_rfl h.factor).elim
  intro ht
  apply fiveFrom_eight_iff_lines.mpr
  intro a b h ha hb _ _
  obtain ⟨X,Z,f,u⟩ := h.axis ha
  obtain ⟨Y,W,g,v⟩ := h.flip.axis hb
  have hw := axis_unit h.flip v u hb ha
  obtain ⟨c,hc⟩ := triple_exact h u v hw
  exact ht h u v ha hb (unit_of_unit h u v hw) hw c hc

end
end NLA.Statements.PF01.Eight
