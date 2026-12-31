import PF01Proof.Projection
import PF01Proof.Intertwine
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

abbrev nulls (Z : Mat) := LinearMap.ker Z.mulVecLin

/-- Rank and nullity add to four. -/
lemma null_rank (Z : Mat) : finrank ℝ (LinearMap.range Z.mulVecLin) + finrank ℝ (nulls Z) = 4 := by
  exact Z.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)

/-- A nonzero trace-kernel direction has nullity at most two. -/
lemma Axis.null_bound (pairing : Pair a b) (rowAxis : Axis a b X Z f) : finrank ℝ (nulls Z) ≤ 2 := by
  by_contra! bad
  have d := null_rank Z
  obtain ⟨x,hx⟩ := finrank_le_one_iff.mp
    (show finrank ℝ (LinearMap.range Z.mulVecLin) ≤ 1 by omega)
  choose c hc using fun j : Fin 4 => hx ⟨Z *ᵥ Pi.single j 1, Pi.single j 1, rfl⟩
  have e : Z = vecMulVec x.val c := by
    ext i j
    have he : c j • x.val = Z *ᵥ Pi.single j 1 := congrArg Subtype.val (hc j)
    rw [mulVec_single_one] at he
    exact (congrFun he.symm i).trans (mul_comm _ _)
  have xn : x.val ≠ 0 := by
    intro he
    apply rowAxis.nz
    rw [e,he]
    ext i j
    simp [vecMulVec]
  have hk (s : Cut) (hs : s.card = 4) : b s *ᵥ x.val = 0 := by
    have tr := rowAxis.ext.2 s hs
    rw [trace_mul_comm,e,mul_vecMulVec,trace_vecMulVec] at tr
    have he : Z *ᵥ (b s *ᵥ x.val) = 0 := by
      rw (occs := .pos [1]) [e]
      rw [vecMulVec_mulVec,dotProduct_comm,tr]
      simp
    obtain ⟨y,hy⟩ := x.property
    change Z *ᵥ y = x.val at hy
    apply quad_zero (pairing.psdB s hs)
    conv_lhs => lhs; rw [← hy]
    rw [dotProduct_comm, (pairing.sym rowAxis.ext.1).dotProduct_mulVec_comm,he,dotProduct_zero]
  obtain ⟨L,hl,hb,hm⟩ := pairing.flip.coords
  have kill (i) : L i *ᵥ x.val = 0 := by
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i)
    rw [← hg,sum_mulVec]
    exact sum_eq_zero fun j _ => by rw [smul_mulVec,hk _ j.property,smul_zero]
  have := kernel_bound L hl x.val xn kill (Pair.independent hb)
  simp at this

/-- Nullity at least two provides two independent kernel vectors. -/
lemma null_pair (d : 2 ≤ finrank ℝ (nulls Z)) :
    ∃ x y : Vec, LinearIndependent ℝ ![x,y] ∧ Z *ᵥ x = 0 ∧ Z *ᵥ y = 0 := by
  obtain ⟨z,hz⟩ := exists_linearIndependent_of_le_finrank d
  have he := hz.map' (nulls Z).subtype (Submodule.ker_subtype _)
  have heq : (nulls Z).subtype ∘ z = ![(z 0).val,(z 1).val] := by
    funext i
    fin_cases i <;> rfl
  rw [heq] at he
  exact ⟨_,_,he,(z 0).property,(z 1).property⟩

/-- Evaluation of symmetric matrices on two independent vectors loses at most three dimensions. -/
lemma eval_pair_dim {U : Submodule ℝ Mat} (hs : ∀ P ∈ U, P.IsSymm)
    {x y : Vec} (hl : LinearIndependent ℝ ![x,y]) :
    finrank ℝ U ≤ finrank ℝ (U.map (Intertwine.eval₂ x y)) + 3 := by
  let F := (Intertwine.eval₂ x y).domRestrict U
  have hd := Intertwine.kill_two ((LinearMap.ker F).map U.subtype)
    (by rintro _ ⟨P,_,rfl⟩; exact hs _ P.property) x y hl
    (by rintro _ ⟨P,hp,rfl⟩; exact hp)
  rw [Submodule.finrank_map_subtype_eq] at hd
  have e := F.finrank_range_add_finrank_ker
  unfold F at *
  rw [LinearMap.range_domRestrict] at e
  exact e.ge.trans (Nat.add_le_add_left hd _)

/-- Injective transport of kernel vectors bounds the first nullity by the second. -/
lemma transport_null (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) :
    finrank ℝ (nulls Z) ≤ finrank ℝ (nulls W) := by
  let F := (∑ i, X i).mulVecLin.restrict (p := nulls Z) (q := nulls W)
    (fun _ hx => first_kernel pairing rowAxis colAxis d hx)
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  apply (injective_iff_map_eq_zero F).mpr
  intro z hz
  exact Subtype.ext (Axis.total_inj pairing rowAxis z.property (congrArg Subtype.val hz))

/-- The nullity of Z is at most that of W. -/
lemma null_le (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) :
    finrank ℝ (nulls Z) ≤ finrank ℝ (nulls W) := by
  by_contra! hn
  have hd := Axis.null_bound pairing rowAxis
  by_cases hw : IsUnit W
  · have hz := unit_of_unit pairing rowAxis colAxis hw
    have eq : nulls Z = ⊥ := LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit hz)
    rw [eq,finrank_bot] at hn
    omega
  have det : W.det = 0 := by
    by_contra he
    exact hw ((Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr he))
  obtain ⟨w,wn,hw'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  have ne : finrank ℝ (nulls W) ≠ 0 := by
    intro e
    have hm : w ∈ nulls W := hw'
    rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at hm
    exact wn hm
  obtain ⟨x,y,hl,hx,hy⟩ := null_pair (Z := Z) (by omega)
  have inc : (firstSpace a b Z W).map (Intertwine.eval₂ x y) ≤ (nulls W).prod (nulls W) := by
    rintro _ ⟨P,hp,rfl⟩
    exact ⟨first_zero pairing rowAxis colAxis hx hp,first_zero pairing rowAxis colAxis hy hp⟩
  have db := Submodule.finrank_mono inc
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at db
  have bnd := eval_pair_dim (U := firstSpace a b Z W) (fun _ hp => first_symm pairing hp) hl
  have aux : finrank ℝ (nulls W) + finrank ℝ (nulls W) + 3 ≤ 5 := by omega
  exact hn.not_ge (transport_null pairing rowAxis colAxis (bnd.trans ((Nat.add_le_add_right db 3).trans aux)))

/-- The two trace-kernel directions have the same nullity. -/
theorem equal_null (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) :
    finrank ℝ (nulls Z) = finrank ℝ (nulls W) :=
  le_antisymm (null_le pairing rowAxis colAxis) (null_le pairing.flip colAxis rowAxis)

end
end NLA.Statements.PF01.Eight
