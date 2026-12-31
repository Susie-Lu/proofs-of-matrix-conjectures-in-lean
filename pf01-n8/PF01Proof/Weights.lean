import PF01Proof.Local
import PF01Proof.Proportional
namespace NLA.Statements.PF01.Eight
open Finset Module Nine
noncomputable section

abbrev Coord := Fin 8 → ℝ
/-- The coordinate vector at the given index. -/
def unitPt (i : Fin 8) : Coord := Pi.single i 1
/-- The coordinate vector minus the barycenter of the eight coordinate vectors. -/
def center (i : Fin 8) : Coord := unitPt i - (1/8 : ℝ) • (1 : Coord)

/-- The centered coordinate vectors sum to zero. -/
lemma center_sum : ∑ i, center i = 0 := by
  funext j
  simp [center,unitPt,Finset.sum_apply,Pi.single_apply,sum_sub_distrib]

/-- A centered four-sum has entries one half on the cut and minus one half off it. -/
lemma center_eval (s : Cut) (cutSize : s.card = 4) (i : Fin 8) :
    (∑ j ∈ s, center j) i = 1/2 - miss i s := by
  by_cases h : i ∈ s <;> norm_num [center,unitPt,Finset.sum_apply,
    Pi.single_apply,sum_sub_distrib,cutSize,miss,h]

/-- Quotienting by at most four dimensions leaves a wide centered configuration. -/
lemma wide_center (L : Submodule ℝ Coord) (hl : finrank ℝ L ≤ 4) :
    Wide (fun i => L.mkQ (center i)) := by
  refine ⟨by rw [← map_sum,center_sum,map_zero],?_⟩
  let P := diffs ℝ (fun i => L.mkQ (center i)) univ
  let Z := Submodule.span ℝ {L.mkQ (unitPt 0)}
  have hZ : finrank ℝ Z ≤ 1 := by
    by_cases hx : L.mkQ (unitPt 0) = 0
    · unfold Z; rw [hx,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton hx).le
  have e : P ⊔ Z = ⊤ := by
    have each (i) : L.mkQ (unitPt i) ∈ P ⊔ Z := by
      have he : L.mkQ (center i) - L.mkQ (center 0) ∈ P :=
        diff_mem _ (mem_univ _) (mem_univ _)
      rw [← map_sub,center,center,sub_sub_sub_cancel_right,map_sub] at he
      have h : L.mkQ (unitPt 0) ∈ Z := Submodule.subset_span (Set.mem_singleton _)
      exact Submodule.mem_sup.mpr ⟨_,he,_,h,sub_add_cancel _ _⟩
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨v,rfl⟩ := L.mkQ_surjective x
    have eq : v = ∑ i, v i • unitPt i := by
      funext i
      simp [unitPt,Finset.sum_apply,Pi.single_apply]
    rw [eq,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (each i)
  have d := Submodule.finrank_sup_add_finrank_inf_eq P Z
  rw [e,finrank_top] at d
  have eq := L.finrank_quotient_add_finrank
  rw [show finrank ℝ Coord = 8 by simp [Coord]] at eq
  change 3 ≤ finrank ℝ P
  omega

variable {F M : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup M] [Module ℝ M]

/-- If the homogeneous image has dimension at most four, the weights on nonzero quotient cuts
coincide. -/
lemma weighted (U : Submodule ℝ F) (R : F →ₗ[ℝ] M) (j : F →ₗ[ℝ] Coord)
    (d : finrank ℝ ((U ⊓ LinearMap.ker R : Submodule ℝ F).map j) ≤ 4)
    (r : Fin 8 → M) (hr : ∑ i, r i = 0) (t : Cut → ℝ)
    (h : ∀ s : Cut, s.card = 4 → ∃ w ∈ U, R w = ∑ i ∈ s, r i ∧
       j w = t s • ∑ i ∈ s, center i) :
    ∃ c : ℝ, ∀ s : Cut, Good (fun i =>
      ((U ⊓ LinearMap.ker R : Submodule ℝ F).map j).mkQ (center i)) s → t s = c := by
  let K := U ⊓ LinearMap.ker R
  let L := K.map j
  let p := fun i => L.mkQ (center i)
  have hp : Wide p := wide_center L d
  have mem (i : Fin 8) : r i ∈ U.map R := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply slice_linear univ 3 (by simp) (fun i => (U.map R).mkQ (r i)) _ i (mem_univ _)
    intro s _ hs
    obtain ⟨w,hw,he,_⟩ := h s hs
    rw [← map_sum,← he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,hw,rfl⟩
  choose X hX he using fun i => Submodule.mem_map.mp (mem i)
  let l := fun i => L.mkQ (j (X i))
  have hl : ∑ i, l i = 0 := by
    unfold l
    rw [← map_sum,← map_sum]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨_,⟨U.sum_mem (fun i _ => hX i),LinearMap.mem_ker.mpr
      (by rw [map_sum]; simp only [he,hr])⟩,rfl⟩
  have rel (s : Cut) (hs : s.card = 4) : ∑ i ∈ s, l i = t s • ∑ i ∈ s, p i := by
    obtain ⟨w,hw,hwR,hwj⟩ := h s hs
    unfold l p
    rw [← map_sum,← map_sum,← map_sum,← map_smul,← hwj]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨_,⟨U.sub_mem (U.sum_mem fun i _ => hX i) hw,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    simp only [map_sub,map_sum,he,hwR,sub_self]
  obtain ⟨c,hc⟩ := proportional p l hp.big hp.total hl (fun s hs => ⟨_, rel s hs⟩)
  refine ⟨c,fun s hs => ?_⟩
  have eq := rel s hs.1
  simp only [hc,← Finset.smul_sum] at eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,eq,sub_self] :
    (t s - c) • ∑ i ∈ s, p i = 0)).resolve_right hs.2)
end
end NLA.Statements.PF01.Eight
