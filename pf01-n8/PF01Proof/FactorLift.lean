import PF01Proof.DiagonalSlice
namespace NLA.Statements.PF01.Eight.Slice
open Module Finset
noncomputable section

/-- A functional vanishing on the restricted kernel factors through the linear map on the subspace. -/
lemma through {G E : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ G) (J : G →ₗ[ℝ] E) (F : G →ₗ[ℝ] ℝ)
    (h : ∀ w ∈ U, J w = 0 → F w = 0) :
    ∃ A : E →ₗ[ℝ] ℝ, ∀ w ∈ U, F w = A (J w) := by
  let L := J.domRestrict U
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.surjective_rangeRestrict)
  obtain ⟨A,hA⟩ := ((F.domRestrict U).comp R).exists_extend
  refine ⟨A,fun w hw => ?_⟩
  let x : U := ⟨w,hw⟩
  let y := L.rangeRestrict x
  have hy : J (R y).val = J w := congrArg Subtype.val (LinearMap.congr_fun hR y)
  have hz : A (J w) = F (R y).val := LinearMap.congr_fun hA y
  rw [hz,← sub_eq_zero,← map_sub]
  exact h _ (U.sub_mem hw (R y).property) (by rw [map_sub,hy,sub_self])

/-- Centered scalar coefficients give a linear form on the sign vectors. -/
lemma extend_form (p : I → ℝ) (h : ∑ i, p i = 0) :
    ∃ A : Form, ∀ s : C, A (sign s) = ∑ i ∈ s, p i := by
  let A : Form := dotProductEquiv ℝ I p
  have he (i : I) : A (point i) = p i := by
    change p ⬝ᵥ (Pi.single i 1 - (1/8 : ℝ) • (1 : V)) = _
    rw [dotProduct_sub,dotProduct_smul]
    have hp : p ⬝ᵥ (1 : V) = 0 := by simpa [dotProduct] using h
    simp [dotProduct,Pi.single_apply,h]
  refine ⟨A,fun s => ?_⟩
  simp [sign,map_sum,he]

/-- Factorization through the linear constraint makes the cut values linear in the sign vector. -/
lemma through_lift {G E : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ G) (J : G →ₗ[ℝ] E) (F : G →ₗ[ℝ] ℝ)
    (h : ∀ w ∈ U, J w = 0 → F w = 0)
    (p : I → E) (hp : ∑ i, p i = 0) :
    ∃ A : Form, ∀ s : C, ∀ w ∈ U, J w = ∑ i ∈ s, p i → F w = A (sign s) := by
  obtain ⟨B,hB⟩ := through U J F h
  obtain ⟨A,hA⟩ := extend_form (fun i => B (p i)) (by rw [← map_sum,hp,map_zero])
  exact ⟨A,fun s w hw he => by rw [hB _ hw,he,hA,map_sum]⟩

/-- A dimension bound and annihilation of the kernel give a factorization of the functional. -/
lemma through_small {G E : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ G) [FiniteDimensional ℝ U]
    (J : G →ₗ[ℝ] E) (F : G →ₗ[ℝ] ℝ)
    (d : finrank ℝ U ≤ finrank ℝ (U.map J) + 1)
    {w : G} (hw : w ∈ U) (wn : w ≠ 0) (hj : J w = 0) (hf : F w = 0) :
    ∃ A : E →ₗ[ℝ] ℝ, ∀ x ∈ U, F x = A (J x) := by
  let L := J.domRestrict U
  have de := L.finrank_range_add_finrank_ker
  unfold L at de
  rw [LinearMap.range_domRestrict] at de
  have hd : finrank ℝ (LinearMap.ker L) ≤ 1 := by unfold L; omega
  let z : LinearMap.ker L := ⟨⟨w,hw⟩,hj⟩
  have nz : z ≠ 0 := fun h => wn (congrArg (fun a : LinearMap.ker L => a.val.val) h)
  have top := Submodule.eq_of_le_of_finrank_le
    (show Submodule.span ℝ {z} ≤ ⊤ from le_top)
    (by rw [finrank_top,finrank_span_singleton nz]; exact hd)
  apply through
  intro x hx hk
  let y : LinearMap.ker L := ⟨⟨x,hx⟩,hk⟩
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (show y ∈ Submodule.span ℝ {z} by rw [top]; trivial)
  have he : t • w = x := congrArg (fun a : LinearMap.ker L => a.val.val) ht
  rw [← he,map_smul,hf,smul_zero]

end
end NLA.Statements.PF01.Eight.Slice
