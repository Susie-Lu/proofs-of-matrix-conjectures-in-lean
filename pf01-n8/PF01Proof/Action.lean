import PF01Proof.PickPair
import PF01Proof.SwapSpan

namespace NLA.Statements.PF01.Eight.Pencil
open Matrix Finset Module
noncomputable section

/-- The diagonal action of a matrix on an ordered pair of vectors. -/
def act (A : M4) : E →ₗ[ℂ] E where
  toFun v := eval₂ v.1 v.2 A
  map_add' x y := by simp [eval₂,mulVec_add]
  map_smul' c x := by simp [eval₂,mulVec_smul]

/-- Composition of the diagonal actions agrees with matrix multiplication. -/
lemma act_mul (A B : M4) (v : E) : act (A * B) v = act A (act B v) := by
  simp [act,eval₂,mulVec_mulVec]

/-- Evaluate the pencil into a line whose generator has an orbit spanning at least four dimensions
under the coefficients. -/
lemma get_action {V : Fin 8 → M4} (hs : ∀ i, (V i).IsSymm)
    (dimV : finrank ℂ (Submodule.span ℂ (Set.range V)) = 8)
    (da : finrank ℂ (ann V) ≤ 2)
    (joint : ∀ x : C4, (∀ G ∈ ann V, G *ᵥ x = 0) → x = 0) :
    ∃ x y : C4, x ≠ 0 ∧ ∃ W : E, (∀ G ∈ ann V, ∃ c : ℂ, eval₂ x y G = c • W) ∧
    4 ≤ finrank ℂ (Submodule.span ℂ (Set.range fun i => act (V i) W)) := by
  obtain ⟨x,y,xn,hl,db⟩ := pick_pair _ da
  obtain ⟨w,hw⟩ := finrank_le_one_iff.mp db
  let W := w.val
  have lin (G) (hg : G ∈ ann V) : ∃ c : ℂ, eval₂ x y G = c • W := by
    obtain ⟨c,hc⟩ := hw ⟨_,⟨⟨G,hg⟩,rfl⟩⟩
    exact ⟨c,congrArg Subtype.val hc.symm⟩
  refine ⟨x,y,xn,W,lin,?_⟩
  let U := Submodule.span ℂ (Set.range V)
  let S := Submodule.span ℂ (Set.range fun i => act (V i) W)
  have inj (a b : ℂ) (he : a • W.1 + b • W.2 = 0) : a • x + b • y = 0 := by
    apply joint
    intro G hg
    obtain ⟨c,hc⟩ := lin G hg
    have h1 : G *ᵥ x = c • W.1 := congrArg Prod.fst hc
    have h2 : G *ᵥ y = c • W.2 := congrArg Prod.snd hc
    rw [mulVec_add,mulVec_smul,mulVec_smul,h1,h2,smul_comm a,smul_comm b,
      ← smul_add,he,smul_zero]
  by_cases low : Low (ann V)
  · have ind : LinearIndependent ℂ ![W.1,W.2] :=
      LinearIndependent.pair_iff.mpr fun a b he => LinearIndependent.pair_iff.mp (hl low) a b (inj a b he)
    let f := eval₂ W.1 W.2
    let K := LinearMap.ker (f.domRestrict U)
    have kd : finrank ℂ K ≤ 3 := by
      rw [← Submodule.finrank_map_subtype_eq U K]
      apply kill_two _ _ _ _ ind
      · rintro _ ⟨X,hX,rfl⟩
        exact hX
      · rintro _ ⟨X,hX,rfl⟩
        exact span_sym hs _ X.property
    have eq := (f.domRestrict U).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,show finrank ℂ U = 8 from dimV] at eq
    have inc : U.map f ≤ S := by
      apply (Submodule.map_span_le f _ S).mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    have bd := Submodule.finrank_mono inc
    change 4 ≤ finrank ℂ S
    unfold K at kd
    omega
  have wn : W.1 ≠ 0 := by
    intro e
    exact xn (by simpa using inj 1 0 (by simp [e]))
  have inc : (⊤ : Submodule ℂ C4) ≤ S.map (LinearMap.fst ℂ C4 C4) := by
    rw [← eval_full hs low wn]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have d := (Submodule.finrank_mono inc).trans (Submodule.finrank_map_le _ _)
  simpa [C4,S] using d

/-- Modulo the line of the total, the projected differences span at least three dimensions. -/
lemma project_big {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (a : Fin 8 → D) (v : D) (hv : ∑ i, a i = v)
    (da : 4 ≤ finrank ℂ (Submodule.span ℂ (Set.range a))) :
    3 ≤ finrank ℂ (diffs ℂ (fun i => (Submodule.span ℂ {v}).mkQ (a i)) univ) := by
  let L := Submodule.span ℂ {v}
  let U := Submodule.span ℂ (Set.range a)
  let p := fun i => L.mkQ (a i)
  let S := diffs ℂ p univ
  have hp : ∑ i, p i = 0 := by
    unfold p
    rw [← map_sum,hv]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton v))
  have inc : U.map L.mkQ ≤ S := by
    apply (Submodule.map_span_le L.mkQ _ S).mpr
    rintro _ ⟨i,rfl⟩
    have h : ∑ j, (p i - p j) ∈ S := S.sum_mem (fun j _ => diff_mem p (mem_univ _) (mem_univ _))
    rw [sum_sub_distrib,hp,sub_zero,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ] at h
    have e := S.smul_mem (↑(8:ℕ) : ℂ)⁻¹ h
    rwa [smul_smul,inv_mul_cancel₀ (by norm_num : (↑(8:ℕ) : ℂ) ≠ 0),one_smul] at e
  let K := LinearMap.ker (L.mkQ.domRestrict U)
  have ki : K.map U.subtype ≤ L := by
    rintro _ ⟨X,hX,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero L).mp hX
  have kd := Submodule.finrank_mono ki
  rw [Submodule.finrank_map_subtype_eq] at kd
  have ld : finrank ℂ L ≤ 1 := by
    by_cases hn : v = 0
    · unfold L; rw [hn,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton hn).le
  have eq := (L.mkQ.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at eq
  have bd := Submodule.finrank_mono inc
  change 3 ≤ finrank ℂ S
  change 4 ≤ finrank ℂ U at da
  unfold K at kd
  omega
end
end NLA.Statements.PF01.Eight.Pencil
