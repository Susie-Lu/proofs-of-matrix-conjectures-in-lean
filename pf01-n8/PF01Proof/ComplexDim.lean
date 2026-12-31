import Mathlib
import PF01Proof.Defs

namespace NLA.Statements.PF01.Eight.Pencil
open Matrix Finset Module
noncomputable section
abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev C4 := Fin 4 → ℂ
abbrev E := C4 × C4

/-- Evaluate a matrix on an ordered pair of vectors. -/
def eval₂ (x y : C4) : M4 →ₗ[ℂ] E where
  toFun A := (A *ᵥ x, A *ᵥ y)
  map_add' _ _ := by simp [add_mulVec]
  map_smul' _ _ := by simp [smul_mulVec]

/-- Symmetric matrices vanishing on specified coordinate axes are determined by the remaining upper
triangle. -/
lemma coord_bound (U : Submodule ℂ M4) (s : Finset (Fin 4)) (hs : ∀ X ∈ U, X.IsSymm)
    (hz : ∀ X ∈ U, ∀ i j, j ∈ s → X i j = 0) :
    finrank ℂ U ≤ Fintype.card {q : Fin 4 × Fin 4 // q.1 ≤ q.2 ∧ q.1 ∉ s ∧ q.2 ∉ s} := by
  let f : U →ₗ[ℂ] ({q : Fin 4 × Fin 4 // q.1 ≤ q.2 ∧ q.1 ∉ s ∧ q.2 ∉ s} → ℂ) :=
    { toFun := fun X q => X.val q.1.1 q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← Module.finrank_fintype_fun_eq_card ℂ]
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro X Y h
  apply Subtype.ext
  ext i j
  by_cases hj : j ∈ s
  · rw [hz _ X.property i j hj,hz _ Y.property i j hj]
  by_cases hi : i ∈ s
  · rw [(hs _ X.property).apply j i,(hs _ Y.property).apply j i,
      hz _ X.property j i hi,hz _ Y.property j i hi]
  rcases le_total i j with hle|hle
  · exact congrFun h ⟨(i,j),hle,hi,hj⟩
  rw [(hs _ X.property).apply j i,(hs _ Y.property).apply j i]
  exact congrFun h ⟨(j,i),hle,hj,hi⟩

/-- Complete two independent vectors to the columns of an invertible matrix. -/
lemma extend_two (k0 k1 : Fin 4 → ℂ) (hk : LinearIndependent ℂ ![k0, k1]) :
    ∃ G : M4, IsUnit G ∧ G *ᵥ Pi.single 0 1 = k0 ∧ G *ᵥ Pi.single 1 1 = k1 := by
  have fr : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hk (by rw [fr]; norm_num)
  obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hx (by rw [fr]; norm_num)
  set v : Fin 4 → (Fin 4 → ℂ) := Fin.snoc (Fin.snoc ![k0, k1] x) y
  have hu : IsUnit (Matrix.of v) := linearIndependent_rows_iff_isUnit.mp hy
  refine ⟨(Matrix.of v)ᵀ, (isUnit_transpose _).mpr hu, ?_, ?_⟩
  · rw [mulVec_single_one]
    ext i
    rfl
  · rw [mulVec_single_one]
    ext i
    rfl

/-- Symmetric matrices annihilating two independent vectors span at most three dimensions. -/
lemma kill_two (U : Submodule ℂ M4) (hs : ∀ X ∈ U, X.IsSymm)
    (x y : C4) (hl : LinearIndependent ℂ ![x,y])
    (hk : ∀ X ∈ U, eval₂ x y X = 0) : finrank ℂ U ≤ 3 := by
  obtain ⟨G,hG,g0,g1⟩ := extend_two x y hl
  obtain ⟨u,rfl⟩ := hG
  let f : M4 →ₗ[ℂ] M4 :=
    { toFun := fun A => (↑u : M4)ᵀ * A * ↑u
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have inj : Function.Injective f := by
    intro A B e
    exact ((isUnit_transpose _).mpr u.isUnit).mul_left_cancel (u.isUnit.mul_right_cancel e)
  have eq := (Submodule.equivMapOfInjective f inj U).finrank_eq
  rw [eq]
  refine (coord_bound _ {0,1} ?_ ?_).trans (by decide)
  · rintro _ ⟨X,hX,rfl⟩
    change ((↑u : M4)ᵀ * X * (↑u : M4)).IsSymm
    unfold IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,(hs X hX).eq,Matrix.mul_assoc]
  · rintro _ ⟨X,hX,rfl⟩ i j hj
    have he : f X *ᵥ Pi.single j 1 = 0 := by
      change ((↑u : M4)ᵀ * X * (↑u : M4)) *ᵥ _ = _
      rw [← mulVec_mulVec,← mulVec_mulVec]
      have hx : X *ᵥ x = 0 := congrArg Prod.fst (hk X hX)
      have hy : X *ᵥ y = 0 := congrArg Prod.snd (hk X hX)
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · rw [g0,hx,mulVec_zero]
      rw [g1,hy,mulVec_zero]
    rw [mulVec_single_one] at he
    exact congrFun he i

/-- The symmetric trace annihilator of the coefficient family. -/
def ann (V : Fin 8 → M4) : Submodule ℂ M4 where
  carrier := {X | X.IsSymm ∧ ∀ i, (V i * X).trace = 0}
  zero_mem' := ⟨isSymm_zero,by simp⟩
  add_mem' := fun {X Y} h k => ⟨h.1.add k.1, fun i => by
    rw [Matrix.mul_add,trace_add,h.2,k.2,add_zero]⟩
  smul_mem' := fun c X h => ⟨h.1.smul _, fun i => by
    rw [Matrix.mul_smul,trace_smul,h.2,smul_zero]⟩

variable {V Y : Fin 8 → M4}

/-- The complex span of symmetric matrices consists of symmetric matrices. -/
lemma span_sym (hs : ∀ i, (V i).IsSymm) (X : M4) (hx : X ∈ Submodule.span ℂ (Set.range V)) :
    X.IsSymm := by
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  unfold IsSymm
  simp only [transpose_sum,transpose_smul,(hs _).eq]

/-- The trace-dual span has dimension eight and meets the annihilator trivially. -/
lemma dual_rank (h : ∀ i j, (V i * Y j).trace = if i = j then 1 else 0) :
    finrank ℂ (Submodule.span ℂ (Set.range Y)) = 8 ∧
      Submodule.span ℂ (Set.range Y) ⊓ ann V = ⊥ := by
  have test (g : Fin 8 → ℂ) (i : Fin 8) :
      (V i * (∑ j, g j • Y j)).trace = g i := by
    simp [Matrix.mul_sum,trace_sum,trace_smul,h]
  constructor
  · have hl : LinearIndependent ℂ Y := Fintype.linearIndependent_iff.mpr fun g hg i => by
      rw [← test g i,hg,Matrix.mul_zero,trace_zero]
    rw [finrank_span_eq_card hl,Fintype.card_fin]
  apply eq_bot_iff.mpr
  intro X hx
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx.1
  have e (i) : g i = 0 := (test g i).symm.trans (hx.2.2 i)
  simp [e]

/-- The symmetric annihilator has dimension at most two. -/
lemma ann_bound (hy : ∀ j, (Y j).IsSymm)
    (h : ∀ i j, (V i * Y j).trace = if i = j then 1 else 0) : finrank ℂ (ann V) ≤ 2 := by
  let U := Submodule.span ℂ (Set.range Y)
  have b := coord_bound (U ⊔ ann V) ∅ (by
    intro X hx
    obtain ⟨A,ha,B,hb,rfl⟩ := Submodule.mem_sup.mp hx
    exact (span_sym hy A ha).add hb.1) (by simp)
  have d : finrank ℂ ↥(U ⊔ ann V) ≤ 10 := b.trans (by decide)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U (ann V)
  have ⟨h₁,h₂⟩ := dual_rank h
  change finrank ℂ U = 8 at h₁
  change U ⊓ ann V = ⊥ at h₂
  rw [h₁,h₂,finrank_bot] at eq
  omega
end
end NLA.Statements.PF01.Eight.Pencil
