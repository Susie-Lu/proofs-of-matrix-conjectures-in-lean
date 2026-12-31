import Mathlib
import PF01Proof.Defs

namespace NLA.Statements.PF01.Eight.Intertwine
open Matrix Finset Module
noncomputable section
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev C4 := Fin 4 → ℝ
abbrev E := C4 × C4

/-- Evaluate a matrix on an ordered pair of vectors. -/
def eval₂ (x y : C4) : M4 →ₗ[ℝ] E where
  toFun A := (A *ᵥ x, A *ᵥ y)
  map_add' _ _ := by simp [add_mulVec]
  map_smul' _ _ := by simp [smul_mulVec]

/-- Symmetric matrices vanishing on specified coordinate axes are determined by the remaining upper
triangle. -/
lemma coord_bound (U : Submodule ℝ M4) (s : Finset (Fin 4)) (hs : ∀ X ∈ U, X.IsSymm)
    (hz : ∀ X ∈ U, ∀ i j, j ∈ s → X i j = 0) :
    finrank ℝ U ≤ Fintype.card {q : Fin 4 × Fin 4 // q.1 ≤ q.2 ∧ q.1 ∉ s ∧ q.2 ∉ s} := by
  let f : U →ₗ[ℝ] ({q : Fin 4 × Fin 4 // q.1 ≤ q.2 ∧ q.1 ∉ s ∧ q.2 ∉ s} → ℝ) :=
    { toFun := fun X q => X.val q.1.1 q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← Module.finrank_fintype_fun_eq_card ℝ]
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
lemma extend_two (k0 k1 : Fin 4 → ℝ) (hk : LinearIndependent ℝ ![k0, k1]) :
    ∃ G : M4, IsUnit G ∧ G *ᵥ Pi.single 0 1 = k0 ∧ G *ᵥ Pi.single 1 1 = k1 := by
  have fr : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hk (by rw [fr]; norm_num)
  obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hx (by rw [fr]; norm_num)
  set v : Fin 4 → (Fin 4 → ℝ) := Fin.snoc (Fin.snoc ![k0, k1] x) y
  have hu : IsUnit (Matrix.of v) := linearIndependent_rows_iff_isUnit.mp hy
  refine ⟨(Matrix.of v)ᵀ, (isUnit_transpose _).mpr hu, ?_, ?_⟩
  · rw [mulVec_single_one]
    ext i
    rfl
  · rw [mulVec_single_one]
    ext i
    rfl

/-- Symmetric matrices annihilating two independent vectors span at most three dimensions. -/
lemma kill_two (U : Submodule ℝ M4) (hs : ∀ X ∈ U, X.IsSymm)
    (x y : C4) (hl : LinearIndependent ℝ ![x,y])
    (hk : ∀ X ∈ U, eval₂ x y X = 0) : finrank ℝ U ≤ 3 := by
  obtain ⟨G,hG,g0,g1⟩ := extend_two x y hl
  obtain ⟨u,rfl⟩ := hG
  let f : M4 →ₗ[ℝ] M4 :=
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

/-- Symmetric solutions P of MP = PMᵀ. -/
def sol (M : M4) : Submodule ℝ M4 where
  carrier := {P | P.IsSymm ∧ M * P = P * Mᵀ}
  zero_mem' := ⟨isSymm_zero, by simp⟩
  add_mem' := fun h k => ⟨h.1.add k.1,by rw [Matrix.mul_add,Matrix.add_mul,h.2,k.2]⟩
  smul_mem' := fun c P h => ⟨h.1.smul _,by rw [Matrix.smul_mul,Matrix.mul_smul,h.2]⟩

/-- Symmetric matrices killing both specified vectors. -/
def kill (v w : C4) : Submodule ℝ M4 where
  carrier := {P | P.IsSymm ∧ eval₂ v w P = 0}
  zero_mem' := ⟨isSymm_zero,map_zero _⟩
  add_mem' := fun h k => ⟨h.1.add k.1,by rw [map_add,h.2,k.2,add_zero]⟩
  smul_mem' := fun c X h => ⟨h.1.smul _,by rw [map_smul,h.2,smul_zero]⟩

variable {M : M4} {v : C4}

/-- If there are at least seven solutions and v and Mᵀv are independent, every symmetric matrix
killing both is a solution. -/
lemma kill_le (d : 7 ≤ finrank ℝ (sol M)) (hv : LinearIndependent ℝ ![v,Mᵀ *ᵥ v]) :
    kill v (Mᵀ *ᵥ v) ≤ sol M := by
  let f : sol M →ₗ[ℝ] C4 := {
    toFun := fun P => P.val *ᵥ v
    map_add' := by intros; simp [add_mulVec]
    map_smul' := by intros; simp [smul_mulVec] }
  let K := (LinearMap.ker f).map (sol M).subtype
  have hd : 3 ≤ finrank ℝ K := by
    have he := f.finrank_range_add_finrank_ker
    have b := (LinearMap.range f).finrank_le
    rw [show finrank ℝ C4 = 4 by simp [C4]] at b
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have inc : K ≤ kill v (Mᵀ *ᵥ v) := by
    rintro _ ⟨P,hP,rfl⟩
    have eq : P.val *ᵥ v = 0 := hP
    refine ⟨P.property.1,?_⟩
    change (P.val *ᵥ v,P.val *ᵥ Mᵀ *ᵥ v) = (0,0)
    rw [mulVec_mulVec,← P.property.2,← mulVec_mulVec,eq,mulVec_zero]
  have b := kill_two (kill v (Mᵀ *ᵥ v)) (fun _ hx => hx.1) _ _ hv (fun _ hx => hx.2)
  rw [← Submodule.eq_of_le_of_finrank_le inc (b.trans hd)]
  rintro _ ⟨P,_,rfl⟩
  exact P.property

/-- The simultaneous orthogonal complement of v and Mᵀv. -/
def normal (M : M4) (v : C4) : Submodule ℝ C4 :=
  LinearMap.ker ((dotProductEquiv ℝ (Fin 4) v).prod (dotProductEquiv ℝ (Fin 4) (Mᵀ *ᵥ v)))

/-- The common orthogonal complement has dimension at least two. -/
lemma normal_dim (M : M4) (v : C4) : 2 ≤ finrank ℝ (normal M v) := by
  let f := (dotProductEquiv ℝ (Fin 4) v).prod (dotProductEquiv ℝ (Fin 4) (Mᵀ *ᵥ v))
  have he := f.finrank_range_add_finrank_ker
  have b := (LinearMap.range f).finrank_le
  simp at b he
  change 2 ≤ finrank ℝ (LinearMap.ker f)
  omega

/-- With at least seven solutions, M acts by one scalar on the normal plane of an independent pair. -/
lemma normal_scalar (d : 7 ≤ finrank ℝ (sol M)) (hv : LinearIndependent ℝ ![v,Mᵀ *ᵥ v]) :
    ∃ a : ℝ, ∀ x ∈ normal M v, M *ᵥ x = a • x := by
  let H := normal M v
  have each (x : C4) (hx : x ∈ H) : ∃ a : ℝ, M *ᵥ x = a • x := by
    by_cases he : x = 0
    · exact ⟨0,by simp [he]⟩
    have e : (v ⬝ᵥ x,(Mᵀ *ᵥ v) ⬝ᵥ x) = (0,0) := hx
    have h1 : x ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans (congrArg Prod.fst e)
    have h2 : x ⬝ᵥ (Mᵀ *ᵥ v) = 0 := (dotProduct_comm _ _).trans (congrArg Prod.snd e)
    have hm : vecMulVec x x ∈ kill v (Mᵀ *ᵥ v) := by
      refine ⟨transpose_vecMulVec _ _,?_⟩
      change (vecMulVec x x *ᵥ v, vecMulVec x x *ᵥ (Mᵀ *ᵥ v)) = (0,0)
      rw [vecMulVec_mulVec,vecMulVec_mulVec,h1,h2]
      simp
    have h := (kill_le d hv hm).2
    have sy : (M * vecMulVec x x).IsSymm := by
      unfold IsSymm
      rw [transpose_mul,transpose_vecMulVec,h]
    rw [mul_vecMulVec] at sy
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact he (funext h)
    refine ⟨(M *ᵥ x) i / x i,?_⟩
    funext j
    change (M *ᵥ x) j = _ / _ * x j
    rw [div_mul_eq_mul_div,eq_div_iff hi]
    exact sy.apply i j
  let f := M.mulVecLin.restrict (p := H) (by
    intro x hx
    obtain ⟨a,ha⟩ := each x hx
    change M *ᵥ x ∈ H
    rw [ha]
    exact H.smul_mem _ hx)
  obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := f) (by
    intro x hl
    obtain ⟨b,hb⟩ := each x x.property
    have e : f x = b • x := Subtype.ext hb
    have he : (-b) • x + (1 : ℝ) • f x = 0 := by rw [e,one_smul,← add_smul,neg_add_cancel,zero_smul]
    exact one_ne_zero (LinearIndependent.pair_iff.mp hl _ _ he).2)
  exact ⟨a,fun x hx => congrArg Subtype.val (LinearMap.congr_fun ha ⟨x,hx⟩)⟩
end
end NLA.Statements.PF01.Eight.Intertwine
