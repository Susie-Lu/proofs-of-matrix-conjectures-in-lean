import PF01Proof.Intertwine
namespace NLA.Statements.PF01.Eight.Intertwine
open Matrix Finset Module
noncomputable section

/-- The eigenspace at the given real scalar. -/
def eig (M : M4) (a : ℝ) : Submodule ℝ C4 :=
  LinearMap.ker (M.mulVecLin - a • LinearMap.id)

/-- Eigenspace membership is the eigenvector equation, allowing zero. -/
lemma mem_eig {M : M4} {a : ℝ} {x : C4} : x ∈ eig M a ↔ M *ᵥ x = a • x := by
  change M *ᵥ x - a • x = 0 ↔ _
  exact sub_eq_zero

/-- The transpose is adjoint for the dot product. -/
lemma transpose_dot (M : M4) (u x : C4) : (Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec,← mulVec_transpose]

/-- A nonscalar action admits a transpose pair whose first vector pairs nontrivially with the given
eigenvector. -/
lemma change_pair {M : M4} {a : ℝ} {x v : C4} (hx : x ≠ 0) (e : M *ᵥ x = a • x)
    (hv : LinearIndependent ℝ ![v,Mᵀ *ᵥ v]) (h0 : v ⬝ᵥ x = 0) :
    ∃ u : C4, LinearIndependent ℝ ![u,Mᵀ *ᵥ u] ∧ u ⬝ᵥ x ≠ 0 := by
  by_contra hn
  have scalar (u : C4) (hu : u ⬝ᵥ x ≠ 0) : Mᵀ *ᵥ u = a • u := by
    by_contra bad
    refine hn ⟨u,LinearIndependent.pair_iff.mpr ?_,hu⟩
    intro s t he
    have he' := congrArg (fun z : C4 => z ⬝ᵥ x) he
    simp only [add_dotProduct,smul_dotProduct,transpose_dot,e,dotProduct_smul,smul_eq_mul,
      zero_dotProduct] at he'
    have eq : s + t*a = 0 := (mul_eq_zero.mp (show (s+t*a)*(u ⬝ᵥ x) = 0 by
      linear_combination he')).resolve_right hu
    have es : s = -(t*a) := eq_neg_of_add_eq_zero_left eq
    rw [es,_root_.neg_smul,← smul_smul,neg_add_eq_sub,← smul_sub] at he
    have ht := (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr bad)
    exact ⟨by simp [es,ht],ht⟩
  have nz : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
  have h := scalar (v+x) (by rw [add_dotProduct,h0,zero_add]; exact nz)
  rw [mulVec_add,scalar x nz,smul_add] at h
  have he : (-a) • v + (1 : ℝ) • (Mᵀ *ᵥ v) = 0 := by
    rw [one_smul,add_right_cancel h,_root_.neg_smul,neg_add_cancel]
  exact one_ne_zero (LinearIndependent.pair_iff.mp hv _ _ he).2

/-- In dimension at least two a single homogeneous equation has a nonzero solution. -/
lemma perp_in (H : Submodule ℝ C4) (hd : 2 ≤ finrank ℝ H) (u : C4) :
    ∃ y ∈ H, y ≠ 0 ∧ u ⬝ᵥ y = 0 := by
  let f := (dotProductEquiv ℝ (Fin 4) u).domRestrict H
  have eq := f.finrank_range_add_finrank_ker
  have b := (LinearMap.range f).finrank_le
  rw [finrank_self] at b
  have ne : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h,finrank_bot,add_zero] at eq
    exact (by decide : ¬ 2 ≤ 1) (hd.trans (eq.ge.trans b))
  obtain ⟨y,hy,yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨y.val,y.property,fun h => yn (Subtype.ext h),hy⟩

/-- Seven independent symmetric intertwiners force a real eigenspace of dimension at least three. -/
theorem triple {M : M4} (d : 7 ≤ finrank ℝ (sol M)) :
    ∃ a : ℝ, 3 ≤ finrank ℝ (eig M a) := by
  by_cases hex : ∃ v : C4, LinearIndependent ℝ ![v,Mᵀ *ᵥ v]
  case neg =>
    obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := Mᵀ.mulVecLin) (fun v h => hex ⟨v,h⟩)
    have he : Mᵀ = a • (1 : M4) := by
      apply Matrix.mulVec_injective
      funext x
      rw [smul_mulVec,one_mulVec]
      exact LinearMap.congr_fun ha x
    have em : M = a • (1 : M4) := by
      rw [← transpose_transpose M,he,transpose_smul,transpose_one]
    have et : eig M a = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      rw [mem_eig,em,smul_mulVec,one_mulVec]
    exact ⟨a,by rw [et]; simp [C4]⟩
  obtain ⟨v,hv⟩ := hex
  obtain ⟨a,ha⟩ := normal_scalar d hv
  obtain ⟨x,hx,xn,_⟩ := perp_in (normal M v) (normal_dim M v) v
  have h0 : (v ⬝ᵥ x,(Mᵀ *ᵥ v) ⬝ᵥ x) = (0,0) := hx
  obtain ⟨u,hu,un⟩ := change_pair xn (ha x hx) hv (congrArg Prod.fst h0)
  obtain ⟨b,hb⟩ := normal_scalar d hu
  obtain ⟨y,hy,yn,uy⟩ := perp_in (normal M v) (normal_dim M v) u
  have hu' : y ∈ normal M u := by
    change (u ⬝ᵥ y,(Mᵀ *ᵥ u) ⬝ᵥ y) = (0,0)
    rw [transpose_dot,ha y hy,dotProduct_smul,uy,smul_zero]
  have eq : a = b := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul,← ha y hy,← hb y hu',sub_self] : (a-b) • y = 0)).resolve_right yn)
  subst b
  refine ⟨a,?_⟩
  have inc : normal M u ≤ eig M a := fun z hz => mem_eig.mpr (hb z hz)
  by_contra! bad
  have he := Submodule.eq_of_le_of_finrank_le inc ((Nat.le_of_lt_succ bad).trans (normal_dim M u))
  have hm : x ∈ normal M u := he.symm ▸ (mem_eig.mpr (ha x hx))
  have e : (u ⬝ᵥ x,(Mᵀ *ᵥ u) ⬝ᵥ x) = (0,0) := hm
  exact un (congrArg Prod.fst e)
end
end NLA.Statements.PF01.Eight.Intertwine
