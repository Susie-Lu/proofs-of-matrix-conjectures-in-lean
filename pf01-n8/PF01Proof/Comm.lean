import PF01Proof.Ranks
import PF01Proof.TripleSpace
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- One vector outside a hyperplane spans the quotient. -/
lemma hyp_span {U V : Submodule ℝ Mat} (hu : U ≤ V)
    (hd : finrank ℝ V ≤ finrank ℝ U + 1) {A : Mat} (ha : A ∈ V) (hn : A ∉ U)
    {B : Mat} (hb : B ∈ V) : ∃ c : ℝ, B - c • A ∈ U := by
  let H := U ⊔ Submodule.span ℝ {A}
  have lt : U < H := lt_of_le_not_ge le_sup_left (fun h => hn (h
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))))
  have inc : H ≤ V := sup_le hu (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  have eq := Submodule.eq_of_le_of_finrank_le inc
    (hd.trans (Submodule.finrank_lt_finrank_of_lt lt))
  have hb' : B ∈ H := eq.symm ▸ hb
  obtain ⟨P,hp,Q,hq,rfl⟩ := Submodule.mem_sup.mp hb'
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hq
  exact ⟨c,by simpa using hp⟩

/-- An outer product sends v to the first vector scaled by the pairing with the second. -/
lemma outer_action (x y v : Vec) : vecMulVec x y *ᵥ v = (y ⬝ᵥ v) • x := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

/-- Five independent symmetric intertwiners killing z force every vector perpendicular to z to be
scaled by M. -/
lemma comm_action {U : Submodule ℝ Mat} {M : Mat} {z : Vec} (zn : z ≠ 0)
    (hu : U ≤ vanishing z) (hd : 5 ≤ finrank ℝ U) (hm : U ≤ Intertwine.sol M)
    (x : Vec) (hx : z ⬝ᵥ x = 0) : ∃ a : ℝ, M *ᵥ x = a • x := by
  by_cases xn : x = 0
  · exact ⟨0,by simp [xn]⟩
  let a := (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)
  let v := M *ᵥ x - a • x
  have nx : x ⬝ᵥ x ≠ 0 := fun e => xn (dotProduct_self_eq_zero.mp e)
  have xv : x ⬝ᵥ v = 0 := by
    unfold v a
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nx,sub_self]
  refine ⟨a,sub_eq_zero.mp ?_⟩
  change v = 0
  by_contra vn
  let w := Mᵀ *ᵥ v
  have xw : x ⬝ᵥ w ≠ 0 := by
    intro he
    unfold w at he
    rw [dotProduct_comm,Intertwine.transpose_dot] at he
    have vx := (dotProduct_comm v x).trans xv
    apply vn
    apply dotProduct_self_eq_zero.mp
    exact (dotProduct_sub v (M *ᵥ x) (a • x)).trans (by rw [he,dotProduct_smul,vx,smul_zero,sub_zero])
  have act (P : Mat) (hp : P ∈ U) (hv : P *ᵥ v = 0) : P *ᵥ w = 0 := by
    unfold w
    rw [mulVec_mulVec,← (hm hp).2,← mulVec_mulVec,hv,mulVec_zero]
  let A := vecMulVec x x
  have xz := (dotProduct_comm x z).trans hx
  have ha : A ∈ vanishing z := ⟨transpose_vecMulVec _ _,by
    unfold A; rw [outer_action,xz,zero_smul]⟩
  have av : A *ᵥ v = 0 := by unfold A; rw [outer_action,xv,zero_smul]
  have hn : A ∉ U := by
    intro h
    have he := act _ h av
    unfold A at he
    rw [outer_action] at he
    exact (smul_ne_zero xw xn) he
  have prop (y : Vec) (hy : z ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) : ∃ c : ℝ, y = c • x := by
    let B := vecMulVec x y + vecMulVec y x
    have hb : B ∈ vanishing z := by
      refine ⟨?_,?_⟩
      · unfold B IsSymm
        rw [transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]
      unfold B
      rw [add_mulVec,outer_action,outer_action,xz,dotProduct_comm y z,hy]
      simp
    obtain ⟨c,hc⟩ := hyp_span hu ((vanishing_bound zn).trans (by omega)) ha hn hb
    have e := act _ hc (by
      unfold B
      rw [sub_mulVec,smul_mulVec,av,add_mulVec,outer_action,outer_action,xv,
        dotProduct_comm y v,hv]
      simp)
    unfold B A at e
    simp only [sub_mulVec,add_mulVec,smul_mulVec,outer_action] at e
    have eq : (x ⬝ᵥ w) • y = (c*(x ⬝ᵥ w) - y ⬝ᵥ w) • x := by
      rw [sub_smul,mul_smul,eq_sub_iff_add_eq,add_comm]
      exact sub_eq_zero.mp e
    refine ⟨(x ⬝ᵥ w)⁻¹ * (c*(x ⬝ᵥ w) - y ⬝ᵥ w),?_⟩
    rw [mul_smul,← eq,inv_smul_smul₀ xw]
  obtain ⟨y,t,hl,hy,hv,ht,htv⟩ := two_perp z v
  obtain ⟨c,ec⟩ := prop y hy hv
  obtain ⟨d,ed⟩ := prop t ht htv
  have he : d • y + (-c) • t = 0 := by rw [ec,ed]; module
  have hd0 := (LinearIndependent.pair_iff.mp hl _ _ he).1
  exact hl.ne_zero 1 (show t = 0 by rw [ed,hd0,zero_smul])

/-- The range of a symmetric matrix is orthogonal to its kernel. -/
lemma range_dot (hs : Z.IsSymm) {z : Vec} (hz : Z *ᵥ z = 0)
    {x : Vec} (hx : x ∈ LinearMap.range Z.mulVecLin) : z ⬝ᵥ x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  change z ⬝ᵥ Z *ᵥ y = 0
  rw [hs.dotProduct_mulVec_comm,hz,dotProduct_zero]

/-- For rank-three Z and traceless ZW the scalar action on the range of Z must vanish. -/
lemma comm_zero {U : Submodule ℝ Mat} {z : Vec} (zn : z ≠ 0)
    (hu : U ≤ vanishing z) (hd : 5 ≤ finrank ℝ U) (hm : U ≤ Intertwine.sol (Z*W))
    (hs : Z.IsSymm) (hz : Z *ᵥ z = 0) (ht : (Z*W).trace = 0)
    (dr : finrank ℝ (LinearMap.range Z.mulVecLin) = 3) :
    ∀ x ∈ LinearMap.range Z.mulVecLin, (Z*W) *ᵥ x = 0 := by
  let L := LinearMap.range Z.mulVecLin
  let F := (Z*W).mulVecLin.codRestrict L (fun x => ⟨W *ᵥ x,mulVec_mulVec x Z W⟩)
  obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := F.comp L.subtype) (by
      intro x hl
      obtain ⟨b,hb⟩ := comm_action zn hu hd hm x.val (range_dot hs hz x.property)
      have e : F x = b • x := Subtype.ext hb
      have he : (-b) • x + (1 : ℝ) • F x = 0 := by rw [e,one_smul,← add_smul,neg_add_cancel,zero_smul]
      exact one_ne_zero (LinearIndependent.pair_iff.mp hl _ _ he).2)
  have et := LinearMap.trace_comp_comm' F L.subtype
  have eq : L.subtype.comp F = Matrix.toLin' (Z*W) := rfl
  rw [eq,Matrix.trace_toLin'_eq,ht,ha,map_smul,LinearMap.trace_one] at et
  change finrank ℝ L = 3 at dr
  rw [dr,smul_eq_mul] at et
  have az : a = 0 := (mul_eq_zero.mp et.symm).resolve_right (by norm_num)
  rw [az,zero_smul] at ha
  exact fun x hx => congrArg Subtype.val (LinearMap.congr_fun ha ⟨x,hx⟩)

/-- For two rank-three matrices Z and W the product ZW cannot kill the range of Z. -/
lemma rank_three_nonzero (zNullity : finrank ℝ (nulls Z) = 1) (wNullity : finrank ℝ (nulls W) = 1)
    (he : ∀ x ∈ LinearMap.range Z.mulVecLin, (Z*W) *ᵥ x = 0) : False := by
  let L := LinearMap.range Z.mulVecLin
  let F := W.mulVecLin.domRestrict L
  have ir : LinearMap.range F ≤ nulls Z := by
    rintro _ ⟨x,rfl⟩
    change Z *ᵥ (W *ᵥ x.val) = 0
    rw [mulVec_mulVec,he _ x.property]
  have ik : (LinearMap.ker F).map L.subtype ≤ nulls W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have dr := (Submodule.finrank_mono ir).trans zNullity.le
  have dk := (Submodule.finrank_mono ik).trans wNullity.le
  rw [Submodule.finrank_map_subtype_eq] at dk
  have dl : finrank ℝ L = 3 := by
    unfold L
    have := null_rank Z
    omega
  have e := F.finrank_range_add_finrank_ker
  rw [dl] at e
  exact (by decide : ¬ 3 ≤ 1+1) (e.ge.trans (Nat.add_le_add dr dk))

/-- Evaluation at z bounds the dimension by the nullity of W plus the dimension of the evaluation
kernel. -/
lemma eval_one_dim {U : Submodule ℝ Mat} {z : Vec} (hs : ∀ P ∈ U, P.IsSymm)
    (hw : ∀ P ∈ U, W *ᵥ (P *ᵥ z) = 0) :
    finrank ℝ U ≤ finrank ℝ (nulls W) + finrank ℝ (U ⊓ vanishing z : Submodule ℝ Mat) := by
  let F : U →ₗ[ℝ] Vec :=
    { toFun := fun P => P.val *ᵥ z
      map_add' := by intros; simp [add_mulVec]
      map_smul' := by intros; simp [smul_mulVec] }
  have ir : LinearMap.range F ≤ nulls W := by
    rintro _ ⟨P,rfl⟩
    exact hw _ P.property
  have ik : (LinearMap.ker F).map U.subtype ≤ U ⊓ vanishing z := by
    rintro _ ⟨P,hp,rfl⟩
    exact ⟨P.property,hs _ P.property,hp⟩
  have dk := Submodule.finrank_mono ik
  rw [Submodule.finrank_map_subtype_eq] at dk
  exact F.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add (Submodule.finrank_mono ir) dk)

/-- For rank-three directions the symmetric intertwiners carrying ker Z into ker W have dimension at
most five. -/
lemma rank_three_bound {U : Submodule ℝ Mat} (hs : Z.IsSymm) (ht : (Z*W).trace = 0)
    (zNullity : finrank ℝ (nulls Z) = 1) (wNullity : finrank ℝ (nulls W) = 1)
    (hm : U ≤ Intertwine.sol (Z*W))
    (hw : ∀ P ∈ U, ∀ z : Vec, Z *ᵥ z = 0 → W *ᵥ (P *ᵥ z) = 0) :
    finrank ℝ U ≤ 5 := by
  have ne : nulls Z ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at zNullity; contradiction
  obtain ⟨z,hz,zn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have b := eval_one_dim (U := U) (fun _ hp => (hm hp).1) (fun P hp => hw P hp z hz)
  rw [wNullity] at b
  by_contra! high
  have d : 5 ≤ finrank ℝ (U ⊓ vanishing z : Submodule ℝ Mat) := by omega
  exact rank_three_nonzero zNullity wNullity (comm_zero zn inf_le_right d (inf_le_left.trans hm)
    hs hz ht (by have := null_rank Z; omega))

end
end NLA.Statements.PF01.Eight
