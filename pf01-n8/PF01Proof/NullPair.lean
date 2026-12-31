import PF01Proof.TripleCone
import PF01Proof.TraceDual
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A symmetric matrix orthogonal to W lies in the nine-dimensional row span. -/
lemma trace_mem (pairing : Pair a b) (colAxis : Axis b a Y W g) (rowDim : dim a = 9)
    {P : Mat} (hp : P.IsSymm) (ht : (P*W).trace = 0) : P ∈ space a := by
  have ne : W ∉ space a := fun e =>
    colAxis.nz (sq_trace_zero (pairing.flip.sym colAxis.ext.1) (Pair.ortho colAxis.ext e))
  have inc : space a ≤ symmetricAll := fun _ hm => pairing.sym hm
  obtain ⟨k,hk⟩ := hyp_span inc (symmetric_dim.trans (by change 10 ≤ dim a + 1; omega))
    (pairing.flip.sym colAxis.ext.1) ne (show P ∈ symmetricAll from hp)
  have e := Pair.ortho colAxis.ext hk
  rw [Matrix.mul_sub,trace_sub,trace_mul_comm W P,ht,Matrix.mul_smul,trace_smul,
    smul_eq_mul,zero_sub,neg_eq_zero] at e
  have ek := (mul_eq_zero.mp e).resolve_right
    (fun he => colAxis.nz (sq_trace_zero (pairing.flip.sym colAxis.ext.1) he))
  rwa [ek,zero_smul,sub_zero] at hk

/-- Two linear conditions leave a nonzero vector in a three-dimensional subspace. -/
lemma triple_partner (E : Submodule ℝ Vec) (de : finrank ℝ E = 3) (p q : Vec) :
    ∃ y ∈ E, y ≠ 0 ∧ p ⬝ᵥ y = 0 ∧ q ⬝ᵥ y = 0 := by
  let F := (dotProductEquiv ℝ (Fin 4) p).domRestrict E
  let L := (LinearMap.ker F).map E.subtype
  have dl : 2 ≤ finrank ℝ L := by
    have d := F.finrank_range_add_finrank_ker
    have b := (LinearMap.range F).finrank_le
    rw [finrank_self] at b
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    rw [de] at d
    exact (show 2 ≤ finrank ℝ (LinearMap.ker F) by omega)
  obtain ⟨y,hy,yn,hq⟩ := Intertwine.perp_in L dl q
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,v.property,yn,hv,hq⟩

/-- There is a coupled pair with zero mutual trace and a nonzero singular first component orthogonal
to the column total. -/
theorem null_coupled (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    {c : ℝ} (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3)
    {x : Vec} (mx : x ∈ Intertwine.eig (Z*W) c) (hx : x ⬝ᵥ W *ᵥ x = 0)
    (xn : W *ᵥ x ≠ 0) :
    ∃ P Q : Mat, (P,Q) ∈ coupled a b Z W ∧ (P * Q).trace = 0 ∧
      (P * ∑ i, Y i).trace = 0 ∧ P ≠ 0 ∧ ¬ IsUnit P := by
  let T := ∑ i, Y i
  have hs := pairing.flip.sym colAxis.ext.1
  have ts := pairing.flip.sym colAxis.total_mem
  have cn := triple_nonzero (zUnit.mul wUnit) hc
  obtain ⟨y,my,yn,wy,ty⟩ := triple_partner _ hc (W *ᵥ x) (T *ᵥ x)
  let P := dyad x y
  let Q := c⁻¹ • dyad (W *ᵥ x) (W *ᵥ y)
  have xy : x ⬝ᵥ W *ᵥ y = 0 := by rw [dotProduct_mulVec,← mulVec_transpose,hs.eq,wy]
  have tr : (P*W).trace = 0 := by rw [dyad_trace hs,xy,mul_zero]
  have e : P*W = Z*Q := by
    apply Matrix.mulVec_injective
    funext t
    unfold P Q
    rw [← mulVec_mulVec,← mulVec_mulVec,dyad_action,smul_mulVec,dyad_action,
      mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,mulVec_mulVec,mulVec_mulVec,
      Intertwine.mem_eig.mp mx,Intertwine.mem_eig.mp my,dotProduct_mulVec,← mulVec_transpose,
      hs.eq,dotProduct_mulVec x,← mulVec_transpose,hs.eq]
    simp only [smul_add,smul_smul,← mul_assoc]
    field_simp

  have qs : Q.IsSymm := (dyad_sym _ _).smul _
  have tq : (Q*Z).trace = 0 := by rw [trace_mul_comm,← e,tr]
  refine ⟨P,Q,⟨⟨trace_mem pairing colAxis rowDim (dyad_sym x y) tr,trace_mem pairing.flip rowAxis colDim qs tq⟩,
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr e)⟩,?_,?_,?_,?_⟩
  · unfold P
    rw [dyad_trace qs]
    unfold Q
    rw [smul_mulVec,dyad_action,dotProduct_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,hx,xy]
    simp
  · unfold P
    rw [dyad_trace ts,dotProduct_mulVec,← mulVec_transpose,ts.eq,ty,mul_zero]
  · intro eq
    have ex : x ≠ 0 := fun he => xn (by rw [he,mulVec_zero])
    have hy := dyad_inj (r := x) (k := 0) ex
      (show dyad y x = (0 : ℝ) • dyad x x by rw [dyad_comm y x,zero_smul]; exact eq)
    exact yn (hy.trans (zero_smul ..))
  intro hu
  obtain ⟨i,j,li,xi,yi,_,_⟩ := two_perp x y
  apply li.ne_zero 0
  apply mulVec_injective_of_isUnit hu
  change P *ᵥ i = P *ᵥ 0
  unfold P
  rw [dyad_action,xi,yi,zero_smul,zero_smul,zero_add,mulVec_zero]

end
end NLA.Statements.PF01.Eight
