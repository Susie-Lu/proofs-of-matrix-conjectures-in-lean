import PF01Proof.Singular
import PF01Proof.Variation

namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The first projection of the coupled space. -/
def firstSpace (a b : Family) (Z W : Mat) :=
  (coupled a b Z W).map (LinearMap.fst ℝ Mat Mat)

/-- First projection dimension at most five forces a fixed opposite sum off a subspace of dimension at
most four. -/
lemma first_fixed (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) :
    ∃ L : Submodule ℝ Coord, finrank ℝ L ≤ 4 ∧
      ∃ T, FixedSum (fun i => L.mkQ (center i)) b T := by
  let P := firstSpace a b Z W
  have hm : Z ∈ P := ⟨(Z,W),⟨⟨rowAxis.ext.1,colAxis.ext.1⟩,LinearMap.mem_ker.mpr (sub_self (Z*W))⟩,rfl⟩
  let j := testMap Y
  have ne : finrank ℝ (LinearMap.ker (j.domRestrict P)) ≠ 0 := by
    intro e
    have hz : (⟨Z,hm⟩ : P) ∈ LinearMap.ker (j.domRestrict P) := colAxis.on_extra rowAxis.ext
    rw [Submodule.finrank_eq_zero.mp e, Submodule.mem_bot] at hz
    exact rowAxis.nz (congrArg Subtype.val hz)
  have eq := (j.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at eq
  let L := (coupled a b Z W).map (readMap X Y 0)
  have dl : finrank ℝ L ≤ 4 := by
    have e : L ≤ P.map j := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w.1,⟨w,hw,rfl⟩,by simp [readMap,j]⟩
    apply (Submodule.finrank_mono e).trans
    change finrank ℝ P ≤ 5 at d
    omega
  obtain ⟨c,hc⟩ := fixed_weight pairing rowAxis colAxis 0 dl
  refine ⟨L,dl,(∑ i, Y i) + c • W,fun s hs => ?_⟩
  have he : offset g s = c := by simpa using hc s hs
  rw [colAxis.sums hs.1,he]

/-- A small first projection forces the coefficient total to carry ker Z into ker W. -/
lemma first_kernel (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (firstSpace a b Z W) ≤ 5) {z : Vec} (hz : Z *ᵥ z = 0) :
    W *ᵥ ((∑ i, X i) *ᵥ z) = 0 := by
  obtain ⟨L,dl,T,ht⟩ := first_fixed pairing rowAxis colAxis d
  exact pairing.singular_kernel rowAxis colAxis (wide_center _ dl) ht hz

/-- The coefficient total is injective on the kernel of the axis. -/
lemma Axis.total_inj (pairing : Pair a b) (rowAxis : Axis a b X Z f)
    {z : Vec} (hz : Z *ᵥ z = 0) (he : (∑ i, X i) *ᵥ z = 0) : z = 0 := by
  by_contra hn
  have hk (s : Cut) (hs : s.card = 4) : a s *ᵥ z = 0 :=
    sum_kill (pairing.psdA s hs) (pairing.psdA _ (card_compl8 hs)) ((rowAxis.sum_action hz hs).trans he)
  have hh (i : Fin 8) : X i *ᵥ z = 0 := by
    apply slice_linear univ 3 (by simp) (fun j => X j *ᵥ z) _ i (mem_univ _)
    intro s _ hs
    rw [← sum_mulVec,← rowAxis.action hz hs,hk _ hs]
  have := kernel_bound X (fun i => pairing.sym (rowAxis.mem i)) z hn hh (Pair.independent rowAxis.coord)
  simp at this

/-- First components of coupled pairs are symmetric. -/
lemma first_symm (pairing : Pair a b) {P : Mat} (hp : P ∈ firstSpace a b Z W) : P.IsSymm := by
  obtain ⟨⟨A,B⟩,ha,rfl⟩ := hp
  exact pairing.sym ha.1.1

/-- First components of coupled pairs are trace-orthogonal to W. -/
lemma first_trace (colAxis : Axis b a Y W g) {P : Mat} (hp : P ∈ firstSpace a b Z W) :
    (W * P).trace = 0 := by
  obtain ⟨⟨A,B⟩,ha,rfl⟩ := hp
  exact Pair.ortho colAxis.ext ha.1.1

/-- A first component sends ker Z into ker W. -/
lemma first_zero (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    {z : Vec} (hz : Z *ᵥ z = 0) {P : Mat} (hp : P ∈ firstSpace a b Z W) :
    W *ᵥ (P *ᵥ z) = 0 := by
  obtain ⟨⟨A,B⟩,ha,rfl⟩ := hp
  have e : A * W = Z * B := sub_eq_zero.mp ha.2
  have e' := congrArg transpose e
  rw [transpose_mul,transpose_mul,(pairing.sym ha.1.1).eq,(pairing.flip.sym ha.1.2).eq,
    (pairing.sym rowAxis.ext.1).eq,(pairing.flip.sym colAxis.ext.1).eq] at e'
  change W *ᵥ (A *ᵥ z) = 0
  rw [mulVec_mulVec,e',← mulVec_mulVec,hz,mulVec_zero]

/-- Symmetric matrices killing a specified vector. -/
def vanishing (z : Vec) : Submodule ℝ Mat where
  carrier := {P | P.IsSymm ∧ P *ᵥ z = 0}
  zero_mem' := ⟨isSymm_zero,zero_mulVec _⟩
  add_mem' := fun h k => ⟨h.1.add k.1, by rw [add_mulVec,h.2,k.2,add_zero]⟩
  smul_mem' := fun c P h => ⟨h.1.smul _,by rw [smul_mulVec,h.2,smul_zero]⟩

/-- Symmetric matrices killing a nonzero vector form a space of dimension at most six. -/
lemma vanishing_bound {z : Vec} (hz : z ≠ 0) : finrank ℝ (vanishing z) ≤ 6 := by
  let U := vanishing z
  let b := finBasis ℝ U
  have hl := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hd := kernel_bound (U.subtype ∘ b) (fun i => (b i).property.1) z hz (fun i => (b i).property.2) hl
  rwa [Fintype.card_fin] at hd

/-- An invertible symmetric W cannot annihilate the space of symmetric matrices killing z under trace
pairing. -/
lemma unit_test (hw : W.IsSymm) (wUnit : IsUnit W) (z : Vec) :
    ∃ P ∈ vanishing z, (W * P).trace ≠ 0 := by
  obtain ⟨x,y,hxy,hx,hx',_,_⟩ := two_perp z (W *ᵥ z)
  have ne : W *ᵥ x ≠ 0 := fun e => hxy.ne_zero 0
    (mulVec_injective_of_isUnit wUnit (e.trans (mulVec_zero _).symm))
  let t := W *ᵥ x
  have et : t ⬝ᵥ z = 0 := by
    unfold t
    rw [dotProduct_comm,hw.dotProduct_mulVec_comm,dotProduct_comm,hx']
  refine ⟨vecMulVec x t + vecMulVec t x, ⟨?_,?_⟩,?_⟩
  · unfold IsSymm
    rw [transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]
  · rw [add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,et,dotProduct_comm x z,hx]
    simp
  · rw [Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
      dotProduct_comm _ x,hw.dotProduct_mulVec_comm (x := x)]
    change t ⬝ᵥ t + t ⬝ᵥ t ≠ 0
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (fun e => ne (dotProduct_self_eq_zero.mp e))

/-- Invertibility of W forces invertibility of Z. -/
theorem unit_of_unit (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (hw : IsUnit W) : IsUnit Z := by
  by_contra hn
  have hd : Z.det = 0 := by
    by_contra hne
    exact hn ((Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨z,zn,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have inc : firstSpace a b Z W ≤ vanishing z := by
    intro P hp
    exact ⟨first_symm pairing hp,mulVec_injective_of_isUnit hw
      ((first_zero pairing rowAxis colAxis hz hp).trans (mulVec_zero _).symm)⟩
  have db : finrank ℝ (firstSpace a b Z W) ≤ 5 := by
    by_contra! e
    have eq := Submodule.eq_of_le_of_finrank_le inc ((vanishing_bound zn).trans e)
    obtain ⟨P,hp,hne⟩ := unit_test (pairing.flip.sym colAxis.ext.1) hw z
    rw [← eq] at hp
    exact hne (first_trace colAxis hp)
  exact zn (Axis.total_inj pairing rowAxis hz (mulVec_injective_of_isUnit hw
    ((first_kernel pairing rowAxis colAxis db hz).trans (mulVec_zero _).symm)))
end
end NLA.Statements.PF01.Eight
