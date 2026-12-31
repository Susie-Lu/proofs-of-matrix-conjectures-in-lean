import PF01Proof.Dimensions
import PF01Proof.Cube
import PF01Proof.SwapSpan
namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
/-- A centered configuration of eight points of affine dimension at least three. -/
structure Wide (p : Fin 8 → D) : Prop where
  total : ∑ i, p i = 0
  big : 3 ≤ finrank ℝ (diffs ℝ p univ)

/-- A four-set on which the configuration has nonzero sum. -/
def Good (p : Fin 8 → D) (s : Cut) : Prop := s.card = 4 ∧ ∑ i ∈ s, p i ≠ 0

/-- The span of the factors on good four-sets. -/
def localSpan (p : Fin 8 → D) (a : Family) :=
  Submodule.span ℝ (Set.range fun s : {s : Cut // Good p s} => a s.val)

/-- The complementary factor sums agree with S on all good four-sets. -/
def FixedSum (p : Fin 8 → D) (a : Family) (S : Mat) : Prop :=
  ∀ s : Cut, Good p s → a s + a sᶜ = S

variable {p : Fin 8 → D} {a b : Family} {S T : Mat}

/-- Any subspace containing a wide configuration has dimension at least three. -/
lemma Wide.large (h : Wide p) (U : Submodule ℝ D) (hm : ∀ i, p i ∈ U) : 3 ≤ finrank ℝ U :=
  h.big.trans (Submodule.finrank_mono (diffs_le 0 (fun i _ => U.sub_mem (hm i) (hm 0))))

/-- For a wide configuration the good four-sums determine all coefficients. -/
lemma Wide.detect (h : Wide p) {G : Type} [AddCommGroup G] [Module ℝ G]
    (g : Fin 8 → G) (hg : ∀ s, Good p s → ∑ i ∈ s, g i = 0) (i : Fin 8) : g i = 0 := by
  apply slice_linear univ 3 (by simp) g _ i (mem_univ _)
  intro s _ hs
  exact cube_continue ℝ p h.total h.large g id (by intros; simp only [id]; abel)
    (fun t ht hn => hg t ⟨ht,hn⟩) s hs

/-- A wide configuration has a good four-set. -/
lemma Wide.exists_good (h : Wide p) : ∃ s, Good p s := by
  by_contra! hn
  have e : ∀ i, p i = 0 := h.detect p fun s hs => (hn s hs).elim
  have := h.large ⊥ (fun i => by simp [e])
  simp at this

omit [FiniteDimensional ℝ D] in
/-- Goodness is invariant under taking complements. -/
lemma Wide.compl (h : Wide p) {s : Cut} (hs : Good p s) : Good p sᶜ := by
  refine ⟨card_compl8 hs.1,fun he => hs.2 ?_⟩
  have e := sum_add_sum_compl s p
  rwa [he,add_zero,h.total] at e

omit [Module ℝ D] [FiniteDimensional ℝ D] in
/-- The span on good four-sets lies in the full factor span. -/
lemma local_le (p : Fin 8 → D) (a : Family) : localSpan p a ≤ space a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact member _ _ s.property.1

omit [Module ℝ D] [FiniteDimensional ℝ D] in
/-- A factor on a good four-set belongs to the local span. -/
lemma local_mem (a : Family) {s : Cut} (hs : Good p s) : a s ∈ localSpan p a :=
  Submodule.subset_span ⟨⟨s,hs⟩,rfl⟩

namespace Pair

/-- The good rows alone span representatives for all eight trace coordinates. -/
lemma local_coords (pairing : Pair a b) (wide : Wide p) :
    ∃ X : Fin 8 → Mat, (∀ i, X i ∈ localSpan p a) ∧
    ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t := by
  obtain ⟨Y,_,hb,hm⟩ := pairing.coords
  let U := localSpan p a ⊔ extra a b
  have inc (i : Fin 8) : Y i ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    refine wide.detect (fun j => U.mkQ (Y j)) ?_ i
    intro s hs
    rw [← map_sum]
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    have ha : a s ∈ U := Submodule.mem_sup_left (local_mem a hs)
    have he : a s - ∑ j ∈ s, Y j ∈ U := Submodule.mem_sup_right (pairing.correction hb hm s hs.1)
    simpa using U.sub_mem ha he
  choose X hx E he eq using fun i => Submodule.mem_sup.mp (inc i)
  refine ⟨X,hx,fun i t ht => ?_⟩
  have heq := hb i t ht
  rwa [← eq i,Matrix.add_mul,trace_add,(he i).2 t ht,add_zero] at heq

/-- A common complementary sum on the good four-sets is positive definite. -/
lemma fixed_pd (pairing : Pair a b) (wide : Wide p) (rowFixed : FixedSum p a S) : S.PosDef := by
  obtain ⟨s,hs⟩ := wide.exists_good
  have ps : S.PosSemidef := by
    rw [← rowFixed s hs]
    exact (pairing.psdA s hs.1).add (pairing.psdA _ (card_compl8 hs.1))
  apply pd_of_kernel ps
  intro x hx
  by_contra xn
  have hk (t : Cut) (ht : Good p t) : a t *ᵥ x = 0 := by
    rw [← rowFixed t ht] at hx
    exact sum_kill (pairing.psdA t ht.1) (pairing.psdA _ (card_compl8 ht.1)) hx
  obtain ⟨X,hm,hb⟩ := pairing.local_coords wide
  classical
  have hh (i : Fin 8) : X i *ᵥ x = 0 := by
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i)
    rw [← hg,sum_mulVec]
    exact sum_eq_zero fun j _ => by rw [smul_mulVec,hk _ j.property,smul_zero]
  have := kernel_bound X (fun i => pairing.sym (local_le _ _ (hm i))) x xn hh (independent hb)
  simp at this

/-- Factors at the same four-set annihilate each other. -/
lemma zero_self (pairing : Pair a b) {s : Cut} (cutSize : s.card = 4) : a s * b s = 0 := by
  apply product_zero (pairing.psdA _ cutSize) (pairing.psdB _ cutSize)
  rw [pairing.entry _ _ cutSize cutSize,miss_sum]
  simp

/-- Multiplying a row by the column sum gives the row sum times the complementary column. -/
lemma cross (pairing : Pair a b) {s : Cut} (cutSize : s.card = 4) :
    a s * (b s + b sᶜ) = (a s + a sᶜ) * b sᶜ := by
  rw [Matrix.mul_add,Matrix.add_mul,pairing.zero_self cutSize,pairing.zero_self (card_compl8 cutSize),zero_add,add_zero]

end Pair
end
end NLA.Statements.PF01.Eight

namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
variable {p : Fin 8 → D} {a b : Family} {S T : Mat}

/-- For symmetric X and positive definite S the matrix X S⁻¹ X is PSD. -/
lemma sandwich_psd {X : Mat} (hx : X.IsSymm) (hs : S.PosDef) : (X * S⁻¹ * X).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,hx.eq] using
    hs.inv.posSemidef.conjTranspose_mul_mul_same X

/-- Zero trace pairing of X S⁻¹ X with positive definite T forces symmetric X to vanish. -/
lemma sandwich_zero {X : Mat} (hx : X.IsSymm) (hs : S.PosDef) (ht : T.PosDef)
    (h : (X * (S⁻¹ * X * T)).trace = 0) : X = 0 := by
  have e := product_zero (sandwich_psd hx hs) ht.posSemidef (by simpa only [Matrix.mul_assoc] using h)
  have eq := ht.isUnit.mul_right_cancel (e.trans (Matrix.zero_mul T).symm)
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  apply pd_kernel hs.inv
  apply quad_zero hs.inv.posSemidef
  have z := congrArg (fun A : Mat => A *ᵥ v) eq
  rw [← mulVec_mulVec,← mulVec_mulVec,zero_mulVec] at z
  rw [dotProduct_comm, hx.dotProduct_mulVec_comm,z,dotProduct_zero]

namespace Pair

/-- With fixed complementary sums S and T the map A ↦ S⁻¹ A T gives the complementary column on good
sets. -/
lemma transport (pairing : Pair a b) (wide : Wide p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T)
    {s : Cut} (hs : Good p s) : S⁻¹ * a s * T = b sᶜ := by
  have hh := pairing.cross hs.1
  rw [rowFixed s hs,colFixed s hs] at hh
  rw [Matrix.mul_assoc,hh,← Matrix.mul_assoc,nonsing_inv_mul S
    ((Matrix.isUnit_iff_isUnit_det S).mp (pairing.fixed_pd wide rowFixed).isUnit),Matrix.one_mul]

/-- With both sums fixed, trace against the columns separates the local row span. -/
lemma local_faithful (pairing : Pair a b) (wide : Wide p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T)
    {X : Mat} (hx : X ∈ localSpan p a) (he : X ∈ extra a b) : X = 0 := by
  classical
  apply sandwich_zero (pairing.sym he.1) (pairing.fixed_pd wide rowFixed) (pairing.flip.fixed_pd wide colFixed)
  apply ortho he
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [Matrix.mul_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro j _
  rw [Matrix.mul_smul,Matrix.smul_mul,pairing.transport wide rowFixed colFixed j.property]
  exact (space b).smul_mem _ (member b _ (card_compl8 j.property.1))

/-- Each good row is idempotent with respect to the product X S⁻¹ Y. -/
lemma local_square (pairing : Pair a b) (wide : Wide p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T)
    {s : Cut} (hs : Good p s) : a s * S⁻¹ * a s = a s := by
  apply (pairing.flip.fixed_pd wide colFixed).isUnit.mul_right_cancel
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc S⁻¹,pairing.transport wide rowFixed colFixed hs,
    ← colFixed s hs,Matrix.mul_add,pairing.zero_self hs.1,zero_add]

/-- Two fixed sums on a wide configuration yield a new factorization with row dimension eight. -/
lemma affine_of_fixed (pairing : Pair a b) (wide : Wide p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T) :
    ∃ A, Pair A b ∧ dim A = 8 := by
  obtain ⟨X,hm,hx⟩ := pairing.local_coords wide
  let A : Family := fun s => ∑ i ∈ s, X i
  have eq (s : Cut) (hs : Good p s) : a s = A s := by
    apply sub_eq_zero.mp
    exact pairing.local_faithful wide rowFixed colFixed
      ((localSpan p a).sub_mem (local_mem a hs) ((localSpan p a).sum_mem (fun i _ => hm i)))
      (pairing.correction hx (fun i => local_le _ _ (hm i)) s hs.1)
  have e (s : Cut) (hs : s.card = 4) : A s * S⁻¹ * A s = A s := by
    apply sub_eq_zero.mp
    refine cube_continue ℝ p wide.total wide.large X (fun M => M * S⁻¹ * M - M) ?_ ?_ s hs
    · intro x y z w
      simp only [Matrix.add_mul,Matrix.mul_add]
      abel
    · intro t ht hn
      change A t * S⁻¹ * A t - A t = 0
      rw [← eq t ⟨ht,hn⟩,pairing.local_square wide rowFixed colFixed ⟨ht,hn⟩,sub_self]
  have hh : Pair A b := by
    refine ⟨?_,pairing.psdB,?_⟩
    · intro s hs
      have sy : (A s).IsSymm := sym_sum _ _ fun i _ => pairing.sym (local_le _ _ (hm i))
      have he := sandwich_psd sy (pairing.fixed_pd wide rowFixed)
      rwa [e s hs] at he
    · intro s t hs ht
      simp only [A,Finset.sum_mul,trace_sum,hx _ _ ht]
  refine ⟨A,hh,?_⟩
  have le : space A ≤ Submodule.span ℝ (Set.range X) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i,rfl⟩
  have d := Submodule.finrank_mono le
  rw [finrank_span_eq_card (independent hx), Fintype.card_fin] at d
  change dim A ≤ 8 at d
  have := hh.split_dim
  omega

end Pair
end
end NLA.Statements.PF01.Eight
