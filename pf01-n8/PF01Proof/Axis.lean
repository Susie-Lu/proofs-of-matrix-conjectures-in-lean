import PF01Proof.Weights
namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module
noncomputable section

/-- The sum of the scalar corrections on a cut and its complement. -/
def offset (f : Cut → ℝ) (s : Cut) := f s + f sᶜ

/-- A decomposition into four-sums of trace coordinates plus multiples of one nonzero kernel
direction. -/
structure Axis (a b : Family) (X : Fin 8 → Mat) (Z : Mat) (f : Cut → ℝ) : Prop where
  coord : ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t
  mem : ∀ i, X i ∈ space a
  nz : Z ≠ 0
  ext : Z ∈ extra a b
  rep : ∀ s : Cut, s.card = 4 → a s = (∑ i ∈ s, X i) + f s • Z

variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A nine-dimensional factor span admits a one-direction correction to the dual four-sums. -/
theorem Pair.axis (pairing : Pair a b) (rowDim : dim a = 9) : ∃ X Z f, Axis a b X Z f := by
  have hz : finrank ℝ (extra a b) = 1 := by have := pairing.split_dim; omega
  obtain ⟨Z,hZ⟩ := finrank_le_one_iff.mp hz.le
  have hn : Z.val ≠ 0 := by
    intro e
    have eq : extra a b = ⊥ := by
      apply eq_bot_iff.mpr
      intro A hA
      obtain ⟨c,hc⟩ := hZ ⟨A,hA⟩
      have he : c • Z.val = A := congrArg Subtype.val hc
      rw [e,smul_zero] at he
      exact he.symm
    rw [eq,finrank_bot] at hz
    contradiction
  obtain ⟨X,_,hb,hm⟩ := pairing.coords
  have aux (s : Cut) (hs : s.card = 4) : ∃ c : ℝ, a s = (∑ i ∈ s, X i) + c • Z.val := by
    obtain ⟨c,hc⟩ := hZ ⟨_,pairing.correction hb hm s hs⟩
    have he : c • Z.val = a s - ∑ i ∈ s, X i := congrArg Subtype.val hc
    exact ⟨c,by rw [he]; abel⟩
  choose! f hf using aux
  exact ⟨X,Z.val,f,hb,hm,hn,Z.property,hf⟩

/-- Read off centered coordinates by trace pairing with the coefficient matrices. -/
def testMap (X : Fin 8 → Mat) : Mat →ₗ[ℝ] Coord where
  toFun B i := (((1/8 : ℝ) • (∑ j, X j) - X i) * B).trace
  map_add' A B := by funext i; simp [Matrix.mul_add]
  map_smul' c A := by funext i; simp

namespace Axis
/-- The coefficient total belongs to the factor span. -/
lemma total_mem (h : Axis a b X Z f) : ∑ i, X i ∈ space a :=
  (space a).sum_mem (fun i _ => h.mem i)

/-- A complementary sum differs from the coefficient total by the offset times the axis. -/
lemma sums (h : Axis a b X Z f) {s : Cut} (cutSize : s.card = 4) :
    a s + a sᶜ = (∑ i, X i) + offset f s • Z := by
  rw [h.rep s cutSize,h.rep sᶜ (card_compl8 cutSize),← sum_add_sum_compl s X,offset,add_smul]
  abel

/-- The centered trace coordinates of a factor give its centered cut vector. -/
lemma on_factor (h : Axis a b X Z f) {s : Cut} (cutSize : s.card = 4) :
    testMap X (b s) = ∑ i ∈ s, center i := by
  have e : ∑ i, miss i s = (4 : ℝ) := by
    rw [miss_sum,univ_inter,card_compl8 cutSize]
    norm_num
  funext i
  change (((1/8 : ℝ) • (∑ j, X j) - X i) * b s).trace = _
  rw [Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,Finset.sum_mul,trace_sum,center_eval s cutSize]
  simp only [h.coord _ _ cutSize,e,smul_eq_mul]
  ring

/-- The trace coordinates vanish on the opposite trace kernel. -/
lemma on_extra (h : Axis a b X Z f) (hw : W ∈ extra b a) : testMap X W = 0 := by
  funext i
  change (((1/8 : ℝ) • (∑ j, X j) - X i) * W).trace = 0
  rw [trace_mul_comm]
  exact Pair.ortho hw ((space a).sub_mem ((space a).smul_mem _ h.total_mem) (h.mem i))

/-- The opposite coefficient total has zero centered coordinates. -/
lemma on_total (h : Axis a b X Z f) (k : Axis b a Y W g) : testMap X (∑ i, Y i) = 0 := by
  obtain ⟨s,hs⟩ : ∃ s : Cut, s.card = 4 := ⟨{0,1,2,3},by decide⟩
  have e := congrArg (testMap X) (k.sums hs)
  rw [map_add,map_add,map_smul,h.on_extra k.ext,smul_zero,add_zero,h.on_factor hs,
    h.on_factor (card_compl8 hs),sum_add_sum_compl,center_sum] at e
  exact e.symm
end Axis
end
end NLA.Statements.PF01.Eight
