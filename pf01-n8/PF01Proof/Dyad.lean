import PF01Proof.Ranks
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The coefficient total and the correction direction span a positive definite matrix. -/
lemma pd_axis (pairing : Pair a b) (rowAxis : Axis a b X Z f) :
    ∃ k c : ℝ, (k • (∑ i, X i) + c • Z).PosDef := by
  classical
  let A (s : Cut) := a s + a sᶜ
  let B := univ.filter (fun s : Cut => s.card = 4)
  have mem (s : Cut) : s ∈ B ↔ s.card = 4 := by simp [B]
  have ps (s : Cut) (hs : s ∈ B) : (A s).PosSemidef :=
    (pairing.psdA _ ((mem s).mp hs)).add (pairing.psdA _ (card_compl8 ((mem s).mp hs)))
  have pd : (∑ s ∈ B, A s).PosDef := by
    apply pd_of_kernel (posSemidef_sum B ps)
    intro x hx
    by_contra xn
    have kill (s : Cut) (hs : s.card = 4) : a s *ᵥ x = 0 := by
      have hm := (mem s).mpr hs
      rw [← add_sum_erase _ _ hm] at hx
      exact sum_kill (pairing.psdA _ hs) (pairing.psdA _ (card_compl8 hs))
        (sum_kill (ps s hm) (posSemidef_sum _ fun i hi => ps i (mem_erase.mp hi).2) hx)
    obtain ⟨L,hl,hb,hm⟩ := pairing.coords
    have hk (i) : L i *ᵥ x = 0 := by
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i)
      rw [← hc,sum_mulVec]
      exact sum_eq_zero fun j _ => by rw [smul_mulVec,kill _ j.property,smul_zero]
    have := kernel_bound L hl x xn hk (Pair.independent hb)
    simp at this
  refine ⟨B.card, ∑ s ∈ B, offset f s,?_⟩
  have eq : (∑ s ∈ B, A s) = ∑ s ∈ B, ((∑ i, X i) + offset f s • Z) :=
    sum_congr rfl (fun s hs => rowAxis.sums ((mem s).mp hs))
  rw [eq,sum_add_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,← Finset.sum_smul] at pd
  exact pd

/-- The symmetric product cdᵀ + dcᵀ. -/
def dyad (c d : Vec) := vecMulVec c d + vecMulVec d c

/-- Exchanging the two vectors preserves the symmetric product. -/
lemma dyad_comm (c d : Vec) : dyad c d = dyad d c := add_comm _ _

/-- The sum of the two transposed outer products is symmetric. -/
lemma dyad_sym (c d : Vec) : (dyad c d).IsSymm := by
  unfold IsSymm dyad
  rw [transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]

/-- The action of a symmetric product is the sum of the two scaled vectors. -/
lemma dyad_action (c d x : Vec) :
    dyad c d *ᵥ x = (d ⬝ᵥ x) • c + (c ⬝ᵥ x) • d := by
  unfold dyad
  rw [add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec]
  funext i
  change c i * (d ⬝ᵥ x) + d i * (c ⬝ᵥ x) = (d ⬝ᵥ x) * c i + (c ⬝ᵥ x) * d i
  ring

/-- Trace against a symmetric product gives twice the associated bilinear pairing. -/
lemma dyad_trace {A : Mat} (ha : A.IsSymm) (c d : Vec) :
    (dyad c d * A).trace = 2 * (c ⬝ᵥ A *ᵥ d) := by
  rw [trace_mul_comm,dyad,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,trace_add,
    trace_vecMulVec,trace_vecMulVec,dotProduct_comm _ d,ha.dotProduct_mulVec_comm,
    dotProduct_comm _ c,two_mul]

/-- Orthogonality to a symmetric product forces the mixed bilinear pairing to vanish. -/
lemma dyad_orth {c d : Vec} (pairing : Pair a b) (colAxis : Axis b a Y W g) (ew : W = dyad c d)
    {P : Mat} (hp : P ∈ space a) : c ⬝ᵥ (P *ᵥ d) = 0 := by
  have e := Pair.ortho colAxis.ext hp
  rw [ew,dyad_trace (pairing.sym hp)] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

/-- The form of a symmetric product vanishes on the orthogonal complement of either factor. -/
lemma dyad_cross {c d x y : Vec} (ew : W = dyad c d) (hx : c ⬝ᵥ x = 0)
    (hy : c ⬝ᵥ y = 0) : x ⬝ᵥ W *ᵥ y = 0 := by
  rw [ew,dyad_action,hy,zero_smul,add_zero,dotProduct_smul,dotProduct_comm x c,hx,smul_zero]

/-- The images of d under complementary rows are orthogonal for forms in the opposite pencil under the
dyad hypotheses. -/
lemma paired_quadratic {c d : Vec} (pairing : Pair a b) (colAxis : Axis b a Y W g)
    (ew : W = dyad c d)
    (k m : ℝ) {s : Cut} (cutSize : s.card = 4) :
    (a s *ᵥ d) ⬝ᵥ ((k • (∑ i, Y i) + m • W) *ᵥ (a sᶜ *ᵥ d)) = 0 := by
  have he : (a s *ᵥ d) ⬝ᵥ ((b s + b sᶜ) *ᵥ (a sᶜ *ᵥ d)) = 0 := by
    rw [mulVec_mulVec,← pairing.flip.cross cutSize,← mulVec_mulVec,dotProduct_comm,
      (pairing.psdA _ cutSize).isHermitian.isSymm.dotProduct_mulVec_comm,mulVec_mulVec,
      pairing.zero_self cutSize,zero_mulVec,dotProduct_zero]
  have hw := dyad_cross ew (dyad_orth pairing colAxis ew (member _ _ cutSize))
    (dyad_orth pairing colAxis ew (member _ _ (card_compl8 cutSize)))
  rw [colAxis.sums cutSize,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,hw,
    smul_zero,add_zero] at he
  rw [add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul,he,hw,smul_zero,smul_zero,add_zero]

end
end NLA.Statements.PF01.Eight
