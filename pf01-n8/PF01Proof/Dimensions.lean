import PF01Proof.Pair

namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module
noncomputable section
namespace Pair
variable {a b : Family}

/-- Each factor span has dimension eight plus the dimension of its trace kernel. -/
theorem split_dim (pairing : Pair a b) : dim a = 8 + finrank ℝ (extra a b) := by
  obtain ⟨X,_,hb,hm⟩ := pairing.coords
  let U := Submodule.span ℝ (Set.range X)
  have d : U ⊓ extra a b = ⊥ := by
    apply eq_bot_iff.mpr
    intro Y hy
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show Y ∈ U from hy.1)
    have hg := detect hb g hy.2.2
    simp [hg]
  have e : U ⊔ extra a b = space a := by
    apply le_antisymm
    · refine sup_le (Submodule.span_le.mpr ?_) (fun Z hz => hz.1)
      rintro _ ⟨i,rfl⟩
      exact hm i
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨s,hs⟩,rfl⟩
      exact Submodule.mem_sup.mpr ⟨∑ i ∈ s, X i,
        U.sum_mem (fun i _ => Submodule.subset_span ⟨i,rfl⟩),
        _, pairing.correction hb hm s hs, by abel⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U (extra a b)
  rw [d, e, show finrank ℝ U = 8 by unfold U; rw [finrank_span_eq_card (independent hb)]; simp] at eq
  simpa [dim] using eq

/-- Every matrix in the factor span is symmetric. -/
lemma sym (pairing : Pair a b) {Y : Mat} (hy : Y ∈ space a) : Y.IsSymm := by
  unfold space at hy
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  exact sym_comb _ (fun s => (pairing.psdA s.1 s.2).isHermitian.isSymm) g

/-- A trace-kernel element is orthogonal to the entire opposite span. -/
lemma ortho {Z Y : Mat} (hz : Z ∈ extra a b) (hy : Y ∈ space b) :
    (Z * Y).trace = 0 := by
  unfold space at hy
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  rw [Matrix.mul_sum, trace_sum]
  exact sum_eq_zero fun s _ => by rw [Matrix.mul_smul, trace_smul, hz.2 _ s.2, smul_zero]

/-- The two span dimensions sum to at most eighteen. -/
theorem sylvester (pairing : Pair a b) : dim a + dim b ≤ 18 := by
  let U := extra a b ⊔ space b
  have d : extra a b ⊓ space b = ⊥ := by
    apply eq_bot_iff.mpr
    intro Y hy
    exact sq_trace_zero (pairing.flip.sym hy.2) (ortho hy.1 hy.2)
  have sy (Z : U) : Z.val.IsSymm := by
    obtain ⟨X,hx,Y,hy,e⟩ := Submodule.mem_sup.mp Z.property
    rw [← e]
    exact (pairing.sym hx.1).add (pairing.flip.sym hy)
  have bd := sym_bound _ (fun i => sy (finBasis ℝ U i))
    ((finBasis ℝ U).linearIndependent.map' U.subtype (Submodule.ker_subtype U))
  rw [Fintype.card_fin] at bd
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (extra a b) (space b)
  rw [d, finrank_bot, add_zero] at eq
  rw [pairing.split_dim]
  change 8 + _ + finrank ℝ (space b) ≤ 18
  unfold U at bd
  omega

/-- In a span of dimension at most nine the complementary sums are collinear. -/
theorem line (pairing : Pair a b) (ha : dim a ≤ 9) : Line a := by
  have hz : finrank ℝ (extra a b) ≤ 1 := by have := pairing.split_dim; omega
  obtain ⟨F,hF⟩ := finrank_le_one_iff.mp hz
  obtain ⟨X,_,hb,hm⟩ := pairing.coords
  have ex (s : Cut) (hs : s.card = 4) : ∃ u : ℝ, a s + a sᶜ = (∑ i, X i) + u • F.val := by
    have hZ := (extra a b).add_mem (pairing.correction hb hm s hs)
      (pairing.correction hb hm sᶜ (card_compl8 hs))
    obtain ⟨u,hu⟩ := hF ⟨_,hZ⟩
    have e := congrArg Subtype.val hu
    change u • F.val = _ - _ + (_ - _) at e
    refine ⟨u,?_⟩
    rw [e, ← sum_add_sum_compl s X]
    abel
  choose! u hu using ex
  exact ⟨_,F.val,u,hu⟩

end Pair
end
end NLA.Statements.PF01.Eight
