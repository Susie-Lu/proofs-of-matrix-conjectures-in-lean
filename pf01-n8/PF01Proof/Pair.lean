import PF01Proof.Nine

namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module
noncomputable section
abbrev Cut := Finset (Fin 8)
abbrev Family := Cut → Mat

/-- The linear span of the factors indexed by four-sets. -/
def space (a : Family) : Submodule ℝ Mat :=
  Submodule.span ℝ (Set.range fun s : {s : Cut // s.card = 4} => a s.1)

/-- The dimension of the factor span. -/
def dim (a : Family) := finrank ℝ (space a)

/-- Each four-set factor belongs to the family span. -/
lemma member (a : Family) (s : Cut) (cutSize : s.card = 4) : a s ∈ space a :=
  Submodule.subset_span ⟨⟨s,cutSize⟩,rfl⟩

/-- The part of the first span trace-orthogonal to the second. -/
def extra (a b : Family) : Submodule ℝ Mat where
  carrier := {Z | Z ∈ space a ∧ ∀ t : Cut, t.card = 4 → (Z * b t).trace = 0}
  zero_mem' := ⟨(space a).zero_mem, by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨(space a).add_mem hx hy, fun t ht => by
      rw [Matrix.add_mul, trace_add, ex t ht, ey t ht, add_zero]⟩
  smul_mem' := by
    rintro c X ⟨hx,ex⟩
    exact ⟨(space a).smul_mem c hx, fun t ht => by
      rw [Matrix.smul_mul, trace_smul, ex t ht, smul_zero]⟩

/-- The complementary sums lie in one affine line, possibly degenerating to a point. -/
def Line (a : Family) : Prop :=
  ∃ (C F : Mat) (u : Cut → ℝ), ∀ s : Cut, s.card = 4 → a s + a sᶜ = C + u s • F

/-- Summing the missing-element indicators over s counts the elements of s outside t. -/
lemma miss_sum (s t : Finset (Fin 8)) : ∑ i ∈ s, miss i t = ((s ∩ tᶜ).card : ℝ) := by
  have e (i : Fin 8) : miss i t = if i ∈ tᶜ then 1 else 0 := by
    by_cases hi : i ∈ t <;> simp [miss, hi]
  rw [sum_congr rfl (fun i _ => e i), sum_boole, filter_mem_eq_inter]

/-- The complemented intersection table is symmetric on four-sets. -/
lemma miss_swap (s t : Finset (Fin 8)) (cutSize : s.card = 4) (cutSizeT : t.card = 4) :
    ∑ i ∈ s, miss i t = ∑ i ∈ t, miss i s := by
  rw [miss_sum, miss_sum]
  have e1 := card_sdiff_add_card_inter s t
  have e2 := card_sdiff_add_card_inter t s
  rw [sdiff_eq_inter_compl] at e1 e2
  rw [inter_comm t s] at e2
  exact_mod_cast (show (s ∩ tᶜ).card = (t ∩ sᶜ).card by omega)

/-- Sums over a slice complement, written with the complement table. -/
lemma sum_miss_compl (g : Fin 8 → ℝ) (u : Finset (Fin 8)) :
    ∑ j, g j * miss j uᶜ = ∑ j ∈ u, g j := by
  simp only [miss, mem_compl, mul_ite, mul_zero, mul_one, ite_not]
  rw [sum_ite_mem, univ_inter]

/-- The complemented order-eight factorization, on the 4-subsets of `Fin 8` on both sides. -/
structure Pair (a b : Finset (Fin 8) → Mat) : Prop where
  psdA : ∀ s : Finset (Fin 8), s.card = 4 → (a s).PosSemidef
  psdB : ∀ t : Finset (Fin 8), t.card = 4 → (b t).PosSemidef
  entry : ∀ s t : Finset (Fin 8), s.card = 4 → t.card = 4 →
    (a s * b t).trace = ∑ i ∈ s, miss i t

namespace Pair

variable {a b : Finset (Fin 8) → Mat}

/-- Interchanging the factors preserves the complemented trace table. -/
lemma flip (pairing : Pair a b) : Pair b a :=
  ⟨pairing.psdB, pairing.psdA, fun s t hs ht => by
    rw [trace_mul_comm, pairing.entry t s ht hs, miss_swap t s ht hs]⟩

/-- A difference of rows realizes the difference of two missing-element indicators. -/
lemma difference (pairing : Pair a b) (i j : Fin 8) :
    ∃ D : Mat, D.IsSymm ∧
      (∀ t : Finset (Fin 8), t.card = 4 → (D * b t).trace = miss i t - miss j t) ∧
      D ∈ space a := by
  obtain ⟨r, _, hc, hi, hj⟩ := room univ i j 3 (by simp)
  have h₁ : (insert i r).card = 4 := by rw [card_insert_of_notMem hi, hc]
  have h₂ : (insert j r).card = 4 := by rw [card_insert_of_notMem hj, hc]
  refine ⟨a (insert i r) - a (insert j r),
    (pairing.psdA _ h₁).isHermitian.isSymm.sub (pairing.psdA _ h₂).isHermitian.isSymm, ?_, ?_⟩
  · intro t ht
    rw [Matrix.sub_mul, trace_sub, pairing.entry _ t h₁ ht, pairing.entry _ t h₂ ht, sum_insert hi,
      sum_insert hj]
    ring
  · exact (space a).sub_mem (member a _ h₁) (member a _ h₂)

/-- Dual coordinates from row differences. -/
lemma coords (pairing : Pair a b) : ∃ X : Fin 8 → Mat, (∀ i, (X i).IsSymm) ∧
    (∀ i (t : Finset (Fin 8)), t.card = 4 → (X i * b t).trace = miss i t) ∧
    ∀ i, X i ∈ space a := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show 4 ≤ (univ : Finset (Fin 8)).card by simp)
  choose D hd hp hz using pairing.difference
  refine ⟨fun i => (1/4 : ℝ) • (a s + ∑ j ∈ s, D i j), ?_, ?_, ?_⟩
  · exact fun i => ((pairing.psdA s hs).isHermitian.isSymm.add
      (sym_sum s (D i) (fun j _ => hd i j))).smul _
  · intro i t ht
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.add_mul, trace_add, pairing.entry s t hs ht,
      Finset.sum_mul, trace_sum]
    simp only [hp _ _ t ht, sum_sub_distrib, sum_const, hs, nsmul_eq_mul]
    push_cast
    ring
  · intro i
    exact (space a).smul_mem _ ((space a).add_mem (member a _ hs)
      ((space a).sum_mem (fun j _ => hz i j)))

/-- The trace table detects every coefficient of a linear combination of dual coordinates. -/
lemma detect {X : Fin 8 → Mat}
    (hb : ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t)
    (g : Fin 8 → ℝ) (hz : ∀ t : Cut, t.card = 4 →
      ((∑ i, g i • X i) * b t).trace = 0) : ∀ i, g i = 0 := by
  intro i
  refine slice_linear univ 3 (by simp) g ?_ i (mem_univ _)
  intro u _ hu
  rw [← sum_miss_compl]
  have he := hz uᶜ (card_compl8 hu)
  simpa only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hb _ _ (card_compl8 hu),
    smul_eq_mul] using he

/-- The eight dual coordinates are linearly independent. -/
lemma independent {X : Fin 8 → Mat}
    (hb : ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t) :
    LinearIndependent ℝ X := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  exact detect hb g (by simp [hg])

/-- Subtracting the corresponding sum of dual coordinates from a row gives a trace-kernel element. -/
lemma correction (pairing : Pair a b) {X : Fin 8 → Mat}
    (hb : ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t)
    (hm : ∀ i, X i ∈ space a) (s : Cut) (cutSize : s.card = 4) :
    a s - ∑ i ∈ s, X i ∈ extra a b := by
  refine ⟨(space a).sub_mem (member a s cutSize) ((space a).sum_mem fun i _ => hm i), ?_⟩
  intro t ht
  rw [Matrix.sub_mul, trace_sub, pairing.entry _ _ cutSize ht, Finset.sum_mul, trace_sum]
  simp only [hb _ t ht, sub_self]

end Pair
end
end NLA.Statements.PF01.Eight
