import IE24Planar.Defs
set_option autoImplicit false
namespace NLA.Statements.IE24Planar.GridOrder

open NLA.Statements.IE24Planar MeasureTheory Matrix

/-- For bounded `Ω` and `h > 0`, only finitely many cells meet `Ω`. -/
theorem finite_meets {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) {h : ℝ} (hh : 0 < h) :
    {p : ℤ × ℤ | (cell h p ∩ Ω).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : ℝ × ℝ)
  have hc : R / h ≤ ⌈R / h⌉ := Int.le_ceil _
  have hRh : R ≤ ⌈R / h⌉ * h := by rwa [div_le_iff₀ hh] at hc
  have key : ∀ (k : ℤ) (x : ℝ), (k : ℝ) * h - h / 2 ≤ x → x ≤ (k : ℝ) * h + h / 2 → |x| ≤ R →
      -(⌈R / h⌉ + 1) ≤ k ∧ k ≤ ⌈R / h⌉ + 1 := by
    intro k x hx1 hx2 hx
    have hxa := abs_le.mp hx
    constructor
    · have hlt : ((-(⌈R / h⌉ + 1) : ℤ) : ℝ) * h < (k : ℝ) * h := by push_cast; nlinarith
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hh.le).le
    · have hlt : (k : ℝ) * h < ((⌈R / h⌉ + 1 : ℤ) : ℝ) * h := by push_cast; nlinarith
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hh.le).le
  apply Set.Finite.subset
    ((Finset.Icc (-(⌈R / h⌉ + 1)) (⌈R / h⌉ + 1) ×ˢ Finset.Icc (-(⌈R / h⌉ + 1)) (⌈R / h⌉ + 1) :
      Finset (ℤ × ℤ)).finite_toSet)
  rintro p ⟨z, hzc, hzΩ⟩
  have hz := hR hzΩ
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have h1 : |z.1| ≤ R := by have := norm_fst_le z; rw [Real.norm_eq_abs] at this; linarith
  have h2 : |z.2| ≤ R := by have := norm_snd_le z; rw [Real.norm_eq_abs] at this; linarith
  rw [cell, Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hzc
  obtain ⟨a1, b1⟩ := key p.1 z.1 hzc.1.1 hzc.1.2 h1
  obtain ⟨a2, b2⟩ := key p.2 z.2 hzc.2.1 hzc.2.2 h2
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩

/-- For bounded `Ω` and `h > 0` the retained points are exactly the cells meeting `Ω`. -/
theorem mem_retained_iff {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) {h : ℝ} (hh : 0 < h) (p : ℤ × ℤ) :
    p ∈ retained h Ω ↔ (cell h p ∩ Ω).Nonempty := by
  classical
  have hf := finite_meets hΩ hh
  unfold retained
  rw [dite_eq_left hf, Set.Finite.mem_toFinset]
  rfl

open Classical in
/-- The number of points before `p` in the lexicographic order. -/
noncomputable def rank {h : ℝ} {Ω : Set (ℝ × ℝ)} (p : Pt h Ω) : ℕ :=
  (Finset.univ.filter (fun q : Pt h Ω => Before q p)).card

/-- Lexicographic precedence strictly increases the number of earlier vertices. -/
theorem rank_lt {h : ℝ} {Ω : Set (ℝ × ℝ)} {q p : Pt h Ω} (hqp : Before q p) : rank q < rank p := by
  classical
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hqp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_irrefl _
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact lt_trans hs hqp

open Classical in
/-- RILU pivots, defined by well-founded recursion on the lexicographic rank. -/
noncomputable def riluPivots (h : ℝ) (Ω : Set (ℝ × ℝ)) (r : ℝ) : Pt h Ω → ℝ :=
  (measure (rank (h := h) (Ω := Ω))).wf.fix fun p rec =>
    a h Ω p - ∑ q ∈ (Finset.univ.filter (fun q : Pt h Ω => Before q p ∧ 0 < w h Ω p.1 q.1)).attach,
      (w h Ω p.1 q.1.1 / rec q.1 (rank_lt (Finset.mem_filter.mp q.2).2.1)) *
        (w h Ω p.1 q.1.1 + (1 - r) *
          ∑ s ∈ Finset.univ.filter (fun s : Pt h Ω => Before q.1 s ∧ s ≠ p), w h Ω q.1.1 s.1)

/-- Lexicographic recursion gives a solution of the RILU recurrence for every parameter. -/
theorem exists_isRILU (h : ℝ) (Ω : Set (ℝ × ℝ)) (r : ℝ) : ∃ e : Pt h Ω → ℝ, IsRILU h Ω r e := by
  classical
  refine ⟨riluPivots h Ω r, fun p => ?_⟩
  rw [riluPivots, WellFounded.fix_eq]
  congr 1
  conv_rhs => rw [← Finset.sum_attach]

open Classical in
/-- PMILU pivots, defined by well-founded recursion on the lexicographic rank. -/
noncomputable def pmiluPivots (h : ℝ) (Ω : Set (ℝ × ℝ)) (ε : ℝ) : Pt h Ω → ℝ :=
  (measure (rank (h := h) (Ω := Ω))).wf.fix fun p rec =>
    if (∀ q : Pt h Ω, ¬ Before q p) then a h Ω p
    else (1 + ε) * a h Ω p -
      ∑ q ∈ (Finset.univ.filter (fun q : Pt h Ω => Before q p ∧ 0 < w h Ω p.1 q.1)).attach,
        (w h Ω p.1 q.1.1 / rec q.1 (rank_lt (Finset.mem_filter.mp q.2).2.1)) *
          ∑ s ∈ Finset.univ.filter (fun s : Pt h Ω => Before q.1 s), w h Ω q.1.1 s.1

/-- Lexicographic recursion gives a solution of the PMILU recurrence for every parameter. -/
theorem exists_isPMILU (h : ℝ) (Ω : Set (ℝ × ℝ)) (ε : ℝ) : ∃ e : Pt h Ω → ℝ, IsPMILU h Ω ε e := by
  classical
  refine ⟨pmiluPivots h Ω ε, fun p => ?_⟩
  rw [pmiluPivots, WellFounded.fix_eq]
  split_ifs with hfirst
  · rfl
  · congr 1
    conv_rhs => rw [← Finset.sum_attach]

end NLA.Statements.IE24Planar.GridOrder
