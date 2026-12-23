import IE25ThreeD.Quadratic3
/-! # A unit Rayleigh quotient on the complement of the kernel -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Matrix Finset
open scoped Classical
variable {h r : ℝ} {e : Pt h → ℝ}

/-- Positive pivots make the preconditioner positive definite. -/
lemma qm_definite (hh : 0 < h) (hp : ∀ p, 0 < e p) (x : Pt h → ℝ) :
    0 ≤ qm e x ∧ (qm e x = 0 → x = 0) := by
  rw [qm,M_energy]
  have nn (p : Pt h) (_ : p ∈ (univ : Finset (Pt h))) :
      0 ≤ (e p * x p - neighborSum x p)^2 / e p := div_nonneg (sq_nonneg _) (hp p).le
  refine ⟨sum_nonneg nn,?_⟩
  intro hz
  by_contra hne
  obtain ⟨p,hp0⟩ := Function.ne_iff.mp hne
  obtain ⟨q,hq,hmax⟩ := exists_max_image (univ.filter (fun q => x q ≠ 0)) rank
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp0⟩⟩
  have hn : neighborSum x q = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (forward_nonneg hh q i).eq_or_lt with he|he
    · rw [← he,zero_mul]
    · have hx : x i = 0 := by
        by_contra hni
        exact (rank_lt (before_of_forward_pos he)).not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,hni⟩))
      rw [hx,mul_zero]
  have hq0 := (sum_eq_zero_iff_of_nonneg nn).mp hz q (mem_univ _)
  have hqp := hp q
  have hxq := (mem_filter.mp hq).2
  rw [hn,sub_zero] at hq0
  exact (div_pos (sq_pos_of_ne_zero (mul_ne_zero hqp.ne' hxq)) hqp).ne' hq0

/-- Coordinate vector supported at a single vertex. -/
def spike (p : Pt h) (q : Pt h) : ℝ := if p = q then 1 else 0

/-- At the first vertex the preconditioner and the Neumann matrix have the same column. -/
lemma first_column (he : IsPMILU h r e) (hp : ∀ p, 0 < e p)
    (p : Pt h) (hf : ∀ q, ¬ Before q p) :
    M h e *ᵥ spike p = A h *ᵥ spike p := by
  have hz (q : Pt h) : forward q p = 0 := ite_eq_right (hf q)
  have hw (q : Pt h) : forward p q = w h q.val p.val := by
    simpa [hz] using forward_split q p
  have hv : diagonal (fun q => (e q)⁻¹) *ᵥ ((diagonal e + (L h)ᵀ) *ᵥ spike p) = spike p := by
    ext q
    rw [mulVec_diagonal,factor_row]
    simp [neighborSum,spike,hz,(hp q).ne']
  rw [M,← mulVec_mulVec,← mulVec_mulVec,hv,add_mulVec]
  ext q
  rw [Pi.add_apply,mulVec_diagonal]
  have ha : e p = a h p := by rw [he p,ite_eq_left hf]
  by_cases hq : p = q
  · subst q
    simp [mulVec,dotProduct,spike,L_eq,hz,ha,A]
  · simp [mulVec,dotProduct,spike,L_eq,hw,hq,Ne.symm hq,A]

/-- The preconditioner is definite and the first coordinate vector has quotient one and is M-orthogonal to
the kernel. -/
theorem unit_witness : WitnessPart := by
  intro h r hh hs hr e he
  have hp := fun p => (pivot_bounds hh hs hr he p).1
  constructor
  · intro x
    obtain ⟨hn,hz⟩ := qm_definite hh hp x
    exact ⟨hn,fun hq => by rw [hz hq]; simp [qa]⟩
  obtain ⟨p,_,hm⟩ := exists_min_image (univ : Finset (Pt h)) rank
    ⟨⟨(0,0,0),origin_mem hh⟩,mem_univ _⟩
  have hf : ∀ q, ¬ Before q p := fun q hb => (rank_lt hb).not_ge (hm q (mem_univ _))
  have hcol := first_column he hp p hf
  refine ⟨spike p,?_,?_,by rw [qm,hcol]; rfl⟩
  · intro z hz
    have ht : (A h)ᵀ = A h := by
      ext i j
      by_cases hij : i = j
      · subst j; rfl
      · simp [A,hij,Ne.symm hij,w_symm j.val i.val]
    rw [hcol,dotProduct_mulVec,← mulVec_transpose,ht,hz,zero_dotProduct]
  · have hd (x : Pt h → ℝ) : spike p ⬝ᵥ x = x p := by
      simp [spike,dotProduct]
    rw [qa,hd]
    change 0 < (fun q => A h p q) ⬝ᵥ spike p
    rw [dotProduct_comm,hd]
    simpa [A] using (positive_connected hh hs).1 p

end NLA.Statements.IE25ThreeD
end
