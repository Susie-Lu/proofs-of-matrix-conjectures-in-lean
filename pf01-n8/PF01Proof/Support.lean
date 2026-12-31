import PF01Proof.Rigidity
namespace NLA.Statements.PF01.Eight.Support
open Nine Matrix Module Finset
noncomputable section
variable {T : Mat} {c : Vec}

/-- Differences on disjoint index pairs are orthogonal for the form T. -/
def Orth (T : Mat) (p : Idx → Vec) : Prop :=
  ∀ i j k l : Idx, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (p i - p j) ⬝ᵥ T *ᵥ (p k - p l) = 0

/-- A constant mixed quadratic expression on cuts gives a polarized identity on disjoint differences.
-/
lemma mixed (p q : Idx → Vec) (v : Vec) (t : ℝ)
    (hs : ∀ s : Finset Idx, #s = 4 → (∑ i ∈ s, p i) ⬝ᵥ (v + ∑ i ∈ s, q i) = t)
    (i j k l : Idx) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    (p i - p j) ⬝ᵥ (q k - q l) + (p k - p l) ⬝ᵥ (q i - q j) = 0 := by
  let a : Finset Idx := {i,j,k,l}
  have hc : 2 ≤ #(aᶜ) := by
    rw [card_compl]
    simp [a,ij,ik,il,jk,jl,kl,Idx]
  obtain ⟨s,hsub,hs2⟩ := exists_subset_card_eq hc
  have aux (x y : Idx) (hx : x ∈ a) (hy : y ∈ a) (xy : x ≠ y) :
      (p x + (p y + ∑ m ∈ s, p m)) ⬝ᵥ (v + (q x + (q y + ∑ m ∈ s, q m))) = t := by
    have nx : x ∉ s := fun hh => mem_compl.mp (hsub hh) hx
    have ny : y ∉ s := fun hh => mem_compl.mp (hsub hh) hy
    have nxy : x ∉ insert y s := by simp [nx,xy]
    have H := hs (insert x (insert y s)) (by rw [card_insert_of_notMem nxy,
      card_insert_of_notMem ny, hs2])
    rwa [sum_insert nxy, sum_insert ny,sum_insert nxy,sum_insert ny] at H
  have h1 := aux i k (by simp [a]) (by simp [a]) ik
  have h2 := aux i l (by simp [a]) (by simp [a]) il
  have h3 := aux j k (by simp [a]) (by simp [a]) jk
  have h4 := aux j l (by simp [a]) (by simp [a]) jl
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

/-- Constancy of the quadratic expression forces orthogonality of disjoint differences. -/
lemma orth_of_quad (p : Idx → Vec) (v : Vec) (t : ℝ) (sy : T.IsSymm)
    (h : ∀ s : Finset Idx, #s = 4 →
      (∑ i ∈ s, p i) ⬝ᵥ (v + T *ᵥ (∑ i ∈ s, p i)) = t) : Orth T p := by
  intro i j k l ij ik il jk jl kl
  have e := mixed p (fun i => T *ᵥ p i) v t
    (fun s hs => by rw [← mulVec_sum]; exact h _ hs) i j k l ij ik il jk jl kl
  rw [← mulVec_sub,← mulVec_sub,sy.dotProduct_mulVec_comm (x := p k - p l)] at e
  linarith

/-- With disjoint orthogonality in a hyperplane at least five diagonal pairings vanish. -/
theorem manyZeros (p : Idx → Vec) (h : Orth T p)
    (hc : c ≠ 0) (pc : ∀ i j, c ⬝ᵥ (p i - p j) = 0) (z w : Idx) (hzw : z ≠ w) :
    5 ≤ #{i : Idx | (p i - p z) ⬝ᵥ T *ᵥ (p i - p w) = 0} := by
  let d (i : Idx) := (p i - p z) ⬝ᵥ T *ᵥ (p i - p w)
  let s := univ.filter fun i => d i ≠ 0
  have good (i : s) : d i ≠ 0 := (mem_filter.mp i.property).2
  have nz (i : s) : i.val ≠ z := by
    intro he
    exact good i (by simp [d, he])
  have nw (i : s) : i.val ≠ w := by
    intro he
    exact good i (by simp [d, he])
  have lin : LinearIndependent ℝ (fun i : s => p i - p z) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hh := congrArg (fun x => x ⬝ᵥ T *ᵥ (p i - p w)) hg
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hh
    rw [sum_eq_single i] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (good i)
    · intro j _ hji
      rw [h j z i w (nz j) (fun e => hji (Subtype.ext e)) (nw j)
           (nz i).symm hzw (nw i), mul_zero]
    · simp
  let U := Submodule.span ℝ (Set.range fun i : s => p i - p z)
  have lt : U < ⊤ := by
    have inc : U ≤ LinearMap.ker (dotProductEquiv ℝ (Fin 4) c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact pc i z
    exact lt_of_le_not_ge le_top fun hh => hc (dotProduct_self_eq_zero.mp
      (show c ⬝ᵥ c = 0 from inc (hh (show c ∈ (⊤ : Submodule ℝ Vec) from trivial))))
  have b := Submodule.finrank_lt_finrank_of_lt lt
  unfold U at b
  rw [finrank_span_eq_card lin,finrank_top] at b
  simp only [Fintype.card_coe,Vec,Module.finrank_fin_fun] at b
  have r := card_filter_add_card_filter_not (s := (univ : Finset Idx)) (fun i => d i = 0)
  change 5 ≤ #{i : Idx | d i = 0}
  change #{i : Idx | d i = 0} + #s = 8 at r
  omega

/-- The hyperplane constraint and disjoint orthogonality force at least five points to coincide. -/
theorem fiveCoincide (p : Idx → Vec) (h : Orth T p)
    (hc : c ≠ 0) (pc : ∀ i j, c ⬝ᵥ (p i - p j) = 0) (pd : T.PosDef) :
    ∃ z : Idx, 5 ≤ #{i : Idx | p i = p z} := by
  let d (i : Idx) := (p i - p 0) ⬝ᵥ T *ᵥ (p i - p 1)
  let s := univ.filter fun i => d i = 0
  have b : 5 ≤ #s := manyZeros p h hc pc 0 1 (by decide)
  have b' : 1 < #((s.erase 0).erase 1) := by
    rw [card_erase_of_mem (by simp [s,d]), card_erase_of_mem (by simp [s,d])]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp b'
  simp only [mem_erase, s, mem_filter, mem_univ, true_and] at hi hj
  obtain ⟨i1,i0,di⟩ := hi
  obtain ⟨j1,j0,dj⟩ := hj
  have ij := h i 0 j 1 i0 ne i1 j0.symm (by decide) j1
  have ji := h j 0 i 1 j0 ne.symm j1 i0.symm (by decide) i1
  have same : p i = p j := by
    apply sub_eq_zero.mp
    apply pd_kernel pd
    apply quad_zero pd.posSemidef
    simp only [d, mulVec_sub,sub_dotProduct,dotProduct_sub] at di dj ij ji ⊢
    linarith only [di,dj,ij,ji]
  refine ⟨i, ?_⟩
  have a := manyZeros p h hc pc i j ne
  apply a.trans
  apply card_le_card
  intro k hk
  have e := (mem_filter.mp hk).2
  rw [← same] at e
  exact mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mp (pd_kernel pd (quad_zero pd.posSemidef e))⟩

/-- At most three points differ from a common value and the nonzero increments are independent. -/
lemma small_support (p : Idx → Vec) (v : Vec) (t : ℝ) (pd : T.PosDef)
    (h : ∀ s : Finset Idx, #s = 4 →
      (∑ i ∈ s, p i) ⬝ᵥ (v + T *ᵥ (∑ i ∈ s, p i)) = t)
    (hc : c ≠ 0) (pc : ∀ i j, c ⬝ᵥ (p i - p j) = 0) :
    ∃ (z : Vec) (I : Finset Idx), I.card ≤ 3 ∧ (∀ i, i ∈ I ↔ p i ≠ z) ∧
      LinearIndependent ℝ (fun i : I => p i - z) := by
  have ho := orth_of_quad p v t pd.isHermitian.isSymm h
  obtain ⟨z,hz⟩ := fiveCoincide p ho hc pc pd
  let I := univ.filter fun i => p i ≠ p z
  have mem (i) : i ∈ I ↔ p i ≠ p z := by simp [I]
  have b := card_filter_add_card_filter_not (s := (univ : Finset Idx)) (fun i => p i = p z)
  change _ + I.card = 8 at b
  refine ⟨p z,I,by omega,mem,?_⟩
  have ex := card_erase_of_mem (show z ∈ univ.filter (fun i => p i = p z) by simp)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #((univ.filter (fun i => p i = p z)).erase z) by omega)
  obtain ⟨wz,hwe⟩ := mem_erase.mp hw
  have ew := (mem_filter.mp hwe).2
  have nz (i : I) : i.val ≠ z := fun e => (mem _).mp i.property (congrArg p e)
  have nw (i : I) : i.val ≠ w := fun e => (mem _).mp i.property ((congrArg p e).trans ew)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hh := congrArg (fun x => x ⬝ᵥ T *ᵥ (p i - p w)) hg
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at hh
  rw [sum_eq_single i] at hh
  · rw [ew] at hh
    apply (mul_eq_zero.mp hh).resolve_right
    exact fun e => (mem _).mp i.property (sub_eq_zero.mp (pd_kernel pd (quad_zero pd.posSemidef e)))
  · intro j _ hji
    rw [ho j z i w (nz j) (fun e => hji (Subtype.ext e)) (nw j) (nz i).symm wz.symm (nw i),mul_zero]
  · simp
end
end NLA.Statements.PF01.Eight.Support
