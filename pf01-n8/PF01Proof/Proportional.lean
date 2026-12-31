import PF01Proof.SwapSpan

namespace NLA.Statements.PF01.Eight
open Finset Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Contract the alternating product of two vectors by a linear functional. -/
def wedge (f : V →ₗ[K] K) (x y : V) := f x • y - f y • x

omit [FiniteDimensional K V] in
/-- Proportional vectors have zero contracted alternating product. -/
lemma wedge_smul (f : V →ₗ[K] K) {x y : V} (h : ∃ c : K, y = c • x) :
    wedge f x y = 0 := by
  obtain ⟨c,rfl⟩ := h
  simp only [wedge, map_smul, smul_eq_mul, smul_smul, mul_comm, sub_self]

/-- Two auxiliary indices can be chosen outside any four specified indices. -/
lemma room4 (i j k l : Fin 8) :
    ∃ s : Finset (Fin 8), s.card = 2 ∧ i ∉ s ∧ j ∉ s ∧ k ∉ s ∧ l ∉ s := by
  have h1 := card_insert_le i ({j,k,l} : Finset (Fin 8))
  have h2 := card_insert_le j ({k,l} : Finset (Fin 8))
  have h3 := card_insert_le k ({l} : Finset (Fin 8))
  rw [card_singleton] at h3
  have h4 := le_card_sdiff ({i,j,k,l} : Finset (Fin 8)) univ
  rw [card_univ,Fintype.card_fin] at h4
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (by omega : 2 ≤ (univ \ ({i,j,k,l} : Finset (Fin 8))).card)
  have n (a) (ha : a ∈ ({i,j,k,l} : Finset (Fin 8))) : a ∉ s :=
    fun hm => (mem_sdiff.mp (hs hm)).2 ha
  exact ⟨s,hc,n i (by simp),n j (by simp),n k (by simp),n l (by simp)⟩

omit [FiniteDimensional K V] in
/-- Vanishing alternating products at the corners give a rectangle identity on differences. -/
lemma wedge_rect (f : V →ₗ[K] K) (x y a b c d e g h i : V)
    (h1 : wedge f (a+b+x) (e+g+y) = 0)
    (h2 : wedge f (a+c+x) (e+h+y) = 0)
    (h3 : wedge f (d+b+x) (i+g+y) = 0)
    (h4 : wedge f (d+c+x) (i+h+y) = 0) :
    wedge f (a-b) (e-g) + wedge f (c-d) (h-i) =
    wedge f (a-c) (e-h) + wedge f (b-d) (g-i) := by
  -- Opposite differences in the conclusion are (a-d) and (b-c).
  simp only [wedge,map_add,map_sub] at *
  linear_combination (norm := module) -h1 + h2 + h3 - h4

omit [FiniteDimensional K V] in
/-- A nonzero edge product confines that edge and every disjoint difference to a common plane. -/
lemma bad_edge (f : V →ₗ[K] K) (p l : Fin 8 → V)
    (h : ∀ s : Finset (Fin 8), s.card = 4 → ∃ c : K, ∑ i ∈ s, l i = c • ∑ i ∈ s, p i)
    (i j : Fin 8) (hn : wedge f (p i - p j) (l i - l j) ≠ 0) :
    ∃ U : Submodule K V, finrank K U ≤ 2 ∧ p i - p j ∈ U ∧
      ∀ a b, a ≠ i → a ≠ j → b ≠ i → b ≠ j → p a - p b ∈ U := by
  let U := Submodule.span K (Set.range ![p i - p j, l i - l j])
  have hu : finrank K U ≤ 2 := by simpa [Set.finrank,U] using
    (finrank_range_le_card (R := K) ![p i - p j, l i - l j])
  have hx : p i - p j ∈ U := Submodule.subset_span ⟨0,rfl⟩
  have hy : l i - l j ∈ U := Submodule.subset_span ⟨1,rfl⟩
  refine ⟨U,hu,hx,?_⟩
  have aux (s : Finset (Fin 8)) (hc : s.card = 3) (hi : i ∉ s) (hj : j ∉ s) :
      p j + ∑ k ∈ s, p k ∈ U := by
    obtain ⟨c,hc'⟩ := h (insert i s) (by rw [card_insert_of_notMem hi,hc])
    obtain ⟨d,hd⟩ := h (insert j s) (by rw [card_insert_of_notMem hj,hc])
    rw [sum_insert hi,sum_insert hi] at hc'
    rw [sum_insert hj,sum_insert hj] at hd
    have e : (l i - l j) - c • (p i - p j) = (c-d) • (p j + ∑ k ∈ s, p k) := by
      rw [show l i - l j = (l i + ∑ k ∈ s, l k) - (l j + ∑ k ∈ s, l k) by abel,hc',hd]
      module
    have ne : c - d ≠ 0 := by
      intro eq
      rw [eq,zero_smul,sub_eq_zero] at e
      exact hn (wedge_smul _ ⟨_,e⟩)
    have he := U.sub_mem hy (U.smul_mem c hx)
    rw [e] at he
    simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul] using U.smul_mem (c-d)⁻¹ he
  intro a b ai aj bi bj
  obtain ⟨s,hs,hi,hj,ha,hb⟩ := room4 i j a b
  have ea := aux (insert a s) (by rw [card_insert_of_notMem ha,hs]) (by simp [ai.symm,hi]) (by simp [aj.symm,hj])
  have eb := aux (insert b s) (by rw [card_insert_of_notMem hb,hs]) (by simp [bi.symm,hi]) (by simp [bj.symm,hj])
  simpa [sum_insert ha,sum_insert hb] using U.sub_mem ea eb

/-- Under the four-sum proportionality conditions, every edge has zero alternating product. -/
lemma swap_wedge (p l : Fin 8 → V)
    (big : 3 ≤ finrank K (diffs K p univ))
    (h : ∀ s : Finset (Fin 8), s.card = 4 → ∃ c : K, ∑ i ∈ s, l i = c • ∑ i ∈ s, p i)
    (f : V →ₗ[K] K) (i j : Fin 8) : wedge f (p i - p j) (l i - l j) = 0 := by
  apply test_edges p big (fun i j => wedge f (p i - p j) (l i - l j)) _ _ (bad_edge f p l h) i j

  · intro i
    simp [wedge]
  · intro i j k m ij ik im jk jm km
    obtain ⟨s,hs,hi,hj,hk,hm⟩ := room4 i j k m
    have aux (a b : Fin 8) (ha : a ∉ s) (hb : b ∉ s) (ab : a ≠ b) :
        wedge f (p a+p b+∑ x ∈ s, p x) (l a+l b+∑ x ∈ s, l x) = 0 := by
      have ha' : a ∉ insert b s := by simp [ab,ha]
      have he := h (insert a (insert b s)) (by
        rw [card_insert_of_notMem ha',card_insert_of_notMem hb,hs])
      apply wedge_smul
      simpa only [sum_insert ha',sum_insert hb,add_assoc] using he
    exact wedge_rect f _ _ _ _ _ _ _ _ _ _ (aux i j hi hj ij) (aux i k hi hk ik)
      (aux m j hm hj jm.symm) (aux m k hm hk km.symm)

/-- Vanishing of every contraction implies proportionality when the first vector is nonzero. -/
lemma wedge_parallel {x y : V} (hx : x ≠ 0) (h : ∀ f : V →ₗ[K] K, wedge f x y = 0) :
    ∃ c : K, y = c • x := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
  exact ⟨f y, by simpa only [wedge,hf,one_smul,sub_eq_zero] using h f⟩

omit [FiniteDimensional K V] in
/-- Subtracting the slope on one edge makes the residual differences parallel to that edge. -/
lemma slope (p l : Fin 8 → V)
    (hw : ∀ (f : V →ₗ[K] K) i j, wedge f (p i - p j) (l i - l j) = 0)
    (a b : Fin 8) (c : K) (h : l a - l b = c • (p a - p b))
    (f : V →ₗ[K] K) (i : Fin 8) :
    wedge f (p a - p b) (l i - l b - c • (p i - p b)) = 0 := by
  have h1 := hw f i b
  have h2 := hw f a i
  rw [show l a = c • (p a - p b) + l b from (sub_eq_iff_eq_add.mp h)] at h2
  simp only [wedge,map_add,map_sub,map_smul,smul_eq_mul] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

/-- For centered configurations with first affine dimension at least three, proportional four-sums
have one global slope. -/
theorem proportional [CharZero K] (p l : Fin 8 → V)
    (big : 3 ≤ finrank K (diffs K p univ))
    (hp : ∑ i, p i = 0) (hl : ∑ i, l i = 0)
    (h : ∀ s : Finset (Fin 8), s.card = 4 → ∃ c : K, ∑ i ∈ s, l i = c • ∑ i ∈ s, p i) :
    ∃ c : K, ∀ i, l i = c • p i := by
  have hw := swap_wedge p l big h
  have point (U : Submodule K V) (hu : finrank K U < 3) :
      ∃ i, p i - p 0 ∉ U := by
    by_contra! hh
    exact (not_le.mpr hu) (big.trans (Submodule.finrank_mono (diffs_le 0 fun i _ => hh i)))
  obtain ⟨a,ha⟩ := point ⊥ (by simp)
  have ne : p a - p 0 ≠ 0 := by simpa using ha
  obtain ⟨c,hc⟩ := wedge_parallel ne (fun f : V →ₗ[K] K => hw f a 0)
  let U := Submodule.span K {p a - p 0}
  obtain ⟨b,hb⟩ := point U (by unfold U; rw [finrank_span_singleton ne]; decide)
  have u : p a - p 0 ∈ U := Submodule.subset_span (Set.mem_singleton _)
  have eq (i : Fin 8) : l i - l 0 = c • (p i - p 0) := by
    have aux (j : Fin 8) (hj : l j - l 0 = c • (p j - p 0)) (k : Fin 8)
        (hn : l k - l 0 - c • (p k - p 0) ≠ 0) :
        ∃ d : K, p j - p 0 = d • (l k - l 0 - c • (p k - p 0)) := by
      apply wedge_parallel hn
      intro f
      have := slope p l hw j 0 c hj f k
      unfold wedge at *
      exact sub_eq_zero.mpr (sub_eq_zero.mp this).symm
    have he : l b - l 0 = c • (p b - p 0) := by
      by_contra hn
      have he := sub_ne_zero.mpr hn
      obtain ⟨d,hd⟩ := aux a hc b he
      obtain ⟨e,he'⟩ := wedge_parallel (show p b - p 0 ≠ 0 from fun h0 =>
        hb (h0.symm ▸ U.zero_mem)) (fun f : V →ₗ[K] K => hw f b 0)
      rw [he',← sub_smul,smul_smul] at hd
      have nz : d * (e - c) ≠ 0 := by intro hz; rw [hz,zero_smul] at hd; contradiction
      apply hb
      have hm := U.smul_mem (d*(e-c))⁻¹ u
      rwa [hd,smul_smul,inv_mul_cancel₀ nz,one_smul] at hm
    by_contra hn
    obtain ⟨d,hd⟩ := aux a hc i (sub_ne_zero.mpr hn)
    obtain ⟨e,he'⟩ := aux b he i (sub_ne_zero.mpr hn)
    have nz : d ≠ 0 := by intro hz; rw [hz,zero_smul] at hd; contradiction
    have hm := U.smul_mem d⁻¹ u
    rw [hd,smul_smul,inv_mul_cancel₀ nz,one_smul] at hm
    exact hb (he'.symm ▸ U.smul_mem e hm)
  refine ⟨c,fun i => ?_⟩
  have hz := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, ← Finset.smul_sum,hl,hp,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K,zero_sub,smul_neg] at hz
  have he : l 0 = c • p 0 := by
    have hn := neg_injective hz
    rw [smul_comm c] at hn
    have heq := congrArg (fun v : V => (↑(8:ℕ) : K)⁻¹ • v) hn
    simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (↑(8:ℕ) : K) ≠ 0), one_mul, one_smul] using heq
  have h0 := eq i
  rw [he, smul_sub] at h0
  exact sub_left_injective h0
end
end NLA.Statements.PF01.Eight
