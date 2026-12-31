import PF01Proof.Nine

namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset
noncomputable section

abbrev Vec := Fin 4 → ℝ

/-- Some coefficient difference sends any given nonzero vector outside its line. -/
lemma transverse (V : Fin 8 → Mat) (hs : ∀ i, (V i).IsSymm)
    (hl : LinearIndependent ℝ V) (ht : ∑ i, V i = 1)
    (w : Vec) (hw : w ≠ 0) (z : Fin 8) :
    ∃ k, LinearIndependent ℝ ![(V k - V z) *ᵥ w, w] := by
  by_contra hn
  have ex (i : Fin 8) : ∃ c : ℝ, c • w = (V i - V z) *ᵥ w := by
    by_contra h
    exact hn ⟨i, linearIndependent_fin2.mpr ⟨hw, fun c he => h ⟨c,he⟩⟩⟩
  choose c hc using ex
  have e : (∑ i, c i) • w = w - (8 : ℝ) • (V z *ᵥ w) := by
    rw [Finset.sum_smul]
    simp only [hc, sub_mulVec, sum_sub_distrib, ← sum_mulVec, ht, one_mulVec,
      sum_const, card_univ, Fintype.card_fin]
    norm_cast
  let b (i : Fin 8) := c i + (1 - ∑ j, c j)/8
  have eb (i : Fin 8) : b i • w = V i *ᵥ w := by
    have h := hc i
    rw [sub_mulVec] at h
    unfold b
    rw [add_smul, h, div_eq_mul_inv, mul_comm _ (8 : ℝ)⁻¹, mul_smul, sub_smul,
      one_smul, e]
    module
  let Z (i : Fin 7) := V i.castSucc - b i.castSucc • (1 : Mat)
  have hZ : LinearIndependent ℝ Z := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    let a := ∑ i : Fin 7, g i * b i.castSucc
    have he : (∑ i : Fin 7, g i • V i.castSucc) - a • (1 : Mat) = 0 := by
      simpa only [Z, smul_sub, sum_sub_distrib, smul_smul, ← Finset.sum_smul] using hg
    let f : Fin 8 → ℝ := Fin.snoc g 0
    have hf : ∑ i, (f i - a) • V i = 0 := by
      rw [show (∑ i, (f i - a) • V i) = (∑ i, f i • V i) - a • (∑ i, V i) by
        simp only [sub_smul, sum_sub_distrib, Finset.smul_sum], ht, Fin.sum_univ_castSucc]
      simpa only [f, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero] using he
    have eq := Fintype.linearIndependent_iff.mp hl _ hf
    have ha : a = 0 := by simpa only [f, Fin.snoc_last, zero_sub, neg_eq_zero] using eq (Fin.last 7)
    intro i
    simpa [f, ha] using eq i.castSucc
  have hk (i : Fin 7) : Z i *ᵥ w = 0 := by
    unfold Z; rw [sub_mulVec, smul_mulVec, one_mulVec, eb, sub_self]
  have bd := kernel_bound Z (fun i => (hs _).sub (Matrix.isSymm_one.smul _)) w hw hk hZ
  simp at bd

/-- Equality of two coefficient actions on a common defect-kernel vector propagates to disjoint
differences applied to it. -/
lemma propagate (V : Fin 8 → Mat) (w : Vec)
    (h : ∀ s : Finset (Fin 8), s.card = 4 → defect (∑ i ∈ s, V i) *ᵥ w = 0)
    (a b k l : Fin 8) (ha : V a *ᵥ w = V b *ᵥ w)
    (hka : k ≠ a) (hkb : k ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    (V a - V b) *ᵥ ((V k - V l) *ᵥ w) = 0 := by
  have big : 2 ≤ (univ \ ({a,b,k,l} : Finset (Fin 8))).card := by
    have h1 := le_card_sdiff ({a,b,k,l} : Finset (Fin 8)) univ
    have h2 := card_insert_le a ({b,k,l} : Finset (Fin 8))
    have h3 := card_insert_le b ({k,l} : Finset (Fin 8))
    have h4 := card_insert_le k ({l} : Finset (Fin 8))
    rw [card_singleton] at h4
    rw [card_univ,Fintype.card_fin] at h1
    omega
  obtain ⟨r,hr,hc⟩ := exists_subset_card_eq big
  have aux (j : Fin 8) (hj : j ∈ ({k,l} : Finset (Fin 8))) (ja : j ≠ a) (jb : j ≠ b) :
      (V a - V b) *ᵥ (V b *ᵥ w + (V j *ᵥ w + (∑ i ∈ r, V i) *ᵥ w)) = 0 := by
    have nr (i) (hi : i ∈ ({a,b,k,l} : Finset (Fin 8))) : i ∉ r :=
      fun hm => (mem_sdiff.mp (hr hm)).2 hi
    have nj : j ∉ r := nr j (by simp only [mem_insert] at hj ⊢; exact Or.inr (Or.inr hj))
    have na : a ∉ insert j r := by simp [ja.symm,nr a (by simp)]
    have nb : b ∉ insert j r := by simp [jb.symm,nr b (by simp)]
    have ea := h (insert a (insert j r)) (by rw [card_insert_of_notMem na,card_insert_of_notMem nj,hc])
    have eb := h (insert b (insert j r)) (by rw [card_insert_of_notMem nb,card_insert_of_notMem nj,hc])
    simp only [sum_insert na, sum_insert nb, sum_insert nj, defect, sub_mulVec,
      ← mulVec_mulVec, add_mulVec, ha, sub_eq_zero] at ea eb
    rw [sub_mulVec, sub_eq_zero]
    exact add_right_cancel (ea.symm.trans eb)
  have e := congrArg₂ (fun x y : Vec => x - y) (aux k (by simp) hka hkb) (aux l (by simp) hla hlb)
  simp only [← mulVec_sub, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub, sub_zero] at e
  rw [sub_mulVec (V k)]
  exact e

/-- No nonzero vector lies in all defect kernels. -/
theorem full_defect (V : Fin 8 → Mat) (hs : ∀ i, (V i).IsSymm)
    (hl : LinearIndependent ℝ V) (ht : ∑ i, V i = 1)
    (T : Mat) (hT : T.PosDef)
    (hzT : ∀ i j, ((V i - V j) * T).trace = 0)
    (w : Vec) (h : ∀ s : Finset (Fin 8), s.card = 4 → defect (∑ i ∈ s, V i) *ᵥ w = 0) :
    w = 0 := by
  classical
  by_contra hw
  let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  let p : Fin 8 → EuclideanSpace ℝ (Fin 4) := fun i => e (V i *ᵥ w)
  have ho : DisjointOrthogonal p := by
    apply fromCutNorms p (e (-(1/2 : ℝ) • w)) ((w ⬝ᵥ w)/4)
    intro s hc
    have hv : e (-(1/2 : ℝ) • w) + ∑ i ∈ s, p i =
        e (((∑ i ∈ s, V i) - (1/2 : ℝ) • (1 : Mat)) *ᵥ w) := by
      simp only [p, ← map_sum, ← map_add]
      congr 1
      rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
      module
    rw [hv, norm_toLp_sq, half_norm _ (sym_sum s V (fun i _ => hs i)) _ (h s hc)]
  obtain ⟨z,hz⟩ := fourCoincide p ho (by simp)
  obtain ⟨k,hk⟩ := transverse V hs hl ht w hw z
  let sz := univ.filter fun i => p i = p z
  have zm : z ∈ sz := by simp [sz]
  have h3 : 2 < (sz.erase z).card := by rw [card_erase_of_mem zm]; change 4 ≤ sz.card at hz; omega
  obtain ⟨i,j,l,hi,hj,hl',ij,il,jl⟩ := two_lt_card_iff.mp h3
  have hin (i) (hi : i ∈ sz.erase z) : i ≠ z ∧ V i *ᵥ w = V z *ᵥ w :=
    ⟨(mem_erase.mp hi).1,e.injective (mem_filter.mp (mem_erase.mp hi).2).2⟩
  have get (a b) (ha : a ∈ sz.erase z) (hb : b ∈ sz.erase z) (ab : a ≠ b) :
      (V a - V z) *ᵥ ((V k - V z) *ᵥ w) = 0 := by
    have kz : V k *ᵥ w ≠ V z *ᵥ w := by
      intro eq
      exact (linearIndependent_fin2.mp hk).2 0 (by
        change (0 : ℝ) • w = (V k - V z) *ᵥ w
        rw [zero_smul,sub_mulVec,eq,sub_self])
    -- A coincident pair also agrees on images of disjoint differences.
    have he := propagate V w h a z k b (hin a ha).2
      (fun eq => kz (eq ▸ (hin a ha).2)) (fun eq => kz (by rw [eq])) ab.symm (hin b hb).1
    rw [sub_mulVec (V k), (hin b hb).2] at he
    rw [sub_mulVec (V k)]
    exact he
  refine plane_lemma _ _ hk ![V i - V z, V j - V z, V l - V z] ?_ ?_ ?_
    (diff_indep V hl i j l z ij il jl (hin i hi).1 (hin j hj).1 (hin l hl').1) T hT ?_
  · intro x
    fin_cases x
    · exact (hs i).sub (hs z)
    · exact (hs j).sub (hs z)
    · exact (hs l).sub (hs z)
  · intro x
    fin_cases x
    · exact get i j hi hj ij
    · exact get j i hj hi ij.symm
    · exact get l i hl' hi il.symm
  · have kill (a) (ha : a ∈ sz.erase z) : (V a - V z) *ᵥ w = 0 := by
      rw [sub_mulVec, (hin a ha).2, sub_self]
    intro x
    fin_cases x
    · exact kill i hi
    · exact kill j hj
    · exact kill l hl'
  · intro x
    fin_cases x
    · exact hzT i z
    · exact hzT j z
    · exact hzT l z
end
end NLA.Statements.PF01.Eight
