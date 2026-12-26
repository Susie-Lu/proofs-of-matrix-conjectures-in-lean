import MF15Proof.Defs

/-! Count zeros of the spectral sums and deduce that a row can dip at most twice. -/

namespace NLA.Statements.MF15
open Finset Real

theorem expZeros {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (w : ℝ)
    (hw : ∑ i ∈ s, c i * exp (a i * w) ≠ 0) :
    ∃ z : Finset ℝ, z.card < s.card ∧
      ∀ x, ∑ i ∈ s, c i * exp (a i * x) = 0 → x ∈ z := by
  classical
  induction s using Finset.induction_on generalizing c a w with
  | empty => simp at hw
  | @insert i s hi ih =>
    let b := fun j => a j - a i
    let f := fun x => c i + ∑ j ∈ s, c j * exp (b j * x)
    let g := fun x => ∑ j ∈ s, (c j * b j) * exp (b j * x)
    have hrel (x : ℝ) : f x = (∑ j ∈ insert i s, c j * exp (a j * x)) * exp (-(a i * x)) := by
      rw [sum_insert hi, add_mul, sum_mul]
      simp only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
        f, b, sub_eq_add_neg, add_mul, neg_mul]
    have hf (x : ℝ) : HasDerivAt f (g x) x := by
      unfold f g
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro j _
      convert (((hasDerivAt_id' x).const_mul (b j)).exp.const_mul (c j)) using 1
      ring
    have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
    have hw' : f w ≠ 0 := by rw [hrel]; exact mul_ne_zero hw (Real.exp_pos _).ne'
    rw [card_insert_of_notMem hi]
    suffices ∃ z : Finset ℝ, z.card ≤ s.card ∧ ∀ x, f x = 0 → x ∈ z by
      obtain ⟨z, hz, hz'⟩ := this
      refine ⟨z, by omega, fun x hx => hz' x ?_⟩
      rw [hrel, hx, zero_mul]
    by_cases hg : ∀ x, g x = 0
    · refine ⟨∅, by simp, fun x hx => False.elim (hw' ?_)⟩
      exact (is_const_of_deriv_eq_zero hd (fun y => (hf y).deriv.trans (hg y)) w x).trans hx
    push Not at hg
    obtain ⟨v, hv⟩ := hg
    obtain ⟨t, ht, ht'⟩ := ih (fun j => c j * b j) b v hv
    have bound (u : Finset ℝ) (hu : ∀ x ∈ u, f x = 0) : u.card ≤ s.card := by
      refine le_trans (Finset.card_le_of_interleaved (t := t) ?_) ht
      intro x hx y hy hxy _
      obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_zero (f' := g) hxy hd.continuous.continuousOn
        ((hu x hx).trans (hu y hy).symm) (fun z _ => hf z)
      exact ⟨z, ht' z he, hz⟩
    have hfin : {x | f x = 0}.Finite := by
      by_contra h
      obtain ⟨u, hu, he⟩ := Set.Infinite.exists_subset_card_eq h (s.card + 1)
      have := bound u (fun _ hx => hu hx)
      omega
    exact ⟨hfin.toFinset, bound _ (fun x hx => hfin.mem_toFinset.mp hx),
      fun x hx => hfin.mem_toFinset.mpr hx⟩

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset

theorem dipCount (f : ℝ → ℝ) (hc : Continuous f) (z : Finset ℝ)
    (hz : ∀ x, f x = 0 → x ∈ z)
    (s : ℝ) (hs : 0 < s) (ha : ∀ m : ℕ, 0 ≤ f (m+1) + s * f m)
    (t : Finset ℕ) (ht : ∀ m ∈ t, f (m+1) < 0)
    (d : ℕ) (htd : ∀ m ∈ t, d ≤ m)
    (he : ∀ m : ℕ, m < d → f (m+1) + s * f m = 0) :
    2 * t.card + d ≤ z.card := by
  classical
  let u := z.image (fun x => ⌊x⌋₊)
  have mem (m : ℕ) (h : (f m < 0 ∧ 0 < f (m+1)) ∨ (0 < f m ∧ f (m+1) < 0)) :
      m ∈ u := by
    have ex : (0 : ℝ) ∈ f '' Set.Ioo (m : ℝ) (m+1) := by
      rcases h with h | h
      · exact intermediate_value_Ioo (by linarith) hc.continuousOn h
      · exact intermediate_value_Ioo' (by linarith) hc.continuousOn ⟨h.2,h.1⟩
    obtain ⟨x, hx, hx'⟩ := ex
    exact mem_image.mpr ⟨x, hz x hx', (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hx.1.le)).mpr ⟨hx.1.le,hx.2⟩⟩
  have before (m : ℕ) (hm : m ∈ t) : 0 < f m := by
    by_contra! h
    linarith [ha m, ht m hm, mul_nonpos_of_nonneg_of_nonpos hs.le h]
  let v := t.image Nat.succ
  have hd : Disjoint t v := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    have := before _ hi
    rw [Nat.cast_succ] at this
    exact (ht _ hm).not_ge this.le
  have hsub : t ∪ v ⊆ u := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem i (.inr ⟨before i h, ht i h⟩)
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    have hn : f (↑m.succ) < 0 := by rw [Nat.cast_succ]; exact ht m hm
    exact mem _ (.inl ⟨hn, by linarith [ha m.succ, mul_neg_of_pos_of_neg hs hn]⟩)
  have hcard : (t ∪ v).card = 2 * t.card := by
    rw [card_union_of_disjoint hd, show v.card = t.card from card_image_of_injective _ Nat.succ_injective,
      two_mul]
  apply le_trans _ (show u.card ≤ z.card from card_image_le)
  have hpre : range d ⊆ u := by
    intro m hm
    have heq := he m (mem_range.mp hm)
    rcases lt_trichotomy (f m) 0 with h|h|h
    · exact mem m (.inl ⟨h, by linarith [mul_neg_of_pos_of_neg hs h]⟩)
    · exact mem_image.mpr ⟨m, hz _ h, by simp⟩
    · exact mem m (.inr ⟨h, by linarith [mul_pos hs h]⟩)
  have hdis : Disjoint (t ∪ v) (range d) := by
    refine disjoint_left.mpr ?_
    intro m hm h
    have := mem_range.mp h
    rcases mem_union.mp hm with hh|hh
    · exact this.not_ge (htd m hh)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    have := htd a ha
    omega
  have hle := card_le_card (union_subset hsub hpre)
  rwa [card_union_of_disjoint hdis, hcard, card_range] at hle
end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset
variable {n : ℕ}
/-- Conjugating by an invertible `S` commutes with natural powers. -/
theorem conj_pow_aux (S D : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S) (k : ℕ) :
    (S * D * S⁻¹) ^ k = S * D ^ k * S⁻¹ := by
  have hd : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  induction k with
  | zero => simp [mul_nonsing_inv S hd]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc S * D ^ k * S⁻¹ * (S * D * S⁻¹) = S * D ^ k * (S⁻¹ * S) * D * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = S * (D ^ k * D) * S⁻¹ := by rw [nonsing_inv_mul S hd]; simp only [Matrix.mul_one, Matrix.mul_assoc]

variable {A S : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ} {s : ℝ}

noncomputable def lev (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : ℝ)
    (k : ℕ) := S * diagonal (fun i => l i ^ k / (s + l i)) * S⁻¹

theorem spec_apply (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i j : Fin n) :
    (S * diagonal v * S⁻¹) i j = ∑ a, (S i a * S⁻¹ a j) * v a := by
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro a _
  rw [Matrix.mul_diagonal]
  ring

theorem lev_next (hd : IsNonnegDiagonalization A S l) (s : ℝ) (m : ℕ) :
    lev S l s (m+1) = A * lev S l s m := by
  have hinv := nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hd.1)
  rw [hd.2.2, lev, lev]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S, hinv, Matrix.one_mul]
  rw [← Matrix.mul_assoc (diagonal l), diagonal_mul_diagonal]
  simp only [pow_succ', mul_div_assoc]

theorem lev_pair (hd : IsNonnegDiagonalization A S l) (hs : 0 < s) (m : ℕ) (i j : Fin n) :
    lev S l s (m+1) i j + s * lev S l s m i j = (A^m) i j := by
  rw [hd.2.2, conj_pow_aux S _ hd.1, diagonal_pow, lev, lev, spec_apply, spec_apply,
    spec_apply, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hp := add_pos_of_pos_of_nonneg hs (hd.2.1 a)
  rw [Pi.pow_apply, pow_succ]
  field_simp
  ring

theorem powers_nn (ha : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : Fin n) :
    0 ≤ (A^m) i j := by
  induction m generalizing i with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun a _ => mul_nonneg (ha _ _) (ih a)

theorem lev_capacity_on_dist (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin n)
    (u : Finset (Fin n)) (hu : ∀ k, k ∉ u → S i k * S⁻¹ k j = 0)
    (t : Finset ℕ) (ht : ∀ m ∈ t, lev S l s (m+1) i j < 0) (hne : t.Nonempty)
    (d : ℕ) (htd : ∀ m ∈ t, d ≤ m) (hp : ∀ k : ℕ, k < d → (A^k) i j = 0) :
    2 * t.card + d < (u.image l).card := by
  classical
  let c := fun x : ℝ => ∑ a ∈ u.filter (fun a => l a = x), (S i a * S⁻¹ a j) / (s + l a)
  let f := fun y => ∑ x ∈ u.image l, c x * Real.exp (Real.log x * y)
  have eq (m : ℕ) : f m = lev S l s m i j := by
    rw [lev, spec_apply, ← Finset.sum_subset (subset_univ u) (fun k _ h => by rw [hu k h,zero_mul]),
      ← Finset.sum_fiberwise_of_maps_to
      (s := u) (t := u.image l) (g := l) (fun a ha => mem_image_of_mem l ha)]
    unfold f
    apply sum_congr rfl
    intro x hx
    unfold c
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha'
    rw [← (mem_filter.mp ha').2, ← Real.rpow_def_of_pos (hl a), Real.rpow_natCast]
    ring
  have es (m : ℕ) : f (m+1) + s * f m = (A^m) i j := by
    rw [← Nat.cast_succ, eq, eq, lev_pair hd hs]
  obtain ⟨k, hk⟩ := hne
  have neg (m : ℕ) (hm : m ∈ t) : f (m+1) < 0 := by
    rw [← Nat.cast_succ, eq]
    exact ht _ hm
  obtain ⟨z,hz,hz'⟩ := expZeros (u.image l) c Real.log (k+1) (neg k hk).ne
  have hc : Continuous f := by unfold f; fun_prop
  refine lt_of_le_of_lt (dipCount f hc z hz' s hs (fun m => ?_) t neg d htd ?_) hz
  · rw [es]; exact powers_nn ha _ _ _
  · intro m hm
    rw [es, hp m hm]

theorem lev_capacity_on (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin n)
    (u : Finset (Fin n)) (hu : ∀ k, k ∉ u → S i k * S⁻¹ k j = 0)
    (t : Finset ℕ) (ht : ∀ m ∈ t, lev S l s (m+1) i j < 0) (hne : t.Nonempty) :
    2 * t.card + (if i ≠ j ∧ 0 ∉ t then 1 else 0) < (u.image l).card := by
  refine lev_capacity_on_dist ha hd hl hs i j u hu t ht hne _ ?_ ?_
  · intro m hm
    split
    · next h => have : m ≠ 0 := fun he => h.2 (he ▸ hm)
                omega
    · omega
  · intro k hk
    split at hk
    · next h =>
      obtain rfl : k = 0 := by omega
      simp [h.1]
    · omega

theorem lev_capacity (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin n)
    (t : Finset ℕ) (ht : ∀ m ∈ t, lev S l s (m+1) i j < 0) (hne : t.Nonempty) :
    2 * t.card + (if i ≠ j ∧ 0 ∉ t then 1 else 0) < (univ.image l).card :=
  lev_capacity_on ha hd hl hs i j univ (by simp) t ht hne

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset

theorem four_cross {F : ℝ → ℝ} (hc : Continuous F) (z : Finset ℝ)
    (hz : ∀ x, F x = 0 → x ∈ z) {a b c d e : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (ha : 0 ≤ F a) (hb : F b < 0) (hh : 0 < F c) (hd : F d < 0) (he : 0 < F e) :
    4 ≤ z.card := by
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hab.le hc.continuousOn (show 0 ∈ Set.Icc (F b) (F a) from ⟨hb.le,ha⟩)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hbc.le hc.continuousOn (show 0 ∈ Set.Ioo (F b) (F c) from ⟨hb,hh⟩)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' hcd.le hc.continuousOn (show 0 ∈ Set.Ioo (F d) (F c) from ⟨hd,hh⟩)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo hde.le hc.continuousOn (show 0 ∈ Set.Ioo (F d) (F e) from ⟨hd,he⟩)
  have hxy := hx.2.trans_lt hy.1
  have hyu := hy.2.trans hu.1
  have huv := hu.2.trans hv.1
  have hsub : ({x,y,u,v} : Finset ℝ) ⊆ z := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hz _ hx'
    · exact hz _ hy'
    · exact hz _ hu'
    · exact hz _ hv'
  have h := card_le_card hsub
  simpa [hxy.ne,hyu.ne,huv.ne,(hxy.trans hyu).ne,(hyu.trans huv).ne,
    (hxy.trans (hyu.trans huv)).ne] using h

theorem neg_diff (G : ℕ → ℝ) {ν : ℝ} (hn : 0 ≤ ν) {m n : ℕ}
    (hm : 0 ≤ G m) (hl : m ≤ n) (hh : G n < 0) :
    ∃ r, m ≤ r ∧ r < n ∧ G (r+1)-ν*G r < 0 := by
  by_contra! he
  apply hh.not_ge
  clear hh
  induction n,hl using Nat.le_induction with
  | base => exact hm
  | succ n h ih =>
    have ht := ih (fun r hr hr' => he r hr (by omega))
    exact (mul_nonneg hn ht).trans (sub_nonneg.mp (he n h (by omega)))

open Matrix
end NLA.Statements.MF15
