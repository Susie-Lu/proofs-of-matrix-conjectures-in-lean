import FastLayers

open RightSpread.WordFlow

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
/-! # From a checked clock to exclusion of an open spectral quadrant -/
section
namespace IntervalSpread.WordFlow.Fast
open Matrix NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1200000
/-- Weighted quadratic lower bound for an entrywise [0,1] mask. -/
theorem weighted_mask_half {ι : Type*} [Fintype ι] (H : ι → ι → ℝ)
    (h0 : ∀ i j, 0 ≤ H i j) (h1 : ∀ i j, H i j ≤ 1) (w x : ι → ℝ) :
    -(∑ i, w i ^ 2) * (∑ i, x i ^ 2) ≤
      2 * ∑ i, ∑ j, H i j * ((w i * x i) * (w j * x j)) := by
  let y := fun i => w i * x i
  have entry (i j : ι) :
      y i * y j - |y i| * |y j| ≤ 2 * (H i j * (y i * y j)) := by
    rw [← abs_mul]
    rcases le_or_gt 0 (y i * y j) with sign | sign
    · rw [abs_of_nonneg sign, sub_self]
      exact mul_nonneg (by norm_num) (mul_nonneg (h0 i j) sign)
    · rw [abs_of_neg sign]
      have h := mul_le_mul_of_nonpos_right (h1 i j) sign.le
      linarith only [h]
  have both : (∑ i, ∑ j, (y i * y j - |y i| * |y j|)) ≤
      ∑ i, ∑ j, 2 * (H i j * (y i * y j)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => entry i j))
  have sq_sum (f : ι → ℝ) : (∑ i, ∑ j, f i * f j) = (∑ i, f i)^2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  simp only [Finset.sum_sub_distrib] at both
  rw [sq_sum y, sq_sum (fun i => |y i|)] at both
  simp only [← Finset.mul_sum] at both
  have cs : (∑ i, |y i|)^2 ≤ (∑ i, w i ^ 2) * (∑ i, x i ^ 2) := by
    simpa only [y, abs_mul, sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |w i|) (fun i => |x i|))
  change _ ≤ 2 * ∑ i, ∑ j, H i j * (y i * y j)
  linarith only [both, cs, sq_nonneg (∑ i, y i)]

theorem mask_half {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ H i j) (h1 : ∀ i j, H i j ≤ 1) (x : Fin n → ℝ) :
    -(n:ℝ)*normSq x ≤ 2*quadratic H x := by
  have h := weighted_mask_half H h0 h1 (fun _ => 1) x
  simpa [quadratic,normSq_eq,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using h

theorem half_index {n : ℕ} (X : Fin n → Bool) {α b : ℝ} (hb : 0 ≤ b) (large : b*n<2*α) :
    negIndex (massPencil α b X (fun _ => 1)) = 0 := by
  by_contra! hn
  obtain ⟨x,h⟩ := (negIndex_pos_iff _).mp (Nat.zero_lt_of_ne_zero hn)
  let H := massMask X (fun _ => 1)
  have ep (i j : Fin n) : H i j = 0 ∨ H i j = 1 := by
    cases e : X (max i j) <;> simp [H,massMask,e]
  have L := mask_half (H:=H) (by intro i j; rcases ep i j with h|h <;> simp [h])
    (by intro i j; rcases ep i j with h|h <;> simp [h]) x
  have pos : 0 ≤ normSq x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  simp only [massPencil,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  change α * normSq x + b * quadratic H x < 0 at h
  nlinarith only [mul_le_mul_of_nonneg_left L hb, mul_le_mul_of_nonneg_right large.le pos,h]

theorem spectral_box {n : ℕ} (hn : 0<n) {M : Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ} (hb : 0<b) (hu : b≤1) (mem : EntryInterval (1-b) M) :
    sSup (spectrum ℝ M) ≤ n ∧ -(b*n) ≤ 2*sInf (spectrum ℝ M) := by
  have sym : M.IsHermitian := mem.1
  constructor
  · obtain ⟨f,hf,nf,ef⟩ := positive_top hn sym (fun i j => by linarith [(mem.2 i j).1])
    have ub := quadratic_eigen ef
    rw [nf,mul_one] at ub
    have H (i j) : f i*(M i j*f j) ≤ f i*f j :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf j) (mem.2 i j).2) (hf i)
    have lim : quadratic M f ≤ (∑ i,f i)^2 := by
      unfold quadratic dotProduct mulVec
      simp only [dotProduct,Finset.mul_sum,pow_two,Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by simpa only [mul_comm (f j) (f i)] using H i j))
    have C := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) f
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at C
    rw [←normSq_eq,nf,mul_one] at C
    exact ub ▸ lim.trans C
  · obtain ⟨f,nf,ef⟩ := unit_eigenvector sym (spectrum_extremes hn sym).1
    let e : Fin n → ℝ := fun _ => 1
    let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (M i j-(1-b))/b
    have L := mask_half (H:=H)
      (fun i j => div_nonneg (sub_nonneg.mpr (mem.2 i j).1) hb.le)
      (fun i j => (div_le_one hb).mpr (by linarith [(mem.2 i j).2])) f
    have eq : M = (1-b) • vecMulVec e e + b • H := by
      ext i j
      simp [H,e,vecMulVec]
      field_simp
      <;> ring
    have q := quadratic_eigen ef
    rw [nf,mul_one] at q
    rw [nf,mul_one] at L
    have q2 : quadratic M f = (1-b)*(e ⬝ᵥ f)^2 + b*quadratic H f := by
      rw [eq]
      simp only [quadratic,Matrix.add_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
        op_smul_eq_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm f e]
      ring
    nlinarith only [q,q2,mul_le_mul_of_nonneg_left L hb.le,
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (e ⬝ᵥ f))]

theorem half_top {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hn : 0<n) (sym : A.IsHermitian) (hb : 0 < b)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (hX : b*l<2*α) (hY : b*m<2*α)
    (rx : RegularPrefix α b X (fun _ => 1)) (ry : RegularPrefix α b Y (fun _ => 1)) :
    α < sSup (spectrum ℝ A) ↔
    omega b (massPencil α b X (fun _ => 1)) (fun _ => 1) +
    omega b (massPencil α b Y (fun _ => 1)) (fun _ => 1)<2-b := by
  let e : Fin l → ℝ := fun _ => 1
  let f : Fin m → ℝ := fun _ => 1
  rw [←above_top hn A sym,←negIndex_submatrix E]
  have eq : (algebraMap ℝ _ α-A).submatrix E E=
      fromBlocks (massPencil α b X e) 0 0 (massPencil α b Y f)-vecMulVec (Sum.elim e f) (Sum.elim e f) := by
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) α).submatrix E E - A.submatrix E E = _
    rw [enc,Algebra.algebraMap_eq_smul_one]
    ext i j; cases i <;> cases j <;> simp [e,f,massPencil,pairedMatrix,Matrix.submatrix_apply,
      Matrix.one_apply,fromBlocks,mul_add] <;> ring
  rw [eq]
  exact two_word_top rx.full ry.full (massPencil_symm _ _ _ _) (massPencil_symm _ _ _ _)
    (half_index X hb.le hX) (half_index Y hb.le hY) e f hb

theorem clock_sound {n l m W B A C : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hw : 0<W) (hn : 0<n) (sym : M.IsHermitian)
    (enc : M.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) ((B:ℝ)/W))
    (mix : HasYX X ∨ HasYX Y)
    (c : Clocks A C B) (big : B*n < 2*A) (ok : trial n W B A C = true) :
    sSup (spectrum ℝ M) ≤ (A:ℝ)/W ∨ -((C:ℝ)/W) ≤ sInf (spectrum ℝ M) := by
  have len : l+m=n := by simpa using Fintype.card_congr E
  have z := trial_sound c hw ok (u:=reverseLetters X) (v:=reverseLetters Y)
    (by simpa using len) (mix.imp (mixedLetters_of_hasYX X) (mixedLetters_of_hasYX Y))
  have hb := c.posB
  have ha : 0<A := by omega
  have hc : 0<C := by have := c.oddC; omega
  have R {j : ℕ} (U : Fin j → Bool) := valid_eval c (reverseLetters U)
  have rx := R X
  have ry := R Y
  simp only [Valid,evalPair] at rx ry
  have x := realize (B:=B) ha hc hw X (by omega) (by omega)
  have y := realize (B:=B) ha hc hw Y (by omega) (by omega)
  have pos : 0<(B:ℝ)/W := by positivity
  have scale : (B:ℝ)/W*n < 2*((A:ℝ)/W) := by
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<W)]
    exact_mod_cast big
  have large {j : ℕ} (hj : j ≤ n) : (B:ℝ)/W*j<2*((A:ℝ)/W) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) pos.le).trans_lt scale
  simp only [Safe,Bound,evalPair] at z
  rcases z with u|v
  · left
    apply le_of_not_gt
    rw [half_top E X Y hn sym pos enc (large (by omega)) (large (by omega)) x.top y.top,x.upper,y.upper]
    rcases u with h|⟨_,h⟩
    · omega
    · linarith
  · right
    apply le_of_not_gt
    have bb := bottom_pair_test E X Y _ _ hn sym pos enc x.bot y.bot
    dsimp only at bb
    rw [bb,x.lower,y.lower,x.count,y.count]
    rcases v with h|⟨h,l⟩
    · omega
    · simp [h,not_lt.mpr l]

end
end IntervalSpread.WordFlow.Fast
end
