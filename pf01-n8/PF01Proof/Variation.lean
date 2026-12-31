import PF01Proof.Axis

namespace NLA.Statements.PF01.Eight
open Nine Matrix Finset Module
noncomputable section

/-- The residual PW − ZQ of the coupling equation. -/
def relMap (Z W : Mat) : Mat × Mat →ₗ[ℝ] Mat where
  toFun P := P.1 * W - Z * P.2
  map_add' P Q := by simp [Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' c P := by simp [smul_sub]

/-- The difference of the two centered trace vectors with second weight θ. -/
def readMap (X Y : Fin 8 → Mat) (θ : ℝ) : Mat × Mat →ₗ[ℝ] Coord where
  toFun P := testMap Y P.1 - θ • testMap X P.2
  map_add' P Q := by simp [smul_add]; abel
  map_smul' c P := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,
    RingHom.id_apply,smul_comm θ c]

/-- Pairs from the two spans satisfying PW = ZQ. -/
def coupled (a b : Family) (Z W : Mat) : Submodule ℝ (Mat × Mat) :=
  (space a).prod (space b) ⊓ LinearMap.ker (relMap Z W)

/-- Coefficients of the linear term obtained by expanding the complementary product identity. -/
def rhs (X Y : Fin 8 → Mat) (i : Fin 8) : Mat :=
  (∑ j, X j) * ((1/4 : ℝ) • (∑ j, Y j) - Y i) - X i * (∑ j, Y j)

/-- The linear term has centered coefficients. -/
lemma rhs_sum (X Y : Fin 8 → Mat) : ∑ i, rhs X Y i = 0 := by
  simp only [rhs,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num
  rw [two_smul,add_sub_cancel_right,sub_self]

variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The same pair realizes the linear term and the weighted trace identity simultaneously for every
mixing parameter. -/
lemma lift_site_both (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (s : Cut) (cutSize : s.card = 4) :
    ∃ w ∈ (space a).prod (space b), relMap Z W w = ∑ i ∈ s, rhs X Y i ∧
      ∀ θ : ℝ, readMap X Y θ w = (offset g s + θ * offset f s) • ∑ i ∈ s, center i := by
  let S := ∑ i, X i
  let T := ∑ i, Y i
  have hc := card_compl8 cutSize
  -- These corrections cancel the two quadratic terms in the expansion of the cross product.
  refine ⟨(offset g s • a s - g sᶜ • S, offset f s • b sᶜ - f s • T),
    ⟨(space a).sub_mem ((space a).smul_mem _ (member _ _ cutSize)) ((space a).smul_mem _ rowAxis.total_mem),
     (space b).sub_mem ((space b).smul_mem _ (member _ _ hc)) ((space b).smul_mem _ colAxis.total_mem)⟩,
    ?_,?_⟩
  · have eq := pairing.cross cutSize
    rw [rowAxis.sums cutSize,colAxis.sums cutSize,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at eq
    have ey : ∑ i ∈ s, ((1/4 : ℝ) • T - Y i) = b sᶜ - g sᶜ • W := by
      rw [sum_sub_distrib,sum_const,cutSize,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
        show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,one_smul,colAxis.rep sᶜ hc,add_sub_cancel_right]
      unfold T
      rw [← sum_add_sum_compl s Y]
      abel
    have ex : ∑ i ∈ s, X i = a s - f s • Z := by rw [rowAxis.rep s cutSize,add_sub_cancel_right]
    change (offset g s • a s - g sᶜ • S) * W - Z * (offset f s • b sᶜ - f s • T) =
      ∑ i ∈ s, (S * ((1/4 : ℝ) • T - Y i) - X i * T)
    rw [sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,ey,ex]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    unfold S T
    linear_combination (norm := module) eq
  · intro θ
    change testMap Y (offset g s • a s - g sᶜ • S) -
      θ • testMap X (offset f s • b sᶜ - f s • T) = _
    have e : ∑ i ∈ sᶜ, center i = -(∑ i ∈ s, center i) :=
      eq_neg_of_add_eq_zero_right ((sum_add_sum_compl s center).trans center_sum)
    simp only [map_sub,map_smul,S,T,rowAxis.on_total colAxis,colAxis.on_total rowAxis,colAxis.on_factor cutSize,
      rowAxis.on_factor hc,e,smul_zero,sub_zero,smul_neg,sub_neg_eq_add,smul_smul,add_smul]

/-- A nonzero mixing parameter can be chosen to distinguish all distinct pairs of offsets. -/
lemma separate_nz (u v : Cut → ℝ) : ∃ θ : ℝ, θ ≠ 0 ∧ ∀ s t : Cut,
    v s + θ * u s = v t + θ * u t → u s = u t ∧ v s = v t := by
  classical
  let slope := fun q : Cut × Cut => (v q.2 - v q.1) / (u q.1 - u q.2)
  obtain ⟨θ,hθ⟩ := ((Set.finite_range slope).insert 0).exists_notMem
  refine ⟨θ,fun e => hθ (Or.inl e),fun s t he => ?_⟩
  by_cases h : u s = u t
  · rw [h] at he
    exact ⟨h,add_right_cancel he⟩
  exfalso
  apply hθ
  right
  refine ⟨(s,t),?_⟩
  change (v t - v s) / (u s - u t) = θ
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  linarith

/-- The trace image of the coupled space has strictly smaller dimension since the axis pair maps to
zero. -/
lemma dim_read (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) (θ : ℝ) :
    finrank ℝ ((coupled a b Z W).map (readMap X Y θ)) < finrank ℝ (coupled a b Z W) := by
  let K := coupled a b Z W
  let j := readMap X Y θ
  have hk : (Z,W) ∈ K := ⟨⟨rowAxis.ext.1,colAxis.ext.1⟩,LinearMap.mem_ker.mpr (sub_self (Z*W))⟩
  have he : j (Z,W) = 0 := by
    change testMap Y Z - θ • testMap X W = 0
    rw [colAxis.on_extra rowAxis.ext,rowAxis.on_extra colAxis.ext,smul_zero,sub_zero]
  have ne : finrank ℝ (LinearMap.ker (j.domRestrict K)) ≠ 0 := by
    intro e
    have hz : (⟨(Z,W),hk⟩ : K) ∈ LinearMap.ker (j.domRestrict K) := he
    rw [Submodule.finrank_eq_zero.mp e, Submodule.mem_bot] at hz
    exact rowAxis.nz (congrArg (fun x : K => x.val.1) hz)
  have eq := (j.domRestrict K).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at eq
  change finrank ℝ (K.map j) < finrank ℝ K
  omega

/-- A trace image of dimension at most four forces a common mixed offset outside its zero cuts. -/
lemma fixed_weight (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (θ : ℝ) (d : finrank ℝ ((coupled a b Z W).map (readMap X Y θ)) ≤ 4) :
    ∃ c : ℝ, ∀ s, Good (fun i =>
      ((coupled a b Z W).map (readMap X Y θ)).mkQ (center i)) s →
      offset g s + θ * offset f s = c :=
  weighted ((space a).prod (space b)) (relMap Z W) (readMap X Y θ) d (rhs X Y)
    (rhs_sum X Y) _ (by
      intro s cutSize
      obtain ⟨w,hw,eq,read⟩ := lift_site_both pairing rowAxis colAxis s cutSize
      exact ⟨w,hw,eq,read θ⟩)

/-- Coupled dimension at most five yields an eight-dimensional row factorization. -/
lemma affine_of_small (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (d : finrank ℝ (coupled a b Z W) ≤ 5) : ∃ A, Pair A b ∧ dim A = 8 := by
  obtain ⟨θ,_,hθ⟩ := separate_nz (offset f) (offset g)
  let L := (coupled a b Z W).map (readMap X Y θ)
  have dl : finrank ℝ L ≤ 4 := Nat.le_of_lt_succ ((dim_read rowAxis colAxis θ).trans_le d)
  have hp := wide_center L dl
  obtain ⟨c,hc⟩ := fixed_weight pairing rowAxis colAxis θ dl
  obtain ⟨t,ht⟩ := hp.exists_good
  have eq (s) (hs : Good (fun i => L.mkQ (center i)) s) :=
    hθ s t ((hc s hs).trans (hc t ht).symm)
  refine pairing.affine_of_fixed hp (S := a t + a tᶜ) (T := b t + b tᶜ) ?_ ?_
  · intro s hs
    rw [rowAxis.sums hs.1,rowAxis.sums ht.1,(eq s hs).1]
  intro s hs
  rw [colAxis.sums hs.1,colAxis.sums ht.1,(eq s hs).2]
end
end NLA.Statements.PF01.Eight
