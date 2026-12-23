import IE25ThreeD.Cap
/-! # Lattice boxes and rotated integer coordinates -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset
open scoped Classical
variable {h D : ℝ}

/-- Integer indices whose scaled coordinates lie in a closed interval. -/
def idx (h a r : ℝ) : Finset ℤ := Icc ⌈(a-r)/h⌉ ⌊(a+r)/h⌋

/-- A coordinate within the prescribed radius gives an index in the interval. -/
lemma idx_mem (hh : 0 < h) {a r : ℝ} (i : ℤ) (hi : |(i:ℝ)*h-a| ≤ r) : i ∈ idx h a r := by
  rw [idx,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh]
  rw [abs_le] at hi
  constructor <;> linarith

/-- An interval of radius at least h contains at most three radii divided by h grid points. -/
lemma idx_card (hh : 0 < h) (a r : ℝ) (hr : h ≤ r) : ((idx h a r).card:ℝ) ≤ 3*r/h := by
  by_cases hq : ⌈(a-r)/h⌉ ≤ ⌊(a+r)/h⌋ + 1
  · have he := Int.card_Icc_of_le _ _ hq
    have he' := congrArg (fun n : ℤ => (n:ℝ)) he
    push_cast at he'
    unfold idx
    rw [he',le_div_iff₀ hh]
    have hl := (div_le_iff₀ hh).mp (Int.le_ceil ((a-r)/h))
    have hu := (le_div_iff₀ hh).mp (Int.floor_le ((a+r)/h))
    linarith
  · rw [idx,Int.card_Icc,Int.toNat_eq_zero.mpr (by omega)]
    have hr' := hh.trans_le hr
    simp only [Nat.cast_zero]
    positivity

/-- Integer projections along the diagonal, normal and transverse directions. -/
def rotated (p : Pt h) : ℤ × ℤ × ℤ :=
  (p.val.1+p.val.2.1+p.val.2.2,-2*p.val.1+p.val.2.1+p.val.2.2,p.val.2.1-p.val.2.2)

/-- The three integer projections determine the lattice point. -/
lemma rotated_inj : Function.Injective (rotated (h:=h)) := by
  intro p q he
  apply Subtype.ext
  simp only [rotated,Prod.ext_iff] at *
  omega

/-- The squared radius is preserved by the normalized change of coordinates. -/
lemma radial_rot (p : Pt h) :
    layer p^2/3 + xi p^2 + v p^2 =
    ((p.val.1:ℝ)*h)^2 + ((p.val.2.1:ℝ)*h)^2 + ((p.val.2.2:ℝ)*h)^2 := by
  unfold layer xi v
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  ring

/-- A cap bounds the layer by a constant times δ and the normal displacement by a constant times δ². -/
lemma cap_box (hh : 0 < h) (hs : h < 1/10000) (hD : 0 < D) (hd : h ≤ δ h^2)
    (p : Pt h) (hc : cap D p) :
    |layer p| ≤ 10*(D+1)*δ h ∧ |xi p - 1| ≤ (D+4)*δ h^2 := by
  have hu := radial_upper hh hs p
  rw [← radial_rot] at hu
  unfold cap at hc
  have hd0 : 0 ≤ δ h := sq_nonneg _
  have hv := sq_nonneg (v p)
  have ht : layer p ^ 2 ≤ (12+6*D)*δ h^2 := by
    linarith only [hu,hv,sq_nonneg (xi p-1),hc,hd]
  have hl : 12+6*D ≤ (10*(D+1))^2 := by nlinarith
  constructor
  · have hm := ht.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [← mul_pow] at hm
    exact abs_le_of_sq_le_sq hm (by positivity)
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg (layer p),sq_nonneg (xi p-1),mul_nonneg hD.le (sq_nonneg (δ h))]

/-- The cap restricted to five transverse widths contains at most a constant times δ³ times width divided
by h³ points. -/
lemma cap_card (hh : 0 < h) (hs : h < 1/10000) (hD : 0 < D) (hd : h ≤ δ h^2)
    (hd' : δ h^2 ≤ δ h) (hl : h ≤ width h) :
    countW (fun p : Pt h => cap D p ∧ |v p| ≤ 5*width h) ≤
      27*(10*(D+1)*δ h/h)*(3*(D+4)*δ h^2/h)*(10*width h/h) := by
  let P := fun p : Pt h => cap D p ∧ |v p| ≤ 5*width h
  let S := univ.filter P
  let A₀ := 10*(D+1)*δ h
  let B₀ := 3*(D+4)*δ h^2
  let C₀ := 10*width h
  have ha : h ≤ A₀ := by unfold A₀; nlinarith [mul_nonneg hD.le (hh.le.trans (hd.trans hd'))]
  have hb : h ≤ B₀ := by unfold B₀; nlinarith [mul_nonneg hD.le (sq_nonneg (δ h))]
  have hc : h ≤ C₀ := by unfold C₀; linarith
  have hi : S.image rotated ⊆ idx h 0 A₀ ×ˢ (idx h (Real.sqrt 6) B₀ ×ˢ idx h 0 C₀) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hpc,hpv⟩ := (mem_filter.mp hp).2
    obtain ⟨hu,hx⟩ := cap_box hh hs hD hd p hpc
    rw [mem_product,mem_product]
    refine ⟨idx_mem hh _ ?_,idx_mem hh _ ?_,idx_mem hh _ ?_⟩
    · simpa [rotated,layer,A₀] using hu
    · have he : ((rotated p).2.1:ℝ)*h-Real.sqrt 6 = (xi p-1)*Real.sqrt 6 := by
        simp only [rotated,xi,sub_mul,div_mul_cancel₀ _ (by positivity : Real.sqrt 6 ≠ 0)]
        push_cast
        ring
      rw [he,abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 6)]
      have hr : Real.sqrt 6 ≤ 3 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
      exact (mul_le_mul hx hr (by positivity) (by positivity)).trans_eq (by unfold B₀; ring)
    · have he : ((rotated p).2.2:ℝ)*h = v p*Real.sqrt 2 := by
        simp [rotated,v,div_mul_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
      rw [sub_zero,he,abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2)]
      have hr : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      have hw := hh.trans_le hl
      exact (mul_le_mul hpv hr (by positivity) (by positivity)).trans_eq (by unfold C₀; ring)
  have hn := card_le_card hi
  rw [card_image_of_injective _ rotated_inj,card_product,card_product] at hn
  have heq : countW P = (S.card:ℝ) := by
    unfold countW
    congr 2
    ext; simp [S]
  rw [heq]
  apply (Nat.cast_le (α:=ℝ) |>.mpr hn).trans
  push_cast
  refine (mul_le_mul (idx_card hh _ _ ha)
    (mul_le_mul (idx_card hh _ _ hb) (idx_card hh _ _ hc) (by positivity)
      (by have := hh.trans_le hb; positivity)) (by positivity)
    (by have := hh.trans_le ha; positivity)).trans_eq ?_
  unfold A₀ B₀ C₀
  ring

/-- The total number of retained cubes is at most 216/h³. -/
lemma global_card (hh : 0 < h) (hs : h < 1/10000) :
    (Fintype.card (Pt h):ℝ) ≤ 216/h^3 := by
  let S := idx h 0 2
  have hi : (univ : Finset (Pt h)).image Subtype.val ⊆ S ×ˢ (S ×ˢ S) := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    have hu := radial_upper hh hs p
    rw [mem_product,mem_product]
    refine ⟨idx_mem hh _ ?_,idx_mem hh _ ?_,idx_mem hh _ ?_⟩ <;>
      rw [sub_zero,abs_le] <;> constructor <;>
      nlinarith [sq_nonneg ((p.val.1:ℝ)*h),sq_nonneg ((p.val.2.1:ℝ)*h),sq_nonneg ((p.val.2.2:ℝ)*h)]
  have hn := card_le_card hi
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_product,card_product] at hn
  have ht : (Fintype.card (Pt h):ℝ) ≤ (S.card:ℝ)^3 := by
    rw [pow_succ,sq,mul_assoc]
    exact_mod_cast hn
  exact ht.trans ((pow_le_pow_left₀ (by positivity) (idx_card hh 0 2 (by linarith)) 3).trans_eq (by ring))

end NLA.Statements.IE25ThreeD
end
