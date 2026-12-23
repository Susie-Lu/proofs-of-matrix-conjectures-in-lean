import IE24Planar.Diagonal
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Stencil
variable {R x y X Y : ℝ} {b : Bool}

/-- Reversing both the coordinate order and the arguments leaves the pair unchanged. -/
lemma swap_xy {α : Type} (b : Bool) (x y : α) : xy (!b) y x = xy b x y := by
  cases b <;> rfl

/-- Under a negative axial cone, outgoing mass is at most three times the west fraction and twice
the northwest fraction. -/
lemma prev_bounds (hh : 0 < h) (hs : h < R/8)
    (hc : InCone Ω b (-1) X Y R) (hx : |x-X| < R/8) (hy : |y-Y| < R/8) :
    frac Ω b h (x+h/2) y + frac Ω (!b) h (y+h/2) x ≤ 3*frac Ω b h (x-h/2) y ∧
    frac Ω b h (x+h/2) y + frac Ω (!b) h (y+h/2) x ≤ 2*frac Ω (!b) h (y+h/2) (x-h) := by
  have h1 : frac Ω b h (x+h/2) y ≤ frac Ω b h (x-h/2) y := by
    apply div_le_div_of_nonneg_right _ hh.le
    apply measureReal_mono _ slice_fin
    rintro t ⟨ht,hm⟩
    refine ⟨ht,hc _ _ _ _ (shift_in_box hh hs hx ⟨by linarith,by linarith⟩) (box_span hh hs hy t ht)
      (shift_in_box hh hs hx ⟨by linarith,by linarith⟩) (box_span hh hs hy t ht) hm ?_⟩
    rw [sub_self,abs_zero]; linarith
  have h2 : frac Ω (!b) h (y+h/2) x ≤ 2*frac Ω b h (x-h/2) y :=
    cross_frac hh (.inl rfl) (by ring) hc (box_span hh hs hx) (box_span hh hs hy) (.inr rfl)
  refine ⟨by linarith only [h1,h2],?_⟩
  have h3 : frac Ω (!b) h (y+h/2) x ≤ frac Ω (!b) h (y+h/2) (x-h) := by
    by_cases hn : (slice Ω (!b) h (y+h/2) x).Nonempty
    · obtain ⟨t,⟨ht1,ht2⟩,hm⟩ := hn
      rw [show frac Ω (!b) h (y+h/2) (x-h) = 1 from full_frac hh (by
        rintro u ⟨hu1,hu2⟩
        rw [swap_xy] at hm ⊢
        apply hc _ _ _ _ (shift_in_box hh hs hx ⟨by linarith,by linarith⟩)
          (shift_in_box hh hs hy ⟨by linarith,by linarith⟩) (shift_in_box hh hs hx ⟨by linarith,by linarith⟩)
          (shift_in_box hh hs hy ⟨by linarith,by linarith⟩) hm
        rw [sub_self,abs_zero]; linarith)]
      exact frac_le hh
    · rw [frac,Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty,zero_div]
      unfold frac; positivity
  rw [two_mul]
  refine add_le_add ?_ h3
  apply div_le_div_of_nonneg_right _ hh.le
  let F := slice Ω (!b) h (y+h/2) (x-h)
  have sub : slice Ω b h (x+h/2) y ⊆ Set.Icc (y-h/2) (y-h/2+volume.real F) := by
    rintro t ⟨⟨ht1,ht2⟩,hm⟩
    have inc : Set.Icc (x-h-h/2) (x-h-h/2+(t-(y-h/2))) ⊆ F := by
      rintro u ⟨hu1,hu2⟩
      refine ⟨⟨hu1,by linarith⟩,?_⟩
      rw [swap_xy]
      apply hc _ _ _ _ (shift_in_box hh hs hx ⟨by linarith,by linarith⟩)
        (shift_in_box hh hs hy ⟨by linarith,by linarith⟩) (shift_in_box hh hs hx ⟨by linarith,by linarith⟩)
        (shift_in_box hh hs hy ⟨by linarith,by linarith⟩) hm
      rw [abs_of_nonneg (by linarith : 0 ≤ y+h/2-t)]
      linarith
    have hlen := measureReal_mono inc (show volume F ≠ ⊤ from slice_fin)
    rw [Real.volume_real_Icc] at hlen
    exact ⟨ht1,by linarith [(le_max_left _ _).trans hlen]⟩
  apply (measureReal_mono sub measure_Icc_lt_top.ne).trans
  rw [Real.volume_real_Icc]
  change max _ 0 ≤ volume.real F
  exact max_le (by linarith) (by positivity)

/-- A negative axial cone supplies injection at least one sixth of the outgoing mass. -/
lemma injection_bound (ho : SmoothDomain Ω) (hh : 0 < h) (hs : h < R/8)
    (hc : InCone Ω b (-1) X Y R) (p : Pt h Ω)
    (hp : dist (posn h p.val) (xy b X Y) < R/8) : outMass p ≤ 6*injected p := by
  obtain ⟨i,j,hij⟩ := xy_repr b p.val
  rw [hij,xy_posn,xy_dist,max_lt_iff] at hp
  obtain ⟨d,hd,_,_,hface⟩ := inward_faces ho hh p hij (.inl rfl) hc
    (box_span hh hs hp.1) (box_span hh hs hp.2)
  have hw : 0 < face Ω b h (i-1) j := by
    rw [left_face]
    exact hd.trans_le (hface _ (shift_in_box hh hs hp.1 ⟨by linarith,by linarith⟩) (by linarith))
  let q : Pt h Ω := ⟨_,(face_mem ho hh hw).1⟩
  have hq : q.val = xy b (i-1) j := rfl
  have hwq : forward q p = face Ω b h (i-1) j :=
    face_forward hq (by rw [sub_add_cancel]; exact hij)
  have hin : forward q p * (outMass q-forward q p) / outMass q ≤ injected p :=
    single_le_sum (f := fun q => forward q p * (outMass q-forward q p) / outMass q)
      (fun q _ => div_nonneg (mul_nonneg (forward_nonneg hh _ _) (sub_nonneg.mpr (forward_le_outMass hh _ _)))
        (outMass_nonneg hh _)) (mem_univ q)
  apply le_trans _ (mul_le_mul_of_nonneg_left hin (by norm_num : (0:ℝ) ≤ 6))
  have hf := face_nn (Ω := Ω) hh (!b) j (i-1)
  obtain ⟨hu,hv⟩ := prev_bounds hh hs hc hp.1 hp.2
  rw [← left_face (i := i)] at hu
  have he : face Ω (!b) h j (i-1) = frac Ω (!b) h (j*h+h/2) (i*h-h) := by
    unfold face; push_cast; ring_nf
  rw [← he] at hv
  rw [hwq,outMass_eq ho hh b p,outMass_eq ho hh b q,hij,hq,axialWeight_xy,crossWeight_xy,axialWeight_xy,crossWeight_xy,← mul_div_assoc,
    le_div_iff₀ (add_pos_of_pos_of_nonneg hw hf)]
  unfold face at *
  linarith only [mul_le_mul_of_nonneg_right hu hf,mul_le_mul_of_nonneg_right hv hw.le,
    mul_nonneg hw.le hf]
end NLA.Statements.IE24Planar
end
