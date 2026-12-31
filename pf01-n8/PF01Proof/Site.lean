import PF01Proof.Bi
import PF01Proof.WeightLift
import PF01Proof.Multiplier
import PF01Proof.ExcludeSingular
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section

variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The column offset cannot be affine in a nontrivial mixture of the two offsets. -/
theorem mixed_no_affine (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    {c : ℝ} (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3) {θ : ℝ} (hn : θ ≠ 0)
    (r t : ℝ) (he : ∀ s : Cut, s.card = 4 → offset g s = r + t * mixed f g θ s) : False := by
  by_cases e : 1 - t = 0
  · have et : t = 1 := by linarith
    obtain ⟨c',hc'⟩ := triple_exact pairing.flip colAxis rowAxis zUnit
    apply offsets_independent pairing.flip colAxis rowAxis colDim rowDim wUnit zUnit hc' 0 (-r/θ)
    intro s hs
    have eq := he s hs
    rw [et,mixed] at eq
    rw [eq_div_iff hn]
    linarith
  apply offsets_independent pairing rowAxis colAxis rowDim colDim zUnit wUnit hc (-t*θ/(1-t)) (r/(1-t))
  intro s hs
  have eq := he s hs
  unfold mixed at eq
  field_simp
  linarith

/-- Both complementary sums are fixed outside the common zero set of two independent forms. -/
theorem fixed_site (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    {c : ℝ} (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3) :
    ∃ p : Fin 8 → V2, Bi p ∧ ∃ S T, FixedSum p a S ∧ FixedSum p b T := by
  obtain ⟨θ,hn,ht⟩ := separate_nz (offset f) (offset g)
  let D := (coupled a b Z W).map (readMap X Y θ)
  have d : finrank ℝ D = 5 := read_rank pairing rowAxis colAxis wUnit ht
  obtain ⟨P,Q,hp,hq,hi⟩ := Slice.pick_forms D d.le
  obtain ⟨L,hl⟩ := read_lift pairing rowAxis colAxis θ P hp
  obtain ⟨M,hm⟩ := read_lift pairing rowAxis colAxis θ Q hq
  -- A nonzero minor would make the column offset affine in the separating weight.
  have z : ∀ x, Slice.H x → P x * M x - Q x * L x = 0 := by
    by_contra! bad
    obtain ⟨r,t,e⟩ := Slice.affine_multiplier hl hm hi bad
      (g := offset g) (by intro s _; simp [offset,add_comm]) (read_two pairing rowAxis colAxis wUnit ht)
    exact mixed_no_affine pairing rowAxis colAxis rowDim colDim zUnit wUnit hc hn r t e
  -- The zero minor gives one slope on every cut detected by P or Q.
  obtain ⟨k,hk⟩ := Slice.scalar_of_zero hi z
  have hh : Bi (pts P Q) := ⟨P,Q,hi,rfl⟩
  have aux (s : Cut) (hs : Good (pts P Q) s) : mixed f g θ s = k := by
    have e := hk _ (Slice.sign_mem hs.1)
    rw [hl _ hs.1,hm _ hs.1] at e
    by_contra bad
    apply hs.2
    rw [pts_eval]
    exact Prod.ext ((mul_eq_zero.mp (show (mixed f g θ s - k) * P (Slice.sign s) = 0 by
      rw [sub_mul,e.1,sub_self])).resolve_left (sub_ne_zero.mpr bad))
      ((mul_eq_zero.mp (show (mixed f g θ s - k) * Q (Slice.sign s) = 0 by
        rw [sub_mul,e.2,sub_self])).resolve_left (sub_ne_zero.mpr bad))
  obtain ⟨t,it⟩ := hh.exists_good
  refine ⟨_,hh,a t + a tᶜ,b t + b tᶜ,?_,?_⟩
  · intro s hs
    rw [rowAxis.sums hs.1,rowAxis.sums it.1,(ht s t ((aux s hs).trans (aux t it).symm)).1]
  intro s hs
  rw [colAxis.sums hs.1,colAxis.sums it.1,(ht s t ((aux s hs).trans (aux t it).symm)).2]

end
end NLA.Statements.PF01.Eight
