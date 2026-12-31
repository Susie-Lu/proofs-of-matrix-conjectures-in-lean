import PF01Proof.AffineEnd
import PF01Proof.FactorLift
import PF01Proof.Relations
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A constant mixed quadratic expression on cuts gives a polarized identity on disjoint differences.
-/
def mixed (f g : Cut → ℝ) (θ : ℝ) := fun s => offset g s + θ * offset f s

/-- A separating mixed trace map has image dimension five on the coupled space. -/
theorem read_rank (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wUnit : IsUnit W) {θ : ℝ} (ht : ∀ s t, mixed f g θ s = mixed f g θ t →
      offset f s = offset f t ∧ offset g s = offset g t) :
    finrank ℝ ((coupled a b Z W).map (readMap X Y θ)) = 5 := by
  have d := dim_read rowAxis colAxis θ
  rw [(coupled_exact pairing rowAxis colAxis wUnit).1] at d
  refine le_antisymm (Nat.le_of_lt_succ d) ?_
  by_contra! dl
  let L := (coupled a b Z W).map (readMap X Y θ)
  have bd : finrank ℝ L ≤ 4 := Nat.le_of_lt_succ dl
  obtain ⟨c,hc⟩ := fixed_weight pairing rowAxis colAxis θ bd
  have hp := wide_center L bd
  obtain ⟨s,hs⟩ := hp.exists_good
  have eq (z) (hz : Good (fun i => L.mkQ (center i)) z) :=
    ht z s ((hc z hz).trans (hc s hs).symm)
  refine pairing.no_fixed hp (S := a s + a sᶜ) (T := b s + b sᶜ) ?_ ?_
  · intro z hz
    rw [rowAxis.sums hz.1,rowAxis.sums hs.1,(eq z hz).1]
  intro z hz
  rw [colAxis.sums hz.1,colAxis.sums hs.1,(eq z hz).2]

/-- A form annihilating the mixed trace image has a linear lift after multiplication by the mixed
offset. -/
lemma read_lift (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (θ : ℝ) (P : Slice.Form)
    (hp : (coupled a b Z W).map (readMap X Y θ) ≤ LinearMap.ker P) :
    ∃ L, Slice.Lift (mixed f g θ) P L := by
  let U := (space a).prod (space b)
  let F := P.comp (readMap X Y θ)
  obtain ⟨L,hL⟩ := Slice.through_lift U (relMap Z W) F
    (fun w hw he => hp ⟨w,⟨hw,he⟩,rfl⟩) _ (rhs_sum X Y)
  refine ⟨L,fun s hs => ?_⟩
  obtain ⟨w,hw,er,ej⟩ := lift_site_both pairing rowAxis colAxis s hs
  rw [← hL _ _ hw er]
  change P (readMap X Y θ w) = _
  rw [ej θ,map_smul]
  rfl

/-- Each sign coordinate times the column offset is linear plus the mixed offset times a linear form.
-/
theorem read_two (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wUnit : IsUnit W) {θ : ℝ} (ht : ∀ s t, mixed f g θ s = mixed f g θ t →
      offset f s = offset f t ∧ offset g s = offset g t) :
    Slice.Two (mixed f g θ) (offset g) := by
  let U := (space a).prod (space b)
  let K := coupled a b Z W
  let J := readMap X Y θ
  intro i
  let F := (LinearMap.proj i : Coord →ₗ[ℝ] ℝ).comp (readMap X Y 0)
  have d : finrank ℝ K ≤ finrank ℝ (K.map J) + 1 := by
    unfold K J
    rw [read_rank pairing rowAxis colAxis wUnit ht,(coupled_exact pairing rowAxis colAxis wUnit).1]
  have zero (r : ℝ) : readMap X Y r (Z,W) = 0 := by
    change testMap Y Z - r • testMap X W = 0
    rw [colAxis.on_extra rowAxis.ext,rowAxis.on_extra colAxis.ext,smul_zero,sub_zero]
  have hk : (Z,W) ∈ K := ⟨⟨rowAxis.ext.1,colAxis.ext.1⟩,LinearMap.mem_ker.mpr (sub_self _)⟩
  have wn : (Z,W) ≠ (0 : Mat × Mat) := fun e => rowAxis.nz (congrArg Prod.fst e)
  obtain ⟨B,hB⟩ := Slice.through_small K J F d hk wn (zero θ)
    (by unfold F; rw [LinearMap.comp_apply,zero,map_zero])
  obtain ⟨A,hA⟩ := Slice.through_lift U (relMap Z W) (F - B.comp J)
    (fun w hw he => sub_eq_zero.mpr (hB w ⟨hw,he⟩)) _ (rhs_sum X Y)
  refine ⟨A,B,fun s hs => ?_⟩
  obtain ⟨w,hw,er,ej⟩ := lift_site_both pairing rowAxis colAxis s hs
  have ea := hA s w hw er
  change readMap X Y 0 w i - B (readMap X Y θ w) = _ at ea
  rw [ej 0,ej θ,zero_mul,add_zero,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at ea
  exact sub_eq_iff_eq_add.mp ea

end
end NLA.Statements.PF01.Eight
