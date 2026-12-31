import PF01Proof.Upper
import PF01Proof.ReadNonzero
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- No sum of the column offset and a scalar multiple of the row offset is constant. -/
theorem offsets_independent (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    {c : ℝ} (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3)
    (t d : ℝ) (he : ∀ s : Cut, s.card = 4 → offset g s + t * offset f s = d) : False := by
  let U := (space a).prod (space b)
  let R := (relMap Z W).prod (readMap X Y t)
  let K := U ⊓ LinearMap.ker R
  obtain ⟨w,hw,hn⟩ := read_nonzero pairing rowAxis colAxis rowDim colDim zUnit wUnit hc t
  -- A nonzero mixed trace removes at least one dimension from the coupled space.
  have lt : K < coupled a b Z W := by
    apply lt_of_le_not_ge
    · intro p hp
      exact ⟨hp.1,LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp hp.2))⟩
    exact fun e => hn (congrArg Prod.snd (LinearMap.mem_ker.mp (e hw).2))
  have dk := (Submodule.finrank_lt_finrank_of_lt lt).trans_eq (coupled_exact pairing rowAxis colAxis wUnit).1
  obtain ⟨θ,_,hθ⟩ := separate_nz (offset f) (offset g)
  let j := readMap X Y θ
  let L := K.map j
  have dl : finrank ℝ L ≤ 4 := by
    have he' (r : ℝ) : readMap X Y r (Z,W) = 0 := by
      change testMap Y Z - r • testMap X W = 0
      rw [colAxis.on_extra rowAxis.ext,rowAxis.on_extra colAxis.ext,smul_zero,sub_zero]
    have hk : (Z,W) ∈ K :=
      ⟨⟨rowAxis.ext.1,colAxis.ext.1⟩,LinearMap.mem_ker.mpr (Prod.ext (sub_self (Z*W)) (he' t))⟩
    have ne : finrank ℝ (LinearMap.ker (j.domRestrict K)) ≠ 0 := by
      intro e
      have hz : (⟨(Z,W),hk⟩ : K) ∈ LinearMap.ker (j.domRestrict K) := he' θ
      rw [Submodule.finrank_eq_zero.mp e, Submodule.mem_bot] at hz
      exact rowAxis.nz (congrArg (fun x : K => x.val.1) hz)
    have eq := (j.domRestrict K).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at eq
    unfold L
    omega
  let r := fun i => (rhs X Y i,d • center i)
  have hr : ∑ i, r i = 0 := by
    apply Prod.ext
    · simpa [r,Prod.fst_sum] using rhs_sum X Y
    simp [r,Prod.snd_sum,← Finset.smul_sum,center_sum]
  have hl (s : Cut) (hs : s.card = 4) : ∃ p ∈ U, R p = ∑ i ∈ s, r i ∧
        j p = (offset g s + θ * offset f s) • ∑ i ∈ s, center i := by
    obtain ⟨p,hp,ep,jp⟩ := lift_site_both pairing rowAxis colAxis s hs
    refine ⟨p,hp,Prod.ext ?_ ?_,jp θ⟩
    · simpa [R,r,Prod.fst_sum] using ep
    simpa [R,r,Prod.snd_sum,← Finset.smul_sum,he s hs] using jp t
  obtain ⟨k,hk⟩ := weighted U R j dl r hr _ hl
  have hp := wide_center L dl
  obtain ⟨s,hs⟩ := hp.exists_good
  have eq (z) (hz : Good (fun i => L.mkQ (center i)) z) :=
    hθ z s ((hk z hz).trans (hk s hs).symm)
  refine pairing.no_fixed hp (S := a s + a sᶜ) (T := b s + b sᶜ) ?_ ?_
  · intro z hz
    rw [rowAxis.sums hz.1,rowAxis.sums hs.1,(eq z hz).1]
  intro z hz
  rw [colAxis.sums hz.1,colAxis.sums hs.1,(eq z hz).2]
end
end NLA.Statements.PF01.Eight
