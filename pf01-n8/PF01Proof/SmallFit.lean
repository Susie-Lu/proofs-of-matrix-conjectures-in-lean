import PF01Proof.Exceptional
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W S T M A B : Mat} {f g : Cut → ℝ}
    {c r : ℝ} {p : Fin 8 → V2}

/-- Transportable intertwiners form a space of dimension at most five. -/
lemma aligned_bound (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (wUnit : IsUnit W) (sPos : S.PosDef) (tPos : T.PosDef) :
    finrank ℝ (transported a b S T ⊓ Intertwine.sol (Z*W) : Submodule ℝ Mat) ≤ 5 := by
  let U := Intertwine.sol (Z*W)
  let V := space a ⊓ U
  let L := transported a b S T ⊓ U
  have hs := (pairing.sym rowAxis.ext.1).eq
  have hw := (pairing.flip.sym colAxis.ext.1).eq
  have det := (isUnit_iff_isUnit_det W).mp wUnit
  have i : W⁻¹ ∈ U := by
    refine ⟨?_,?_⟩
    · unfold IsSymm; rw [transpose_nonsing_inv,hw]
    rw [transpose_mul,hw,hs,Matrix.mul_assoc,mul_nonsing_inv W det,
      ← Matrix.mul_assoc,nonsing_inv_mul W det,Matrix.one_mul,Matrix.mul_one]
  have lt : V < U := by
    refine lt_of_le_not_ge inf_le_right ?_
    intro e
    have he := Pair.ortho colAxis.ext (show W⁻¹ ∈ space a from (e i).1)
    rw [mul_nonsing_inv W det] at he
    norm_num at he
  have le : L < V := by
    refine lt_of_le_not_ge (fun _ hm => ⟨hm.1.1,hm.2⟩) ?_
    intro e
    have z : Z ∈ V := ⟨rowAxis.ext.1,pairing.sym rowAxis.ext.1,by rw [transpose_mul,hw,hs,Matrix.mul_assoc]⟩
    exact not_transport pairing rowAxis sPos tPos (e z).1
  have d := Submodule.finrank_lt_finrank_of_lt le
  have e := Submodule.finrank_lt_finrank_of_lt lt
  have f' : finrank ℝ U = 7 := (coupled_exact pairing rowAxis colAxis wUnit).2
  have v6 : finrank ℝ V ≤ 6 := Nat.le_of_lt_succ (e.trans_le f'.le)
  exact Nat.le_of_lt_succ (d.trans_le v6)

/-- One subspace of dimension at most five contains S and every transported first component satisfying
the intertwining conditions. -/
theorem fit_bound (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (zUnit : IsUnit Z) (wUnit : IsUnit W) (sPos : S.PosDef) (tPos : T.PosDef)
    (sm : S ∈ space a) (tm : T ∈ space b)
    (st : S*T = c • (1 : Mat)) (ts : T*S = c • (1 : Mat)) (cn : c ≠ 0)
    (dr : finrank ℝ (Intertwine.eig (Z*W) r) = 3) :
    ∃ U : Submodule ℝ Mat, finrank ℝ U ≤ 5 ∧ S ∈ U ∧
      ∀ A ∈ space a, ∀ B ∈ space b, A*T=S*B → fits (Z*W) S T A B → A ∈ U := by
  have hs : S ∈ transported a b S T := ⟨sm,T,tm,rfl⟩
  by_cases ns : S ∈ Intertwine.sol (Z*W)
  · exact ⟨_,aligned_bound pairing rowAxis colAxis wUnit sPos tPos,⟨hs,ns⟩,
      fun A ha B hb eq hf => ⟨⟨ha,B,hb,eq⟩,hf.1 ns⟩⟩
  obtain ⟨l,n,he,hn⟩ := triple_line (Pair.ortho rowAxis.ext colAxis.ext.1) dr
  have nz : -4*r ≠ 0 := mul_ne_zero (by norm_num) (triple_nonzero (zUnit.mul wUnit) dr)
  have ln : l ≠ 0 := by intro e; rw [e,dotProduct_zero] at hn; exact nz hn.symm
  have nn : n ≠ 0 := by intro e; rw [e,zero_dotProduct] at hn; exact nz hn.symm
  have self (M N : Mat) : shiftSol M N N :=
    ⟨1,1,one_ne_zero,by rw [sub_self]; exact Submodule.zero_mem _⟩
  refine ⟨_,transverse_bound pairing rowAxis colAxis zUnit sPos tPos st ts cn he ln nn ns,
    ⟨hs,plane_action he ln nn st sPos.isHermitian.isSymm rfl (self _ S) (self _ T)⟩,?_⟩
  intro A ha B hb eq hf
  exact ⟨⟨ha,B,hb,eq⟩,plane_action he ln nn st (pairing.sym ha) eq (hf.2 ns).1 (hf.2 ns).2⟩

/-- A nonzero common sum killed by the trace coordinates reduces the image dimension from at most five
to at most four. -/
lemma small_image (U : Submodule ℝ Mat) (d : finrank ℝ U ≤ 5)
    (sm : S ∈ U) (sn : S ≠ 0) (sz : testMap Y S = 0) :
    finrank ℝ (U.map (testMap Y)) ≤ 4 := by
  let j := testMap Y
  have ne : finrank ℝ (LinearMap.ker (j.domRestrict U)) ≠ 0 := by
    intro e
    have hz : (⟨S,sm⟩ : U) ∈ LinearMap.ker (j.domRestrict U) := sz
    rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at hz
    exact sn (congrArg Subtype.val hz)
  have eq := (j.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at eq
  change finrank ℝ (U.map j) ≤ 4
  omega
end
end NLA.Statements.PF01.Eight
