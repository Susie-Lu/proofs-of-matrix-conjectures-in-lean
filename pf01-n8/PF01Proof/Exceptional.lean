import PF01Proof.PlaneBound
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W S T M A B : Mat} {f g : Cut → ℝ}
    {c : ℝ} {p : Fin 8 → V2}

/-- When ST is scalar, S intertwines M exactly when T intertwines its transpose. -/
lemma sol_through (sPos : S.PosDef) (tPos : T.PosDef) (st : S*T = c • (1 : Mat)) :
    S ∈ Intertwine.sol M ↔ T ∈ Intertwine.sol Mᵀ := by
  constructor
  · intro h
    refine ⟨tPos.isHermitian.isSymm,sPos.isUnit.mul_left_cancel ?_⟩
    rw [transpose_transpose,← Matrix.mul_assoc,← h.2,Matrix.mul_assoc,st,
      ← Matrix.mul_assoc S T,st,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  intro h
  refine ⟨sPos.isHermitian.isSymm,tPos.isUnit.mul_right_cancel ?_⟩
  have e := h.2
  rw [transpose_transpose] at e
  rw [Matrix.mul_assoc,st,Matrix.mul_assoc,e,← Matrix.mul_assoc S T,st,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

/-- In the aligned case a transported partner intertwining the transpose forces the first component to
intertwine M. -/
lemma sol_partner (sPos : S.PosDef) (tPos : T.PosDef) (st : S*T = c • (1 : Mat))
    (hs : S ∈ Intertwine.sol M) (ha : A.IsSymm) (e : A*T = S*B)
    (hb : B ∈ Intertwine.sol Mᵀ) : A ∈ Intertwine.sol M := by
  have ht := ((sol_through sPos tPos st).mp hs).2
  have b' := hb.2
  rw [transpose_transpose] at ht b'
  refine ⟨ha,tPos.isUnit.mul_right_cancel ?_⟩
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,hs.2,Matrix.mul_assoc,b',
    ← Matrix.mul_assoc S B,← e,Matrix.mul_assoc A Mᵀ,ht,Matrix.mul_assoc]

/-- A nonzero coefficient of D in an intertwining combination places its axis adjustment in the
shifted space. -/
lemma adjusted_shift {D L : Mat} {k t r : ℝ}
    (hz : Z ∈ Intertwine.sol M) (kn : k ≠ 0)
    (ha : k • D - t • L ∈ Intertwine.sol M) :
    shiftSol M L (D - r • Z) := by
  refine ⟨k,t,kn,?_⟩
  rw [smul_sub,sub_right_comm]
  exact (Intertwine.sol M).sub_mem ha ((Intertwine.sol M).smul_mem _ ((Intertwine.sol M).smul_mem _ hz))

/-- A nonzero solution formed from D and a nonsolution L must have nonzero coefficient of D. -/
lemma adjusted_coeff {D L : Mat} {k t : ℝ}
    (h : k • D - t • L ∈ Intertwine.sol M) (hn : k • D - t • L ≠ 0)
    (ns : L ∉ Intertwine.sol M) : k ≠ 0 := by
  intro e
  rw [e,zero_smul,zero_sub] at h hn
  have tn : t ≠ 0 := fun z => hn (by rw [z,zero_smul,neg_zero])
  apply ns
  have hm := (Intertwine.sol M).neg_mem h
  rw [neg_neg] at hm
  have hh := (Intertwine.sol M).smul_mem t⁻¹ hm
  rwa [inv_smul_smul₀ tn] at hh

/-- In the aligned case the first component intertwines, otherwise both components intertwine modulo
the common sums. -/
def fits (M S T A B : Mat) : Prop :=
  (S ∈ Intertwine.sol M → A ∈ Intertwine.sol M) ∧
  (S ∉ Intertwine.sol M → shiftSol M S A ∧ shiftSol Mᵀ T B)

/-- Every adjusted pair at a cut with a changed complementary sum satisfies the required intertwining
conditions. -/
lemma exceptional_fit (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (zUnit : IsUnit Z) (wUnit : IsUnit W) (sPos : S.PosDef) (tPos : T.PosDef)
    (st : S*T = c • (1 : Mat)) (sm : S ∈ space a) (tm : T ∈ space b)
    (sz : testMap Y S = 0) (tz : testMap X T = 0)
    {s : Cut} (cutSize : s.card = 4) {r t m k : ℝ}
    (as' : a s + a sᶜ = S + m • Z) (bs' : b s + b sᶜ = T + k • W)
    (ne : ¬ (m = 0 ∧ k = 0))
    (eq : (a s - r • Z)*T = S*(b sᶜ - t • W)) :
    fits (Z*W) S T (a s - r • Z) (b sᶜ - t • W) := by
  let P := k • a s - t • S
  let Q := m • b sᶜ - r • T
  have pm : P ∈ space a := (space a).sub_mem ((space a).smul_mem _ (member _ s cutSize))
    ((space a).smul_mem _ sm)
  have qm : Q ∈ space b := (space b).sub_mem ((space b).smul_mem _ (member _ _ (card_compl8 cutSize)))
    ((space b).smul_mem _ tm)
  have he : P*W = Z*Q := by
    have e := pairing.cross cutSize
    rw [as',bs',Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] at e
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul] at eq
    unfold P Q
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    linear_combination (norm := module) e - eq
  have hP : P ∈ Intertwine.sol (Z*W) := first_sol pairing rowAxis colAxis
    ⟨(P,Q),⟨⟨pm,qm⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)⟩,rfl⟩
  have hw : (Z*W)ᵀ = W*Z := by
    rw [transpose_mul,(pairing.sym rowAxis.ext.1).eq,(pairing.flip.sym colAxis.ext.1).eq]
  have hQ : Q ∈ Intertwine.sol (Z*W)ᵀ := by
    rw [hw]
    exact first_sol pairing.flip colAxis rowAxis ⟨(Q,P),⟨⟨qm,pm⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr (by
      have e := congrArg transpose he
      rw [transpose_mul,transpose_mul,(pairing.sym pm).eq,(pairing.flip.sym qm).eq,(pairing.sym rowAxis.ext.1).eq,
        (pairing.flip.sym colAxis.ext.1).eq] at e
      exact e.symm))⟩,rfl⟩
  have hz : Z ∈ Intertwine.sol (Z*W) := ⟨pairing.sym rowAxis.ext.1,by rw [hw,Matrix.mul_assoc]⟩
  have hw' : W ∈ Intertwine.sol (Z*W)ᵀ :=
    ⟨pairing.flip.sym colAxis.ext.1,by rw [transpose_transpose,hw,Matrix.mul_assoc]⟩
  constructor
  · intro hS
    by_cases kn : k = 0
    · have mn : m ≠ 0 := fun z => ne ⟨z,kn⟩
      exact sol_partner sPos tPos st hS ((pairing.sym (member a _ cutSize)).sub ((pairing.sym rowAxis.ext.1).smul _)) eq
        (sol_shifted (adjusted_shift hw' mn hQ) ((sol_through sPos tPos st).mp hS))
    exact sol_shifted (adjusted_shift hz kn hP) hS
  intro ns
  have pn : P ≠ 0 := by
    intro z
    have qz : Q = 0 := zUnit.mul_left_cancel (he.symm.trans (by rw [z,Matrix.zero_mul,Matrix.mul_zero]))
    have pa := congrArg (testMap Y) z
    have qa := congrArg (testMap X) qz
    unfold P at pa
    unfold Q at qa
    rw [map_sub,map_smul,map_smul,sz,smul_zero,sub_zero,map_zero,colAxis.on_factor cutSize] at pa
    rw [map_sub,map_smul,map_smul,tz,smul_zero,sub_zero,map_zero,rowAxis.on_factor (card_compl8 cutSize)] at qa
    have sn (w : Cut) (h4 : w.card = 4) : ∑ i ∈ w, center i ≠ 0 := by
      intro e
      have e' := center_eval w h4 0
      rw [e,Pi.zero_apply] at e'
      by_cases hm : (0 : Fin 8) ∈ w <;> norm_num [miss,hm] at e'
    exact ne ⟨(smul_eq_zero.mp qa).resolve_right (sn _ (card_compl8 cutSize)),
      (smul_eq_zero.mp pa).resolve_right (sn _ cutSize)⟩
  have qn : Q ≠ 0 := fun z => pn (wUnit.mul_right_cancel (he.trans (by rw [z,Matrix.mul_zero,Matrix.zero_mul])))
  exact ⟨adjusted_shift hz (adjusted_coeff hP pn ns) hP,
    adjusted_shift hw' (adjusted_coeff hQ qn (fun ht => ns ((sol_through sPos tPos st).mpr ht))) hQ⟩

end
end NLA.Statements.PF01.Eight
