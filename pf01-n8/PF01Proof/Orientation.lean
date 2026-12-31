import PF01Proof.FactorDyad
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- A functional separating the first vector from a nonzero second vector proves independence. -/
lemma dual_li {x p q : Vec} (hx : x ⬝ᵥ p = 1) (hq : x ⬝ᵥ q = 0)
    (hn : q ≠ 0) : LinearIndependent ℝ ![p,q] := by
  apply linearIndependent_fin2.mpr
  refine ⟨hn,fun c e => ?_⟩
  change c • q = p at e
  rw [← e,dotProduct_smul,hq,smul_zero] at hx
  exact zero_ne_one hx

/-- If W annihilates a symmetric product of independent vectors it kills both factors. -/
lemma dyad_killed {p q : Vec} (hl : LinearIndependent ℝ ![p,q])
    (hz : Z = dyad p q) (eq : W*Z = 0) : W *ᵥ p = 0 ∧ W *ᵥ q = 0 := by
  have e : Z*Wᵀ = 0 := by
    have sy : Z.IsSymm := hz.symm ▸ dyad_sym p q
    rw [← sy.eq,← transpose_mul,eq,transpose_zero]
  have ed (x : Vec) : q ⬝ᵥ Wᵀ *ᵥ x = 0 ∧ p ⬝ᵥ Wᵀ *ᵥ x = 0 := by
    apply LinearIndependent.pair_iff.mp hl
    rw [← dyad_action,← hz,mulVec_mulVec,e,zero_mulVec]
  have aux (z : Vec) (hz' : ∀ x, z ⬝ᵥ Wᵀ *ᵥ x = 0) : W *ᵥ z = 0 := by
    apply dotProduct_self_eq_zero.mp
    have he := hz' (W *ᵥ z)
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose] at he
    exact he
  exact ⟨aux p (fun x => (ed x).2),aux q (fun x => (ed x).1)⟩

/-- A rank-two axis is a symmetric product of independent vectors. -/
lemma independent_dyad (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (zNullity : finrank ℝ (nulls Z) = 2) :
    ∃ p q : Vec, LinearIndependent ℝ ![p,q] ∧ Z = dyad p q := by
  obtain ⟨k,c,pd⟩ := pd_axis pairing.flip colAxis
  have ht := Pair.ortho rowAxis.ext ((space b).add_mem ((space b).smul_mem k colAxis.total_mem)
    ((space b).smul_mem c colAxis.ext.1))
  obtain ⟨x,hx,hn⟩ := real_null_cone (pairing.sym rowAxis.ext.1) rowAxis.nz pd ht
  obtain ⟨p,hp,he⟩ := dyad_extract (pairing.sym rowAxis.ext.1) zNullity hx hn
  exact ⟨p,_,dual_li hp hx hn,he⟩

/-- In the nonzero product case the dyad factors can be chosen with a single nonzero cross pairing
normalized to one. -/
theorem oriented (hs : Z.IsSymm) (ht : W.IsSymm)
    (zNullity : finrank ℝ (nulls Z) = 2) (wNullity : finrank ℝ (nulls W) = 2)
    (ez : Z*W*Z = 0) (ew : W*Z*W = 0) (hn : Z*W ≠ 0) :
    ∃ r q c d : Vec, r ≠ 0 ∧ q ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      Z = dyad r q ∧ W = dyad c d ∧ W *ᵥ q = 0 ∧ Z *ᵥ d = 0 ∧
      c ⬝ᵥ r = 1 ∧ d ⬝ᵥ q = 0 := by
  obtain ⟨x,hx⟩ : ∃ x : Vec, Z *ᵥ (W *ᵥ x) ≠ 0 := by
    by_contra! bad
    exact hn (Matrix.mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec,bad,zero_mulVec]))
  let q := Z *ᵥ (W *ᵥ x)
  have hq : W *ᵥ q = 0 := by
    unfold q
    rw [mulVec_mulVec,mulVec_mulVec,ew,zero_mulVec]
  have xq : (W *ᵥ x) ⬝ᵥ q = 0 := by
    rw [dotProduct_comm,ht.dotProduct_mulVec_comm,hq,dotProduct_zero]
  obtain ⟨r,hr,er⟩ := dyad_extract hs zNullity xq hx
  have rn : r ≠ 0 := by intro e; rw [e,dotProduct_zero] at hr; exact zero_ne_one hr
  let d := W *ᵥ r
  have dn : d ≠ 0 := by
    intro e
    change W *ᵥ r = 0 at e
    rw [dotProduct_comm,ht.dotProduct_mulVec_comm,e,dotProduct_zero] at hr
    exact zero_ne_one hr
  have hd : Z *ᵥ d = 0 := by
    have eq : Z *ᵥ (W *ᵥ (Z *ᵥ q)) = 0 := by rw [mulVec_mulVec,mulVec_mulVec,ez,zero_mulVec]
    have eq' : Z *ᵥ q = (q ⬝ᵥ q) • r + (r ⬝ᵥ q) • q := by
      conv_lhs => rw [er,dyad_action]
    rw [eq',mulVec_add,mulVec_smul,mulVec_smul,hq,smul_zero,add_zero,mulVec_smul] at eq
    exact (smul_eq_zero.mp eq).resolve_left (fun e => hx (dotProduct_self_eq_zero.mp e))
  have dq : d ⬝ᵥ q = 0 := by
    unfold d
    rw [dotProduct_comm,ht.dotProduct_mulVec_comm,hq,dotProduct_zero]
  have rd : r ⬝ᵥ d = 0 := by
    have e : dyad r q *ᵥ d = 0 := by change Z = dyad r q at er; rw [← er,hd]
    rw [dyad_action,dotProduct_comm q d,dq,zero_smul,zero_add] at e
    exact (smul_eq_zero.mp e).resolve_right hx
  obtain ⟨c,hc,ec⟩ := dyad_extract ht wNullity rd dn
  have cn : c ≠ 0 := by intro e; rw [e,dotProduct_zero] at hc; exact zero_ne_one hc
  exact ⟨r,q,c,d,rn,hx,cn,dn,er,ec,hq,hd,(dotProduct_comm ..).trans hc,dq⟩

end
end NLA.Statements.PF01.Eight
