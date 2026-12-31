import PF01Proof.Ranks
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- For symmetric W the orthogonal complement of its kernel equals its range. -/
lemma sym_orth (hw : W.IsSymm) {x : Vec}
    (e : ∀ w : Vec, W *ᵥ w = 0 → w ⬝ᵥ x = 0) : x ∈ LinearMap.range W.mulVecLin := by
  let L := LinearMap.range W.mulVecLin
  have dis : L ⊓ nulls W = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    change W *ᵥ (W *ᵥ y) = 0 at hy
    change W *ᵥ y = 0
    apply dotProduct_self_eq_zero.mp
    rw [hw.dotProduct_mulVec_comm,hy,dotProduct_zero]
  have top : L ⊔ nulls W = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    have h := Submodule.finrank_sup_add_finrank_inf_eq L (nulls W)
    rw [dis,finrank_bot,add_zero,null_rank W] at h
    rw [h,finrank_top]
    simp
  obtain ⟨y,⟨t,rfl⟩,w,hw',eq⟩ := Submodule.mem_sup.mp (show x ∈ L ⊔ nulls W by rw [top]; trivial)
  have eq' := e w hw'
  rw [← eq, dotProduct_add] at eq'
  change w ⬝ᵥ (W *ᵥ t) + w ⬝ᵥ w = 0 at eq'
  change W *ᵥ w = 0 at hw'
  rw [hw.dotProduct_mulVec_comm,hw',dotProduct_zero,zero_add] at eq'
  rw [← eq,dotProduct_self_eq_zero.mp eq',add_zero]
  exact ⟨t,rfl⟩

/-- Nonzero compression prevents simultaneous evaluation on two kernel vectors from filling both
copies of the opposite kernel. -/
lemma eval_not_full {U : Submodule ℝ Mat} (hw : W.IsSymm)
    (wNullity : finrank ℝ (nulls W) = 2)
    (hs : ∀ P ∈ U, P.IsSymm)
    {x y : Vec} (hl : LinearIndependent ℝ ![x,y]) (hx : Z *ᵥ x = 0) (hy : Z *ᵥ y = 0)
    (hn : Z*W*Z ≠ 0)
    (he : (U.map (Intertwine.eval₂ x y)) = (nulls W).prod (nulls W)) : False := by
  have lx : x ∈ LinearMap.range W.mulVecLin := by
    apply sym_orth hw
    intro w h
    have hp : ((0 : Vec),w) ∈ (nulls W).prod (nulls W) := ⟨(nulls W).zero_mem,h⟩
    rw [← he] at hp
    obtain ⟨P,hP,ep⟩ := hp
    have e1 : P *ᵥ x = 0 := congrArg Prod.fst ep
    have e2 : P *ᵥ y = w := congrArg Prod.snd ep
    rw [← e2,dotProduct_comm,(hs _ hP).dotProduct_mulVec_comm,e1,dotProduct_zero]
  have ly : y ∈ LinearMap.range W.mulVecLin := by
    apply sym_orth hw
    intro w h
    have hp : (w,(0 : Vec)) ∈ (nulls W).prod (nulls W) := ⟨h,(nulls W).zero_mem⟩
    rw [← he] at hp
    obtain ⟨P,hP,ep⟩ := hp
    have e1 : P *ᵥ x = w := congrArg Prod.fst ep
    have e2 : P *ᵥ y = 0 := congrArg Prod.snd ep
    rw [← e1,dotProduct_comm,(hs _ hP).dotProduct_mulVec_comm,e2,dotProduct_zero]
  let V := Submodule.span ℝ (Set.range ![x,y])
  have inc : V ≤ LinearMap.range W.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact lx
    exact ly
  have inc' : V ≤ nulls Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx
    exact hy
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    unfold V
    rw [finrank_span_eq_card hl,Fintype.card_fin]
    have aux := null_rank W
    rw [wNullity] at aux
    exact (Nat.le_of_add_le_add_right (show _ + 2 ≤ 2 + 2 from aux.le)))
  rw [eq] at inc'
  apply hn
  apply Matrix.mulVec_injective
  funext t
  rw [← mulVec_mulVec,← mulVec_mulVec,zero_mulVec]
  exact inc' ⟨Z *ᵥ t,rfl⟩

/-- A nonzero compression gives a symmetric matrix killing ker Z with nonzero trace against W. -/
lemma trace_test (hz : Z.IsSymm) (hw : W.IsSymm) (hn : Z*W*Z ≠ 0) :
    ∃ P : Mat, P.IsSymm ∧ (∀ x : Vec, Z *ᵥ x = 0 → P *ᵥ x = 0) ∧ (W*P).trace ≠ 0 := by
  let A := Z*W*Z
  have s (B : Mat) (hb : B.IsSymm) : (Z*B*Z).IsSymm := by
    unfold IsSymm
    rw [transpose_mul,transpose_mul,hz.eq,hb.eq,Matrix.mul_assoc]
  refine ⟨Z*A*Z,s A (s W hw),fun x hx => ?_,fun e => hn (sq_trace_zero (s W hw) ?_)⟩
  · rw [← mulVec_mulVec,hx,mulVec_zero]
  rw [← Matrix.mul_assoc,trace_mul_comm] at e
  simpa only [A,Matrix.mul_assoc] using e

/-- With rank-two directions and nonzero compression the trace and kernel restrictions leave at most
five dimensions. -/
lemma rank_two_bound {U : Submodule ℝ Mat} (hz : Z.IsSymm) (hw : W.IsSymm)
    (zNullity : finrank ℝ (nulls Z) = 2) (wNullity : finrank ℝ (nulls W) = 2)
    (hn : Z*W*Z ≠ 0) (hs : ∀ P ∈ U, P.IsSymm)
    (ht : ∀ P ∈ U, (W*P).trace = 0)
    (ha : ∀ P ∈ U, ∀ z : Vec, Z *ᵥ z = 0 → W *ᵥ (P *ᵥ z) = 0) :
    finrank ℝ U ≤ 5 := by
  obtain ⟨x,y,hl,hx,hy⟩ := null_pair zNullity.ge
  let F := (Intertwine.eval₂ x y).domRestrict U
  have inc : U.map (Intertwine.eval₂ x y) ≤ (nulls W).prod (nulls W) := by
    rintro _ ⟨P,hp,rfl⟩
    exact ⟨ha P hp x hx,ha P hp y hy⟩
  have dr : finrank ℝ (LinearMap.range F) ≤ 3 := by
    have d := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inc (eval_not_full hw wNullity hs hl hx hy hn))
    rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,wNullity] at d
    unfold F
    rw [LinearMap.range_domRestrict]
    exact Nat.le_of_lt_succ d
  let K := (LinearMap.ker F).map U.subtype
  have ik : K ≤ Intertwine.kill x y := by
    rintro _ ⟨P,hp,rfl⟩
    exact ⟨hs _ P.property,hp⟩
  have lt : K < Intertwine.kill x y := by
    refine lt_of_le_not_ge ik ?_
    intro rev
    obtain ⟨P,hp,hk,ne⟩ := trace_test hz hw hn
    have hm : P ∈ Intertwine.kill x y := ⟨hp,Prod.ext (hk x hx) (hk y hy)⟩
    obtain ⟨Q,_,rfl⟩ := rev hm
    exact ne (ht Q.val Q.property)
  have dk := (Submodule.finrank_lt_finrank_of_lt lt).trans_le
    (Intertwine.kill_two (Intertwine.kill x y) (fun _ h => h.1) _ _ hl (fun _ h => h.2))
  unfold K at dk
  rw [Submodule.finrank_map_subtype_eq] at dk
  exact F.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add dr (Nat.le_of_lt_succ dk))

end
end NLA.Statements.PF01.Eight
