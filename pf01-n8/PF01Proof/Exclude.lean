import PF01Proof.Normalize
import PF01Proof.Pencil
import PF01Proof.Reduction

namespace NLA.Statements.PF01.Eight
open Nine Finset Matrix Module Pencil
noncomputable section

/-- Complexifying the normalized data contradicts the pencil obstruction. -/
theorem Plane.impossible {V : Fin 8 → Mat} {Q : Family} (planeData : Plane V Q) : False := by
  obtain ⟨Y,hy,hd⟩ := planeData.duals
  let C := fun s : Cut => Q s + Q sᶜ
  refine Pencil.impossible (fun i => Pencil.liftM (V i)) (fun i => Pencil.liftM (Y i))
    (fun s => Pencil.liftM (C s)) (fun i => lift_sym (planeData.symm i)) (fun i => lift_sym (hy i))
    (by rw [← map_sum,planeData.total,map_one]) ?_ ?_ ?_ ?_
  · intro i j
    rw [lift_trace,hd]
    split <;> simp
  · intro s hs
    rw [← map_sum]
    refine ⟨(lift_sym ((planeData.sym_Q hs).add (planeData.sym_Q (card_compl8 hs)))).sub
      (lift_sym (sym_sum _ _ fun j _ => hy j)),?_⟩
    intro i
    rw [Matrix.mul_sub,trace_sub,lift_trace,lift_trace,Finset.mul_sum,trace_sum]
    simp [C,planeData.trace_C _ hs,hd]
  · intro s hs
    rw [← map_sum,← map_sum,← map_mul]
    unfold C
    rw [planeData.split_product hs]
    refine ⟨(lift_sym (planeData.sym_Q (card_compl8 hs))).sub (lift_sym (sym_sum _ _ fun j _ => hy j)),?_⟩
    intro i
    rw [Matrix.mul_sub,trace_sub,lift_trace,lift_trace,planeData.pair _ _ (card_compl8 hs),
      Finset.mul_sum,trace_sum]
    by_cases hi : i ∈ s <;> simp [hd,miss,hi]
  · intro D inst₁ inst₂ inst₃ p hp dp x w hx
    have er := planeData.no_constant_action p hp dp (fun i => (x i).re) (fun i => (w i).re)
      (fun s hs hn => by change C s *ᵥ _ = _; rw [lift_re,hx s hs hn])
    have ei := planeData.no_constant_action p hp dp (fun i => (x i).im) (fun i => (w i).im)
      (fun s hs hn => by change C s *ᵥ _ = _; rw [lift_im,hx s hs hn])
    funext i
    exact Complex.ext (congrFun er i) (congrFun ei i)

/-- A factor span of dimension eight is impossible. -/
theorem Pair.ne_eight {a b : Family} (pairing : Pair a b) : dim a ≠ 8 := by
  intro ha
  obtain ⟨_,_,p,_⟩ := pairing.normalize ha
  exact p.impossible

/-- The (8,10) alternative is impossible. -/
theorem excludePlane : ExcludePlane := fun _ _ h ha _ _ => h.ne_eight ha

/-- After excluding dimension eight it suffices and is necessary to exclude (9,9). -/
theorem fiveFrom_eight_iff_lines : FiveFrom 8 ↔ ExcludeLines :=
  fiveFrom_eight_iff.trans ⟨fun h => h.2,fun h => ⟨excludePlane,h⟩⟩

end
end NLA.Statements.PF01.Eight
