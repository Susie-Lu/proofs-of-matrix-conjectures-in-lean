import PF01Proof.Relations
namespace NLA.Statements.PF01.Eight.Slice
open Finset Module
noncomputable section

/-- A subspace of dimension at most six misses a vector of the zero-sum hyperplane. -/
lemma outside (D : Submodule ℝ V) (hd : finrank ℝ D ≤ 6) : ∃ x, H x ∧ x ∉ D := by
  let J : Form := dotProductEquiv ℝ I (1 : V)
  have dr := (LinearMap.range J).finrank_le
  rw [finrank_self] at dr
  have d := J.finrank_range_add_finrank_ker
  rw [show finrank ℝ V = 8 by simp [V,I]] at d
  by_contra! e
  have le : LinearMap.ker J ≤ D := by
    intro x hx
    apply e
    change (1 : V) ⬝ᵥ x = 0 at hx
    simpa [H,dotProduct] using hx
  have := Submodule.finrank_mono le
  omega

/-- A sufficiently small subspace admits two annihilating forms independent on the hyperplane. -/
theorem pick_forms (D : Submodule ℝ V) (hd : finrank ℝ D ≤ 5) :
    ∃ P Q : Form, D ≤ LinearMap.ker P ∧ D ≤ LinearMap.ker Q ∧ Independent P Q := by
  obtain ⟨v,hv,nv⟩ := outside D (by omega)
  let E := D ⊔ Submodule.span ℝ {v}
  have de : finrank ℝ E ≤ 6 := by
    have vn : v ≠ 0 := fun e => nv (e.symm ▸ D.zero_mem)
    have d := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {v})
    rw [finrank_span_singleton vn] at d
    unfold E
    omega
  obtain ⟨w,hw,nw⟩ := outside E de
  obtain ⟨P,pv,hp⟩ := Submodule.exists_le_ker_of_notMem nv
  obtain ⟨Q,qw,hq⟩ := Submodule.exists_le_ker_of_notMem nw
  refine ⟨P,Q,hp,le_sup_left.trans hq,fun a b e => ?_⟩
  have qv : Q v = 0 := hq (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have eq := e v hv
  rw [qv,mul_zero,add_zero] at eq
  have az := (mul_eq_zero.mp eq).resolve_right pv
  have ew := e w hw
  rw [az,zero_mul,zero_add] at ew
  exact ⟨az,(mul_eq_zero.mp ew).resolve_right qw⟩

/-- A zero determinant for independent first forms forces one common scalar for the other two. -/
lemma scalar_of_zero {P Q L M : Form} (hi : Independent P Q)
    (hz : ∀ x, H x → P x * M x - Q x * L x = 0) :
    ∃ a : ℝ, ∀ x, H x → L x = a * P x ∧ M x = a * Q x := by
  have pol (x y : V) (hx : H x) (hy : H y) :
      P x * M y + P y * M x = Q x * L y + Q y * L x := by
    have e := hz (x+y) (by unfold H at *; simp [sum_add_distrib,hx,hy])
    simp only [map_add] at e
    linarith [hz _ hx,hz _ hy]
  have aux {A B : Form} (ii : Independent A B) (C' : Form)
      (h : ∀ x, H x → A x = 0 → C' x = 0) :
      ∃ a : ℝ, ∀ x, H x → C' x = a * A x := by
    obtain ⟨v,hv,vn⟩ : ∃ v, H v ∧ A v ≠ 0 := by
      by_contra! e
      exact one_ne_zero (ii 1 0 (by intro x hx; simp [e x hx])).1
    refine ⟨C' v / A v,fun x hx => ?_⟩
    have e := h (x - (A x / A v) • v) (by
      unfold H at *
      simp [sum_sub_distrib,← mul_sum,hx,hv]) (by
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ vn,sub_self])
    rw [map_sub,map_smul,smul_eq_mul] at e
    rw [sub_eq_zero.mp e]
    ring
  obtain ⟨a,ha⟩ := aux hi L (by
    intro x hx px
    by_cases qx : Q x = 0
    · have e := hi (M x) (-L x) (fun y hy => by
        have eq := pol x y hx hy
        rw [px,qx] at eq
        linarith)
      exact neg_eq_zero.mp e.2
    have eq := hz _ hx
    rw [px,zero_mul,zero_sub,neg_eq_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left qx)
  refine ⟨a,fun x hx => ⟨ha x hx,?_⟩⟩
  have z := hz x hx
  rw [ha _ hx] at z
  by_cases pn : P x = 0
  · have e := hi (M x - a * Q x) 0 (fun y hy => by
      have ee := pol x y hx hy
      rw [pn,ha x hx,ha y hy,pn] at ee
      linarith)
    exact sub_eq_zero.mp e.1
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show P x * (M x - a*Q x) = 0 by linarith)).resolve_left pn

end
end NLA.Statements.PF01.Eight.Slice
