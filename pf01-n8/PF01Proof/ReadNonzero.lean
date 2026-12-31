import PF01Proof.NullPair
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The trace coordinates of the singular pair cannot be related by the specified scalar. -/
lemma null_separate (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) (zUnit : IsUnit Z)
    {P Q : Mat} (hk : (P,Q) ∈ coupled a b Z W) (ht : (P * Q).trace = 0)
    (hs : (P * ∑ i, Y i).trace = 0) (pn : P ≠ 0) (ps : ¬ IsUnit P)
    (t : ℝ) : testMap Y P ≠ t • testMap X Q := by
  intro e
  let α (i : Idx) := (Y i * P).trace
  have ha : ∑ i, α i = 0 := by
    unfold α
    rw [← trace_sum,← Finset.sum_mul,trace_mul_comm,hs]
  have pw : (P * W).trace = 0 := by rw [trace_mul_comm]; exact Pair.ortho colAxis.ext hk.1.1
  obtain ⟨k,hk'⟩ := dual_residual pairing.flip colAxis rowAxis colDim (pairing.sym hk.1.1) pw
    (fun _ => rfl) ha
  have ort : ∑ i, α i * (X i * Q).trace = 0 := by
    have he := congrArg (fun A : Mat => (A * Q).trace) hk'
    simp only [Matrix.add_mul,trace_add,ht,zero_add,Finset.sum_mul,trace_sum,
      Matrix.smul_mul,trace_smul,Pair.ortho rowAxis.ext hk.1.2,smul_eq_mul,mul_zero] at he
    exact he
  have eq (i : Idx) : α i = t * (X i * Q).trace - t * ((1/8) * ((∑ j, X j)*Q).trace) := by
    have he := congrFun e i
    rw [trace_mul_comm] at hs
    simp only [testMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,Matrix.sub_mul,
      trace_sub,Matrix.smul_mul,trace_smul,smul_eq_mul,hs] at he
    unfold α
    linarith
  -- Proportionality and trace orthogonality force the squared length of α to vanish.
  have hz : α = 0 := by
    apply dotProduct_self_eq_zero.mp
    calc
      α ⬝ᵥ α = ∑ i, (t * (α i * (X i * Q).trace) -
          α i * (t * ((1/8) * ((∑ j, X j)*Q).trace))) := by
        apply sum_congr rfl
        intro i _
        linear_combination α i * eq i
      _ = 0 := by rw [sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        ort,ha,mul_zero,zero_mul,sub_zero]
  change P + (∑ i, α i • X i) = k • Z at hk'
  rw [hz] at hk'
  simp only [Pi.zero_apply,zero_smul,sum_const_zero,add_zero] at hk'
  have kn : k ≠ 0 := fun he => pn (by rw [hk',he,zero_smul])
  apply ps
  rw [hk']
  exact (isUnit_smul_iff (isUnit_iff_ne_zero.mpr kn).unit Z).mpr zUnit

/-- Every mixed trace map is nonzero on the coupled space. -/
lemma read_nonzero (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) (colDim : dim b = 9) (zUnit : IsUnit Z) (wUnit : IsUnit W)
    {c : ℝ} (hc : finrank ℝ (Intertwine.eig (Z*W) c) = 3) (t : ℝ) :
    ∃ w ∈ coupled a b Z W, readMap X Y t w ≠ 0 := by
  obtain ⟨i,j,ps⟩ := pd_axis pairing rowAxis
  obtain ⟨k,m,pt⟩ := pd_axis pairing.flip colAxis
  obtain ⟨x,mx,hx,xn⟩ := triple_cone (pairing.sym rowAxis.ext.1) (pairing.flip.sym colAxis.ext.1) zUnit wUnit ps pt
    (Pair.ortho colAxis.ext ((space a).add_mem ((space a).smul_mem i rowAxis.total_mem)
      ((space a).smul_mem j rowAxis.ext.1)))
    (Pair.ortho rowAxis.ext ((space b).add_mem ((space b).smul_mem k colAxis.total_mem)
      ((space b).smul_mem m colAxis.ext.1))) (Pair.ortho rowAxis.ext colAxis.ext.1) hc
  obtain ⟨P,Q,hk,ht,hs,pn,pn'⟩ := null_coupled pairing rowAxis colAxis rowDim colDim zUnit wUnit hc mx hx xn
  exact ⟨(P,Q),hk,sub_ne_zero.mpr (null_separate pairing rowAxis colAxis colDim zUnit hk ht hs pn pn' t)⟩

end
end NLA.Statements.PF01.Eight
