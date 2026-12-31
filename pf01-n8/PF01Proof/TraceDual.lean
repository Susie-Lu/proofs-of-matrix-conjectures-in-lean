import PF01Proof.Dyad
import PF01Proof.Comm
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W : Mat} {f g : Cut → ℝ}

/-- The full subspace of symmetric real four-by-four matrices. -/
def symmetricAll : Submodule ℝ Mat where
  carrier := {P | P.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun h k => h.add k
  smul_mem' := fun _ _ h => h.smul _

/-- Symmetric four-by-four matrices have dimension at most ten. -/
lemma symmetric_dim : finrank ℝ symmetricAll ≤ 10 := by
  let U := symmetricAll
  let b := finBasis ℝ U
  have d := sym_bound (U.subtype ∘ b) (fun i => (b i).property)
    (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U))
  rwa [Fintype.card_fin] at d

/-- The trace annihilator of the nine-dimensional column span among symmetric matrices is the Z line.
-/
lemma trace_line (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colDim : dim b = 9)
    {R : Mat} (hr : R.IsSymm) (ht : ∀ s : Cut, s.card = 4 → (R * b s).trace = 0) :
    ∃ t : ℝ, R = t • Z := by
  have ne : Z ∉ space b := fun e =>
    rowAxis.nz (sq_trace_zero (pairing.sym rowAxis.ext.1) (Pair.ortho rowAxis.ext e))
  have inc : space b ≤ symmetricAll := fun _ hp => pairing.flip.sym hp
  obtain ⟨k,hk⟩ := hyp_span inc (symmetric_dim.trans (by change 10 ≤ dim b + 1; omega))
    (pairing.sym rowAxis.ext.1) ne (show R ∈ symmetricAll from hr)
  have aux (P : Mat) (hp : P ∈ space b) : ((R - k • Z)*P).trace = 0 := by
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    rw [Matrix.mul_sum,trace_sum]
    apply sum_eq_zero
    intro s _
    rw [Matrix.mul_smul,trace_smul,Matrix.sub_mul,trace_sub,ht _ s.property,
      Matrix.smul_mul,trace_smul,rowAxis.ext.2 _ s.property,smul_zero,sub_zero,smul_zero]
  exact ⟨k,sub_eq_zero.mp (sq_trace_zero (pairing.flip.sym hk) (aux _ hk))⟩

/-- The row coefficient total pairs to four with each column. -/
lemma trace_total (rowAxis : Axis a b X Z f) {s : Cut} (cutSize : s.card = 4) :
    ((∑ i, X i) * b s).trace = 4 := by
  rw [Finset.sum_mul,trace_sum]
  simp only [rowAxis.coord _ _ cutSize,miss_sum,univ_inter,card_compl8 cutSize]
  norm_num

/-- Subtracting the dual representation of the trace values leaves only an axis term. -/
lemma dual_residual (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (rowDim : dim a = 9) {R : Mat} (hr : R.IsSymm) (hz : (R * Z).trace = 0)
    {α : Idx → ℝ} (he : ∀ i, α i = (X i * R).trace) (ht : ∑ i, α i = 0) :
    ∃ t : ℝ, R + (∑ i, α i • Y i) = t • W := by
  apply trace_line pairing.flip colAxis rowDim (hr.add (sym_comb _ (fun i => pairing.flip.sym (colAxis.mem i)) _))
  intro s hs
  have e : (R * a s).trace = ∑ i ∈ s, α i := by
    rw [rowAxis.rep _ hs,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,hz,smul_zero,
      add_zero,trace_mul_comm,Finset.sum_mul,trace_sum]
    exact sum_congr rfl (fun i _ => (he i).symm)
  rw [Matrix.add_mul,trace_add,e,Finset.sum_mul,trace_sum]
  simp only [Matrix.smul_mul,trace_smul,colAxis.coord _ _ hs,smul_eq_mul]
  have eq := sum_miss_compl α sᶜ
  rw [compl_compl] at eq
  rw [eq,sum_add_sum_compl,ht]

/-- With a fixed nonzero second factor, proportional symmetric products have proportional first
factors. -/
lemma dyad_inj {p r q : Vec} (hq : q ≠ 0) {k : ℝ}
    (e : dyad p q = k • dyad r q) : p = k • r := by
  have eq : dyad (p - k • r) q = 0 := by
    ext i j
    have h := congrArg (fun M : Mat => M i j) e
    simp only [dyad,vecMulVec,of_apply,Matrix.add_apply,Matrix.smul_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.zero_apply] at h ⊢
    linear_combination h
  obtain ⟨i,hi⟩ : ∃ i, q i ≠ 0 := by by_contra! hn; exact hq (funext hn)
  let x := p - k • r
  have zero (j) : x j * q i + q j * x i = 0 :=
    congrArg (fun M : Mat => M j i) eq
  have xi : x i = 0 := (mul_eq_zero.mp (show x i * q i = 0 by
    linarith [zero i])).resolve_right hi
  apply sub_eq_zero.mp
  funext j
  have e' := zero j
  rw [xi,mul_zero,add_zero] at e'
  exact (mul_eq_zero.mp e').resolve_right hi

/-- If the pairings with all Yᵢq coincide, the testing vector is proportional to the other dyad factor
r. -/
lemma constant_action (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (colDim : dim b = 9) {r q p : Vec} (hz : Z = dyad r q) (hq : q ≠ 0)
    (hw : W *ᵥ q = 0) {t : ℝ} (ht : ∀ i, p ⬝ᵥ (Y i *ᵥ q) = t) :
    ∃ k : ℝ, p = k • r := by
  let R := dyad p q
  let S := ∑ i, X i
  have e (s : Cut) (hs : s.card = 4) : ((R - (2*t) • S) * b s).trace = 0 := by
    have et : (R * b s).trace = 2 * (↑(s.card) * t) := by
      unfold R
      rw [dyad_trace (pairing.flip.sym (member _ _ hs)),colAxis.action hw hs,sum_mulVec,dotProduct_sum]
      simp [ht]
    unfold S
    rw [Matrix.sub_mul,trace_sub,et,Matrix.smul_mul,trace_smul,trace_total rowAxis hs,hs,
      smul_eq_mul]
    norm_num
    ring
  obtain ⟨k,hk⟩ := trace_line pairing rowAxis colDim ((dyad_sym p q).sub ((pairing.sym rowAxis.total_mem).smul _)) e
  obtain ⟨i,j,hij,hi,_,_,_⟩ := two_perp q q
  have z (l : Vec) : i ⬝ᵥ (dyad l q *ᵥ i) = 0 := by
    rw [dyad_action,hi,zero_smul,zero_add,dotProduct_smul,dotProduct_comm i q,hi,smul_zero]
  have zi : i ⬝ᵥ (Z *ᵥ i) = 0 := hz ▸ z r
  have ns : i ⬝ᵥ S *ᵥ i ≠ 0 := by
    intro he
    obtain ⟨m,n,pd⟩ := pd_axis pairing rowAxis
    apply hij.ne_zero 0
    apply pd_kernel pd
    apply quad_zero pd.posSemidef
    change i ⬝ᵥ ((m • S + n • Z) *ᵥ i) = 0
    rw [add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_smul,he,zi,smul_zero,smul_zero,add_zero]
  have e' := congrArg (fun M : Mat => i ⬝ᵥ M *ᵥ i) hk
  change i ⬝ᵥ (R - (2*t) • S) *ᵥ i = i ⬝ᵥ (k • Z) *ᵥ i at e'
  unfold R at e'
  rw [sub_mulVec,smul_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    z,zi,smul_zero,smul_eq_mul,sub_eq_zero] at e'
  have et := (mul_eq_zero.mp e'.symm).resolve_right ns
  rw [et,zero_smul,sub_zero,hz] at hk
  exact ⟨k,dyad_inj hq hk⟩

end
end NLA.Statements.PF01.Eight
