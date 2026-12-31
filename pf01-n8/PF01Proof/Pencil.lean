import PF01Proof.Action
import PF01Proof.Proportional
namespace NLA.Statements.PF01.Eight.Pencil
open Matrix Finset Module
noncomputable section

/-- Projection along the total makes the sum zero. -/
lemma project_sum {D : Type} [AddCommGroup D] [Module ℂ D]
    (a : Fin 8 → D) (v : D) (hv : ∑ i, a i = v) :
    ∑ i, (Submodule.span ℂ {v}).mkQ (a i) = 0 := by
  rw [← map_sum,hv]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton v))

/-- Evaluation of a product is the action of the first matrix on the evaluation of the second. -/
lemma eval_mul (x y : C4) (A B : M4) :
    eval₂ x y (A * B) = act A (eval₂ x y B) := act_mul A B (x,y)

/-- The complex pencil equations force constant action on a nonzero vector on the good cuts of a wide
configuration. -/
theorem impossible (V Y : Fin 8 → M4) (C : Finset (Fin 8) → M4)
    (hs : ∀ i, (V i).IsSymm) (hy : ∀ i, (Y i).IsSymm)
    (ht : ∑ i, V i = 1)
    (hd : ∀ i j, (V i * Y j).trace = if i = j then 1 else 0)
    (ha : ∀ s : Finset (Fin 8), s.card = 4 → C s - ∑ i, Y i ∈ ann V)
    (hb : ∀ s : Finset (Fin 8), s.card = 4 → (∑ i ∈ s, V i) * C s - ∑ i ∈ s, Y i ∈ ann V)
    (noact : ∀ {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
      (p : Fin 8 → D), ∑ i, p i = 0 → 3 ≤ finrank ℂ (diffs ℂ p univ) →
      ∀ x w : C4, (∀ s : Finset (Fin 8), s.card = 4 →
        ∑ i ∈ s, p i ≠ 0 → C s *ᵥ x = w) → x = 0) : False := by
  let T := ∑ i, Y i
  have dv : finrank ℂ (Submodule.span ℂ (Set.range V)) = 8 :=
    (dual_rank (V := Y) (Y := V) fun i j => by rw [trace_mul_comm,hd]; simp only [eq_comm (a := i)]).1
  -- A common kernel would make all complementary sums act like T on the same vector.
  have joint (x : C4) (hx : ∀ G ∈ ann V, G *ᵥ x = 0) : x = 0 := by
    refine noact _ (project_sum V 1 ht) (project_big V 1 ht (by omega)) x (T *ᵥ x) ?_
    intro s h _
    exact sub_eq_zero.mp (by rw [← sub_mulVec]; exact hx _ (ha s h))
  obtain ⟨x,y,xn,W,lin,big⟩ := get_action hs dv (ann_bound hy hd) joint
  -- Quotient out the evaluation line. The orbit still spans at least three dimensions.
  let L := Submodule.span ℂ {W}
  let p := fun i => L.mkQ (act (V i) W)
  let l := fun i => L.mkQ (eval₂ x y (Y i - V i * T))
  have tw : ∑ i, act (V i) W = W := by
    change ∑ i, eval₂ W.1 W.2 (V i) = W
    rw [← map_sum,ht]
    simp [eval₂]
  have dp : 3 ≤ finrank ℂ (diffs ℂ p univ) := project_big _ W tw big
  have hp : ∑ i, p i = 0 := project_sum _ W tw
  have hl : ∑ i, l i = 0 := by
    unfold l
    rw [← map_sum,← map_sum,sum_sub_distrib,← Finset.sum_mul,ht,Matrix.one_mul,
      show ∑ i, Y i = T from rfl,sub_self,map_zero,map_zero]
  -- Evaluate C − T and P C − Y on the same pair, then compare their images modulo W.
  have rel (s : Finset (Fin 8)) (h : s.card = 4) :
      ∃ c : ℂ, (∑ i ∈ s, l i) = c • (∑ i ∈ s, p i) ∧
      C s *ᵥ x = T *ᵥ x + c • W.1 := by
    obtain ⟨c,hc⟩ := lin _ (ha s h)
    obtain ⟨d,hd'⟩ := lin _ (hb s h)
    change eval₂ x y (C s - T) = c • W at hc
    refine ⟨c,?_,?_⟩
    · let P := ∑ i ∈ s, V i
      have he : P * (C s - T) - (∑ i ∈ s, (Y i - V i * T)) =
          P * C s - ∑ i ∈ s, Y i := by
        rw [Matrix.mul_sub,sum_sub_distrib,← Finset.sum_mul]
        unfold P
        abel
      have ev : L.mkQ (eval₂ x y (P * (C s - T) - (∑ i ∈ s, (Y i - V i * T)))) = 0 := by
        rw [he,hd']
        exact (Submodule.Quotient.mk_eq_zero _).mpr (L.smul_mem _ (Submodule.subset_span (Set.mem_singleton W)))
      rw [map_sub,eval_mul,hc,map_smul,map_sub,map_smul,sub_eq_zero] at ev
      unfold l p
      rw [← map_sum,← map_sum,← ev,← map_sum]
      change c • L.mkQ (eval₂ W.1 W.2 P) = c • L.mkQ (∑ i ∈ s, eval₂ W.1 W.2 (V i))
      rw [← map_sum]
    · have e : (C s - T) *ᵥ x = c • W.1 := congrArg Prod.fst hc
      rw [sub_mulVec] at e
      exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  obtain ⟨c,hc⟩ := proportional p l dp hp hl (fun s h => by
    obtain ⟨a,ha',_⟩ := rel s h
    exact ⟨a,ha'⟩)
  apply xn
  refine noact p hp dp x (T *ᵥ x + c • W.1) ?_
  intro s h hn
  obtain ⟨d,hd',e⟩ := rel s h
  simp only [hc,← Finset.smul_sum] at hd'
  have he : c = d := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul,hd',sub_self] : (c - d) • (∑ i ∈ s, p i) = 0)).resolve_right hn)
  rwa [he]

abbrev R4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Entrywise inclusion of real matrices into complex matrices. -/
def liftM : R4 →+* M4 := (algebraMap ℝ ℂ).mapMatrix

/-- Complexification preserves transpose symmetry. -/
lemma lift_sym {A : R4} (h : A.IsSymm) : (liftM A).IsSymm := by
  change (A.map (algebraMap ℝ ℂ))ᵀ = A.map (algebraMap ℝ ℂ)
  rw [← transpose_map,h.eq]

/-- Complexification preserves the trace pairing. -/
lemma lift_trace (A B : R4) : (liftM A * liftM B).trace = ((A * B).trace : ℂ) := by
  rw [← map_mul]
  exact (AddMonoidHom.map_trace (algebraMap ℝ ℂ) (A * B)).symm

/-- A real matrix acts on the real part of a complex vector by the real part of its action. -/
lemma lift_re (A : R4) (x : C4) :
    A *ᵥ (fun i => (x i).re) = (fun i => ((liftM A *ᵥ x) i).re) := by
  funext i
  change (∑ j, A i j * (x j).re) = (∑ j, (A i j : ℂ) * x j).re
  simp [Complex.re_sum]

/-- A real matrix acts on the imaginary part of a complex vector by the imaginary part of its action.
-/
lemma lift_im (A : R4) (x : C4) :
    A *ᵥ (fun i => (x i).im) = (fun i => ((liftM A *ᵥ x) i).im) := by
  funext i
  change (∑ j, A i j * (x j).im) = (∑ j, (A i j : ℂ) * x j).im
  simp [Complex.im_sum]
end
end NLA.Statements.PF01.Eight.Pencil
