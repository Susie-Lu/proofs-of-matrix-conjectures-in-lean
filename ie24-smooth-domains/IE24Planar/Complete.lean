import IE24Planar.Classify
import IE24Planar.Sharp
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}

/-- Every closure point admits a local estimate by the diagonal sign or the grazing stencil. -/
theorem patch_bound : ∀ Ω, SmoothDomain Ω → ∀ c : ℝ, 0 < c →
    ∀ z ∈ closure Ω, PatchBound Ω c z := by
  intro Ω ho c hc z hz
  obtain ⟨R,hR,hs⟩ := classify ho hz
  have hr : 0 < R/8 := by positivity
  rcases hs with h|⟨b,X,Y,rfl,⟨hm,hn⟩|⟨hm,hn⟩⟩
  · apply inflow_patch hr
    intro h' hh ht p hp
    simpa only [one_mul] using flux_sign ho hh ht h (.inl rfl) p hp
  · apply outflow_patch hc hr
    intro h hh ht p hp
    exact ⟨by simpa only [neg_one_mul,neg_nonpos] using flux_sign ho hh ht hm (.inr rfl) p hp,
      injection_bound ho hh ht hn p hp⟩
  · apply Stencil.grazing_patch (b := b) ho hr
    exact fun _ hh ht p hp => geometry_good ho hh ht hm hn p hp

/-- For every fixed positive c, RILU with parameter ch² satisfies hA ≤ U M on fine meshes under
GraphOK. -/
theorem rilu_upper : UpperPart 0 := upper_of_local patch_bound

/-- A single Poincaré constant P works for all c > 0. Both methods with parameter ch²
have positive pivots and satisfy hA ≤ U M and M ≤ (1+cP)A on the respective spaces.
The upper constant U and the mesh threshold H may depend on c. -/
theorem bounds_for_parameter (ho : SmoothDomain Ω) :
    ∃ P > (0 : ℝ), ∀ c : ℝ, 0 < c → ∃ U > (0 : ℝ), ∃ H > (0 : ℝ),
      ∀ h : ℝ, 0 < h → h < H → ∀ e, EitherPivot h Ω (c*h^2) e →
        (∀ p, 0 < e p) ∧
        (∀ x, h * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ U * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
        (∀ x, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1:ℝ))) = 0 →
          x ⬝ᵥ (M h Ω e *ᵥ x) ≤ (1+c*P) * (x ⬝ᵥ (A h Ω *ᵥ x))) := by
  obtain ⟨G,hG,graph⟩ := eventually_graphOK Ω ho
  obtain ⟨P,hP,B,hB,pc⟩ := weighted_poincare Ω ho
  refine ⟨P,hP,?_⟩
  intro c hc
  obtain ⟨U,hU,D,hD,upper⟩ := rilu_upper Ω ho c hc
  refine ⟨U,hU,min (min 1 (1/c)) (min G (min B D)),by positivity,?_⟩
  intro h hh hs e he
  simp only [lt_min_iff] at hs
  have hg := graph h hh hs.2.1
  have hr : 0 < c*h^2 := by positivity
  have hr' : c*h^2 < 1 := by
    have hch : h*c < 1 := (lt_div_iff₀ hc).mp hs.1.2
    calc
      c*h^2 = h*c*h := by ring
      _ < 1*h := mul_lt_mul_of_pos_right hch hh
      _ < 1 := by simpa using hs.1.1
  refine ⟨positive_pivots hh hg hr he,?_,?_⟩
  · intro x
    have bound (f) (hf : IsRILU h Ω (c*h^2) f) :
        h * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ U * (x ⬝ᵥ (M h Ω f *ᵥ x)) := by
      simpa only [Nat.cast_zero,zero_div,add_zero,Real.rpow_one] using
        upper h hh hs.2.2.2 hg hr' f hf x
    rcases he with he|he
    · exact bound e he
    obtain ⟨f,hf⟩ := GridOrder.exists_isRILU h Ω (c*h^2)
    exact (bound f hf).trans
      (mul_le_mul_of_nonneg_left (compare_forms hh hg hr hr' hf he x) hU.le)
  · intro x hx
    simpa only [Nat.cast_zero,zero_div,Real.rpow_zero,one_mul] using
      complement_bound 0 hh hs.1.1 hg hc (pc h hh hs.2.2.1) he x hx

/-- Both recurrences at perturbation h² satisfy the sharp two-sided form estimates. -/
theorem planar_bounds : KappaFrom 0 := by
  intro Ω ho
  obtain ⟨P,_,bounds⟩ := bounds_for_parameter ho
  obtain ⟨U,hU,H,hH,both⟩ := bounds 1 one_pos
  let K := max U (1+1*P)
  have hK : 0 < K := hU.trans_le (le_max_left _ _)
  have common (h : ℝ) (hh : 0 < h) (hs : h < H) (e : Pt h Ω → ℝ)
      (he : EitherPivot h Ω (1*h^2) e) :
      (∀ p, 0 < e p) ∧
      (∀ x, h * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤ K * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
      (∀ x, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1:ℝ))) = 0 →
        x ⬝ᵥ (M h Ω e *ᵥ x) ≤ K * (x ⬝ᵥ (A h Ω *ᵥ x))) := by
    obtain ⟨hp,upper,lower⟩ := both h hh hs e he
    refine ⟨hp,fun x => (upper x).trans ?_,fun x hx => (lower x hx).trans ?_⟩
    · apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      rw [M_energy]
      exact sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (hp p).le
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (A_nn hh x)
  simp only [Nat.cast_zero,zero_div,add_zero,Real.rpow_one,Real.rpow_zero,one_mul]
  exact ⟨⟨1,one_pos,K,hK,H,hH,fun h hh hs e he => common h hh hs e (.inl he)⟩,
    ⟨1,one_pos,K,hK,H,hH,fun h hh hs e he => common h hh hs e (.inr he)⟩⟩

end NLA.Statements.IE24Planar
end
