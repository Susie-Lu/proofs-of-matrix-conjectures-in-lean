import IE53Proof.Projection

/-!
# The characterization

A cycle with support `S` gives `α = α(v)` and `β = α(F v)` with the polynomial condition, and the balance equation
forces `a(1 − α a)` to take both signs on `S`. Conversely, if `a(1 − α a)` takes both signs, there are positive weights
solving the balance equation (`balance_weights`), eigenvectors with those squared lengths (`prescribed_eigen`), and
their sum is a cycle by `second_alpha` and `cycle_iff`.
-/

set_option autoImplicit false

namespace NLA.Statements.IE53

open Matrix

/-- If `t` takes both strict signs on `S`, some positive weights `ω` give `Σ_{a ∈ S} ω a · t a = 0`. -/
lemma balance_weights {S : Finset ℝ} {t : ℝ → ℝ}
    (hp : ∃ a ∈ S, 0 < t a) (hm : ∃ a ∈ S, t a < 0) :
    ∃ ω : ℝ → ℝ, (∀ a ∈ S, 0 < ω a) ∧ ∑ a ∈ S, ω a * t a = 0 := by
  let T := ∑ a ∈ S, t a
  have pick : ∃ j ∈ S, t j ≠ 0 ∧ T / t j ≤ 0 := by
    rcases le_total T 0 with h|h
    · obtain ⟨a,ha,ha'⟩ := hp
      exact ⟨a,ha,ha'.ne', div_nonpos_of_nonpos_of_nonneg h ha'.le⟩
    · obtain ⟨a,ha,ha'⟩ := hm
      exact ⟨a,ha,ha'.ne, div_nonpos_of_nonneg_of_nonpos h ha'.le⟩
  obtain ⟨j,hj,hn,hle⟩ := pick
  refine ⟨fun a => 1 - if a = j then T / t j else 0, ?_, ?_⟩
  · intro a _
    by_cases ha : a = j <;> simp only [ha, ite_true, ite_false] <;> linarith
  · simp only [sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left hj, div_mul_cancel₀ _ hn]
    exact sub_self T

/-- Eigenvectors for the elements of `S` can be chosen with any prescribed positive squared lengths. -/
lemma prescribed_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {S : Finset ℝ}
    (he : ∀ a ∈ S, ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = a • x)
    {ω : ℝ → ℝ} (hp : ∀ a ∈ S, 0 < ω a) :
    ∃ w : ℝ → Fin n → ℝ, ∀ a ∈ S, (w a ≠ 0 ∧ A *ᵥ w a = a • w a) ∧ w a ⬝ᵥ w a = ω a := by
  choose! x hx heig using he
  let c := fun a => Real.sqrt (ω a / (x a ⬝ᵥ x a))
  refine ⟨fun a => c a • x a, ?_⟩
  intro a ha
  have hden := self_pos (hx a ha)
  have hpos := div_pos (hp a ha) hden
  refine ⟨⟨smul_ne_zero (Real.sqrt_pos.mpr hpos).ne' (hx a ha),
    scaled_eigen heig c a ha⟩, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hden.ne']

/-- **The characterization** (`Characterization`). -/
theorem characterize_cycles : Characterization := by
  intro n A h S he lam hl
  constructor
  · rintro ⟨v,hv,hs,hF⟩
    have hq := (cycle_iff h.1 hs).mp hF
    obtain ⟨w,hw,hs⟩ := hs
    have hz := (alpha_iff_balance h hv (fun a ha => (hw a ha).2) hs (alpha A v)).mp rfl
    have hne : S.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hs
      exact hv hs
    have hn (a : ℝ) (ha : a ∈ S) : a * (1 - alpha A v * a) ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        apply h.2.ne_zero
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        exact ⟨w a, (hw a ha).1, by rw [(hw a ha).2, h0, zero_smul]⟩
      · intro h0
        apply hl
        rw [← hq a ha, h0, mul_zero, zero_mul]
    refine ⟨alpha A v, alpha A (F A v), hq, ?_, ?_⟩
    · by_contra! hh
      exact (Finset.sum_neg (fun a ha =>
        mul_neg_of_pos_of_neg (self_pos (hw a ha).1) (lt_of_le_of_ne (hh a ha) (hn a ha))) hne).ne hz
    · by_contra! hh
      exact (Finset.sum_pos (fun a ha =>
        mul_pos (self_pos (hw a ha).1) (lt_of_le_of_ne (hh a ha) (hn a ha).symm)) hne).ne' hz
  · rintro ⟨t,β,hq,hp,hm⟩
    obtain ⟨ω,ho,hz⟩ := balance_weights (t := fun a => a * (1 - t*a)) hp hm
    obtain ⟨w,hw⟩ := prescribed_eigen he ho
    let v := ∑ a ∈ S, w a
    have hv : v ≠ 0 := eigen_sum_ne h.1 (fun a ha => (hw a ha).1)
      ⟨hp.choose, hp.choose_spec.1⟩
    have hs : SupportedOn A v S := ⟨w,fun a ha => (hw a ha).1,rfl⟩
    have ht : alpha A v = t := by
      apply (alpha_iff_balance h hv (fun a ha => (hw a ha).1.2) rfl t).mpr
      refine Eq.trans (Finset.sum_congr rfl ?_) hz
      intro a ha
      rw [(hw a ha).2]
    rw [← ht] at hq
    have hb := second_alpha h hv hs hl hq
    refine ⟨v, hv, hs, (cycle_iff h.1 hs).mpr ?_⟩
    rw [hb]
    exact hq

end NLA.Statements.IE53
