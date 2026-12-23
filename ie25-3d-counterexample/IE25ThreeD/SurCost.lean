import IE25ThreeD.TrialCosts
/-! # Surplus cost on the two sides of the strip boundary -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset
open scoped Classical Topology
variable {h c K : ℝ}

/-- The product of normalized surplus, outgoing mass and θ² is bounded by squared surplus over pivot plus
3t²⁸. -/
lemma row_young (p : Pt h) {e : Pt h → ℝ} (he : 0 < e p) (hse : outMass p ≤ e p)
    (hs : 0 ≤ outMass p) (hu : outMass p ≤ 3) :
    normZ e p * outMass p * theta h^2 ≤ surplusK e p^2 / e p + 3*root20 h^28 := by
  have hk : 0 ≤ surplusK e p := sub_nonneg.mpr hse
  have ht : theta h^2 = root20 h^14 := by rw [theta,← pow_mul]
  have hy : 2* (normZ e p * outMass p * theta h^2) ≤
      surplusK e p^2 / e p + 3*root20 h^28 := by
    have h1 : outMass p^2 ≤ 3 * e p := by nlinarith
    rw [ht,normZ]
    field_simp
    linarith only [sq_nonneg (surplusK e p-outMass p*root20 h^14),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ root20 h^28 by positivity)]
  have hz : 0 ≤ normZ e p := div_nonneg hk he.le
  linarith only [hy,mul_nonneg (mul_nonneg hz hs) (sq_nonneg (theta h))]

/-- The strip contribution is controlled by local loss and the number of strip cells times 3t²⁸. -/
lemma sur_strip {e : Pt h → ℝ} (hE : 0 < K) (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    (hp : ∀ p, 0 < e p) (hs : ∀ p, outMass p ≤ e p) (hu : ∀ p : Pt h, outMass p ≤ 3)
    (hed : ∀ p : Pt h, bothQ p ≤ K*outMass p*theta h^2*env p^2)
    (hz : ∀ p : Pt h, ¬window p → bothQ p = 0) :
    surCost e (fun p => ¬strip h ≤ depth p) ≤ K * (
      (∑ p ∈ univ.filter (fun p : Pt h => cap 20 p ∧ |v p| ≤ 2*width h), surplusK e p ^ 2 / e p) +
      countW (fun p : Pt h => window p ∧ depth p < strip h) * (3*root20 h^28)) := by
  let P := fun p : Pt h => window p ∧ depth p < strip h
  have hc : countW P * (3*root20 h^28) =
      ∑ _p ∈ univ.filter P, 3*root20 h^28 := by
    rw [sum_const,nsmul_eq_mul]
    unfold countW
    congr 3
    ext; simp
  rw [hc,surCost,sum_filter,sum_filter,sum_filter,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p _
  have hn0 : 0 ≤ outMass p := sum_nonneg fun q _ => hn p q
  have hz0 : 0 ≤ normZ e p := div_nonneg (sub_nonneg.mpr (hs p)) (hp p).le
  have hnn : 0 ≤ surplusK e p ^ 2 / e p := div_nonneg (sq_nonneg _) (hp p).le
  by_cases hw : window p
  · by_cases hd : strip h ≤ depth p
    · rw [ite_eq_right (not_not.mpr hd)]
      exact mul_nonneg hE.le (add_nonneg (ite_nonneg hnn le_rfl)
        (ite_nonneg (by positivity) le_rfl))
    · have hb : P p := ⟨hw,lt_of_not_ge hd⟩
      rw [ite_eq_left hd,ite_eq_left (show cap 20 p ∧ |v p| ≤ 2*width h from ⟨hw.1,hw.2.2.2⟩),ite_eq_left hb]
      have hbound := (hed p).trans (mul_le_of_le_one_right (by positivity) (env_le p))
      exact (mul_le_mul_of_nonneg_left hbound hz0).trans ((by
        ring : normZ e p * (K*outMass p*theta h^2) = K*(normZ e p*outMass p*theta h^2)).le.trans
        (mul_le_mul_of_nonneg_left (row_young p (hp p) (hs p) hn0 (hu p)) hE.le))
  · rw [hz p hw,mul_zero]
    simp only [ite_self]
    exact mul_nonneg hE.le (add_nonneg (ite_nonneg hnn le_rfl)
      (ite_nonneg (by positivity) le_rfl))

/-- Both terms in the strip bound scale as t²² times the edge energy scale. -/
lemma strip_scale (hh : 0 < h) (ht : root20 h ^ 20 = h) (F J : ℝ) :
    F / h * δ h ^ 3 * width h + J * δ h * width h * strip h / h ^ 3 * (3 * root20 h ^ 28) =
    (F+3*J)*root20 h^22*(theta h^2*volW h) := by
  unfold volW δ width strip theta ell
  field_simp
  generalize root20 h = t at *
  rw [← ht]
  ring

/-- Pointwise interior control and integrated strip control each yield relative surplus cost of order t²².
-/
theorem surplus_of_bounds (base : TrialBasics) (pivot : PivotPart)
    (hl : LossPart) (ho : OutflowPart) (hc : CountsPart) (he : EdgePart)
    (ha : AmplitudePart) : SurplusPart := by
  intro c hcp
  obtain ⟨H,hH,hh'⟩ := ha
  obtain ⟨J,hJ,hj⟩ := hc
  obtain ⟨E,hE,he'⟩ := he
  obtain ⟨G,hG,hg⟩ := ho c hcp
  obtain ⟨F,hF,hf⟩ := hl 20 c (by norm_num) hcp
  constructor
  · refine ⟨G,hG,?_⟩
    filter_upwards [basic_small,hg,hh'] with h hs hO hA
    intro e hp
    obtain ⟨ht,_,_,hn,hqa⟩ := base hs.1 hs.2
    have h1 : h * δ h = root20 h ^ 22 := by rw [δ,show (22:ℕ) = 20+2 by decide,pow_add,ht]
    have h2 : trialA h = ∑ p : Pt h, bothQ p := by
      rw [trialA,hqa,hqa,← sum_add_distrib]; rfl
    rw [surCost,h2,sum_filter,mul_sum,← h1,← mul_assoc]
    apply sum_le_sum
    intro p _
    split_ifs with hd
    · by_cases hw : window p
      · exact mul_le_mul_of_nonneg_right (hO e hp p hw hd) (bothQ_nn hn p)
      · rw [(off_window hn ((hA p).2.2.2.2 hw)).1,mul_zero,mul_zero]
    · exact mul_nonneg (by have := hs.1; unfold δ; positivity) (bothQ_nn hn p)
  · refine ⟨E^2*(F+3*J),by positivity,?_⟩
    filter_upwards [basic_small,hh',hj,he',hf] with h hs hA hC hQ hL
    intro e hp
    obtain ⟨hh,hs⟩ := hs
    obtain ⟨ht,_,hu,hn,_⟩ := base hh hs
    have hpiv := pivot hh (by linarith) (by positivity : 0 < c*h^2) hp
    apply (sur_strip hE hn (fun p => (hpiv p).1) (fun p => (hpiv p).2.1) hu hQ.2
      (fun p hw => (off_window hn ((hA p).2.2.2.2 hw)).1)).trans
    have hm := add_le_add (hL e hp)
      (mul_le_mul_of_nonneg_right hC.2.2.1 (by positivity : 0 ≤ 3*root20 h^28))
    rw [strip_scale hh ht] at hm
    apply (mul_le_mul_of_nonneg_left hm hE.le).trans
    have ht0 : 0 < root20 h := Real.rpow_pos_of_pos hh _
    exact (show E*((F+3*J)*root20 h^22*(theta h^2*volW h)) =
      E^2*(F+3*J)*root20 h^22*(theta h^2*volW h/E) from by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hQ.1 (by positivity))

end NLA.Statements.IE25ThreeD
end
