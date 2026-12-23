import IE25ThreeD.TrialCosts
/-! # Edge energy from phase separation -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset Filter Real
open scoped Classical Topology
variable {h H : ℝ}

/-- Carrier angle measured in units of the transverse grid step. -/
def phase (p : Pt h) := theta h * v p / h

/-- Phase changes by at most θ and has a unit-weight step of size θ/√2 in the inner region. -/
def EdgeGeometry := ∀ᶠ h : ℝ in 𝓝[>] 0,
  (∀ p q : Pt h, 0 < forward p q → |phase p-phase q| ≤ theta h) ∧
  (∀ p : Pt h, innerBox p → window p → ∃ q : Pt h, forward p q = 1 ∧
    phase q-phase p = theta h/Real.sqrt 2)

/-- Orthogonal projection gives a squared difference of at least θ² divided by eight times the amplitude
constant squared. -/
lemma phase_lower {t a b x y : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hH : 0 < H)
    (ha : 1/H ≤ a) (hd : y-x = t/Real.sqrt 2) :
    t^2/(8*H^2) ≤ (a*cos x-b*cos y)^2+(a*sin x-b*sin y)^2 := by
  have h1 : a^2 * (sin (y-x))^2 ≤ (a*cos x-b*cos y)^2+(a*sin x-b*sin y)^2 := by
    rw [sin_sub]
    have hq := sin_sq_add_cos_sq y
    linarith only [sq_nonneg ((a*cos x-b*cos y)*cos y+(a*sin x-b*sin y)*sin y),
      congrArg (fun r => ((a*cos x-b*cos y)^2+(a*sin x-b*sin y)^2)*r) hq]
  rw [hd] at h1
  have hr : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hs : 0 ≤ t/Real.sqrt 2 := by positivity
  have hb : t/Real.sqrt 2 ≤ 1 := (div_le_self ht hr).trans hu
  have h2 : t/Real.sqrt 2 / 2 ≤ sin (t/Real.sqrt 2) := by
    linarith [sin_ge_sub_cube hs,pow_le_pow_of_le_one hs hb (by decide : (1:ℕ) ≤ 3),
      pow_one (t/Real.sqrt 2)]
  apply le_trans _ h1
  have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2)
    (pow_le_pow_left₀ (by positivity) h2 2) (sq_nonneg _) (sq_nonneg _)
  apply le_trans _ hm
  rw [div_pow (t/Real.sqrt 2),div_pow t,Real.sq_sqrt (by norm_num)]
  exact le_of_eq (by field_simp; ring)

/-- The change of a modulated carrier is bounded by the sum of amplitude and angular errors. -/
lemma trig_change {a b x y t U : ℝ} (hu : 0 ≤ U) (ht : 0 ≤ t) (ha : |a| ≤ U)
    (hb : |a-b| ≤ U*t) (hx : |x-y| ≤ t) (hy : |y| ≤ 1) :
    (a*x-b*y)^2 ≤ (2*U*t)^2 := by
  have hm : |a*x-b*y| ≤ 2*U*t := by
    rw [show a*x-b*y=a*(x-y)+(a-b)*y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul ha hx (abs_nonneg _) hu,
      mul_le_mul hb hy (abs_nonneg _) (mul_nonneg hu ht)]
  simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2

/-- The paired row energy sums the squared Euclidean differences over successors. -/
lemma bothQ_sum (p : Pt h) : bothQ p = ∑ q, forward p q *
    ((trialC p-trialC q)^2+(trialS p-trialS q)^2) := by
  simp only [bothQ,edgeEnergy,mul_add,sum_add_distrib]

/-- The paired row energy is at most 8H² times outgoing mass, θ² and the squared envelope. -/
lemma edge_upper (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    (ht : 0 ≤ theta h) (hl : lam h ≤ theta h) (p : Pt h) (ha : |amp p| ≤ H*env p)
    (hb : ∀ q, 0 < forward p q → |amp p-amp q| ≤ H*lam h*env p)
    (hx : ∀ q, 0 < forward p q → |phase p-phase q| ≤ theta h) :
    bothQ p ≤ 8*H^2*outMass p*theta h^2*env p^2 := by
  rw [bothQ_sum,outMass,mul_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro q _
  rcases (hn p q).eq_or_lt with hz|hz
  · simp [← hz]
  have he : 0 ≤ H*env p := (abs_nonneg _).trans ha
  have hc {x y : ℝ} := trig_change (x:=x) (y:=y) he ht ha (show |amp p-amp q| ≤ H*env p*theta h by
    linarith only [hb q hz,mul_le_mul_of_nonneg_left hl he])
  have hc1 := hc ((abs_cos_sub_cos_le (phase p) (phase q)).trans (hx q hz)) (abs_cos_le_one _)
  have hc2 := hc ((abs_sin_sub_sin_le (phase p) (phase q)).trans (hx q hz)) (abs_sin_le_one _)
  exact (mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) hz.le).trans_eq (by ring)

/-- Inner points supply the total energy lower bound and edge increments supply the row upper bound. -/
theorem edge_of_bounds (base : TrialBasics) (geo : EdgeGeometry)
    (ha : AmplitudePart) (hc : CountsPart) : EdgePart := by
  obtain ⟨H,hH,hh'⟩ := ha
  obtain ⟨J,hJ,hj⟩ := hc
  refine ⟨8*H^2*(1+J),by positivity,?_⟩
  filter_upwards [basic_small,geo,hh',hj] with h hs hg hA hC
  obtain ⟨hh,hs⟩ := hs
  obtain ⟨_,_,_,hn,he⟩ := base hh hs
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have ht1 : root20 h ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  have hl : lam h ≤ theta h := pow_le_pow_of_le_one ht.le ht1 (by decide)
  have hth : 0 < theta h := by unfold theta; positivity
  have hth1 : theta h ≤ 1 := pow_le_one₀ ht.le ht1
  constructor
  · have hm : (countW (innerBox (h:=h)))*(theta h^2/(8*H^2)) ≤ trialA h := by
      unfold countW
      rw [← nsmul_eq_mul,← sum_const,trialA,he,he,← sum_add_distrib,sum_filter]
      apply sum_le_sum
      intro p _
      change _ ≤ bothQ p
      split_ifs with hp
      · have hap := (hA p).2.1 hp
        have hwp : window p := by
          by_contra hw
          rw [((hA p).2.2.2.2 hw).1] at hap
          exact (by positivity : 0 < 1/H).not_ge hap
        obtain ⟨q,hq,hphase⟩ := hg.2 p hp hwp
        rw [bothQ_sum]
        apply le_trans _ (single_le_sum (fun r _ => mul_nonneg (hn p r)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ q))
        rw [hq,one_mul]
        exact phase_lower hth.le hth1 hH hap hphase
      · exact bothQ_nn hn p
    apply le_trans _ hm
    apply le_trans _ (mul_le_mul_of_nonneg_right hC.2.2.2 (by positivity))
    have hv : 0 ≤ volW h := by unfold volW δ width ell; positivity
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (theta h)) hv]
  · intro p
    have hs0 : 0 ≤ outMass p := sum_nonneg fun q _ => hn p q
    apply (edge_upper hn hth.le hl p (hA p).1 (hA p).2.2.1 (hg.1 p)).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hs0
    exact le_mul_of_one_le_right (by positivity) (by linarith)

end NLA.Statements.IE25ThreeD
end
