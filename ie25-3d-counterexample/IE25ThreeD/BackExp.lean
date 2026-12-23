import IE25ThreeD.Parts
/-! # Exponential comparison functions for four sides of the tube -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset
open scoped Classical
variable {t h : ℝ}

/-- Coefficient from the term of degree 22 in the exponential series. -/
def expConst : ℝ := 1000^22 * (Nat.factorial 22 : ℝ)

/-- The exponential of −1/(1000t) is at most 1000²² times 22 factorial times t²². -/
lemma exp_tail (ht : 0 < t) :
    Real.exp (-(1/(1000*t))) ≤ expConst*t^22 := by
  rw [Real.exp_neg]
  have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 1/(1000*t)) 22
  rw [← one_div]
  apply (one_div_le_one_div_of_le (by positivity) he).trans
  unfold expConst
  rw [one_div,one_div,inv_pow,inv_div,mul_pow]
  field_simp
  ring_nf; norm_num

/-- Tube widening absorbs the quadratic exponential error of a transverse step. -/
lemma exp_increment (ht : 0 < t) (hu : t ≤ 1/10000) {d : ℝ} (hd : |d| ≤ t^20) :
    Real.exp ((d-t^2*t^20/1000)/t^17) ≤ 1+d/t^17 := by
  have ht1 : t ≤ 1 := by linarith
  have he : (d-t^2*t^20/1000)/t^17 = d/t^17-t^5/1000 := by
    field_simp

  rw [he]
  have hd' : |d/t^17| ≤ t^3 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < t^17),div_le_iff₀ (by positivity),← pow_add]
    exact hd
  have h5 : t^5 ≤ t^3 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  have hb : |d/t^17-t^5/1000| ≤ 2*t^3 := by
    rw [abs_le] at hd' ⊢
    constructor <;> linarith [show 0 ≤ t^5 by positivity]
  have hs : 2*t^3 ≤ 1 := by
    linarith [pow_le_pow_of_le_one ht.le ht1 (show (1:ℕ) ≤ 3 by decide),pow_one t]
  have hu' := Real.abs_exp_sub_one_sub_id_le (hb.trans hs)
  have hq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hq
  linarith only [(abs_le.mp hu').2,hq,mul_le_mul_of_nonneg_right hu (show 0 ≤ t^5 by positivity),
    show 0 ≤ t^5 by positivity]

/-- Exponential of the signed excess over one wall in units of t¹⁷. -/
def wave (g : Pt h → ℝ) (p q : Pt h) := Real.exp ((g q - g p -
    (strip h+δ h*(layer p-layer q))/1000)/root20 h^17)

/-- Sum of the four signed transverse exponentials. -/
def wall (p q : Pt h) := wave xi p q + wave (fun a => -xi a) p q +
    wave v p q + wave (fun a => -v a) p q

/-- Each exponential at the reference point is at most a constant times hδ. -/
lemma wave_small (p : Pt h) (ht : 0 < root20 h) (ht20 : root20 h^20 = h) (g : Pt h → ℝ) :
    wave g p p ≤ expConst*h*δ h := by
  have he : (g p - g p -(strip h+δ h*(layer p-layer p))/1000)/root20 h^17 =
      -(1/(1000*root20 h)) := by
    rw [sub_self,sub_self,mul_zero,add_zero,strip]
    field_simp
    ring
  rw [wave,he]
  exact (exp_tail ht).trans_eq (by rw [show (22:ℕ) = 20+2 by decide,pow_add,ht20,δ,mul_assoc])

/-- At the reference point the total wall term is at most four times the single exponential bound. -/
lemma wall_small (p : Pt h) (ht : 0 < root20 h) (ht20 : root20 h^20 = h) :
    wall p p ≤ 4*expConst*h*δ h := by
  have hm := wave_small p ht ht20
  unfold wall
  linarith only [hm xi,hm (fun a => -xi a),hm v,hm (fun a => -v a)]

/-- The exponential wall term is nonnegative. -/
lemma wall_nonneg (p q : Pt h) : 0 ≤ wall p q := by unfold wall wave; positivity

/-- Outside the tube at least one exponential makes the sum at least one. -/
lemma wall_large (p q : Pt h) (ht : 0 < root20 h)
    (ho : (strip h+δ h*(layer p-layer q))/1000 < |xi q-xi p| ∨
          (strip h+δ h*(layer p-layer q))/1000 < |v q-v p|) : 1 ≤ wall p q := by
  have hw (g : Pt h → ℝ) (hg : (strip h+δ h*(layer p-layer q))/1000 < |g q-g p|) :
      1 ≤ wave g p q + wave (fun a => -g a) p q := by
    unfold wave
    rcases lt_abs.mp hg with h1|h1
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [Real.one_le_exp_iff]
      exact div_nonneg (by linarith) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [Real.one_le_exp_iff]
      exact div_nonneg (by linarith) (by positivity)
  unfold wall
  rw [add_assoc (wave xi p q + _)]
  rcases ho with hx|hv
  · exact le_add_of_le_of_nonneg (hw xi hx) (by unfold wave; positivity)
  · exact le_add_of_nonneg_of_le (by unfold wave; positivity) (hw v hv)

/-- Zero incoming coordinate drift makes the corresponding exponential superharmonic for predecessor
averaging. -/
lemma wave_mean (ht : 0 < root20 h) (hu : root20 h ≤ 1/10000) (ht20 : root20 h^20 = h)
    (p q : Pt h) (hn : ∀ r, 0 ≤ forward r q) (g : Pt h → ℝ)
    (hl : ∀ r, 0 < forward r q → layer q - layer r = h)
    (hg : ∀ r, 0 < forward r q → |g r-g q| ≤ h)
    (hd : ∑ r, forward r q * (g r - g q) = 0) :
    (∑ r, forward r q * wave g p r) ≤ (∑ r, forward r q) * wave g p q := by
  have hb (r : Pt h) (hw : 0 < forward r q) :
      wave g p r ≤ wave g p q * (1+(g r-g q)/root20 h^17) := by
    have he : (g r-g p-(strip h+δ h*(layer p-layer r))/1000)/root20 h^17 =
        (g q-g p-(strip h+δ h*(layer p-layer q))/1000)/root20 h^17 +
        (g r-g q-root20 h^2*root20 h^20/1000)/root20 h^17 := by
      rw [ht20,δ,show layer r = layer q-h by linarith [hl r hw]]
      ring
    rw [wave,wave,he,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_increment ht hu ((hg r hw).trans_eq ht20.symm)
  calc
    _ ≤ ∑ r, forward r q * (wave g p q * (1+(g r-g q)/root20 h^17)) := by
      apply sum_le_sum
      intro r _
      rcases (hn r).eq_or_lt with hz|hz
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (hb r hz) hz.le
    _ = (∑ r, forward r q) * wave g p q +
        (∑ r, forward r q * (g r - g q)) * wave g p q / root20 h^17 := by
      rw [sum_mul,sum_mul,sum_div,← sum_add_distrib]
      apply sum_congr rfl
      intros; ring
    _ = _ := by rw [hd]; ring

/-- With zero transverse drifts the sum of four exponentials dominates its predecessor average. -/
lemma wall_mean (ht : 0 < root20 h) (hu : root20 h ≤ 1/10000) (ht20 : root20 h^20 = h)
    (p q : Pt h) (hn : ∀ r, 0 ≤ forward r q)
    (hs : ∀ r, 0 < forward r q → layer q-layer r = h ∧ |xi q-xi r| ≤ h ∧ |v q-v r| ≤ h)
    (hx : ∑ r, forward r q * (xi r - xi q) = 0)
    (hv : ∑ r, forward r q * (v r - v q) = 0) :
    (∑ r, forward r q * wall p r) ≤ (∑ r, forward r q) * wall p q := by
  have both (g : Pt h → ℝ) (hg : ∀ r, 0 < forward r q → |g q-g r| ≤ h)
      (hd : ∑ r, forward r q * (g r - g q) = 0) :
      ((∑ r, forward r q * wave g p r) ≤ (∑ r, forward r q) * wave g p q) ∧
      ((∑ r, forward r q * wave (fun a => -g a) p r) ≤
        (∑ r, forward r q) * wave (fun a => -g a) p q) := by
    have hl := fun r hw => (hs r hw).1
    refine ⟨wave_mean ht hu ht20 p q hn g hl
      (fun r hw => by rw [abs_sub_comm]; exact hg r hw) hd,
      wave_mean ht hu ht20 p q hn _ hl ?_ ?_⟩
    · intro r hw
      rw [neg_sub_neg]
      exact hg r hw
    · simp only [neg_sub_neg,show ∀ r, g q-g r = -(g r-g q) from fun r => (neg_sub _ _).symm,
        mul_neg,sum_neg_distrib,hd,neg_zero]
  have h1 := both xi (fun r hw => (hs r hw).2.1) hx
  have h2 := both v (fun r hw => (hs r hw).2.2) hv
  simp only [wall,mul_add,sum_add_distrib]
  exact add_le_add (add_le_add (add_le_add h1.1 h1.2) h2.1) h2.2

/-- Inflow estimate plus a layer correction for injection. -/
def backRamp (K c : ℝ) (p : Pt h) := K*h*δ h+2*c*h*(layer p+δ h)

/-- On a balanced row the corrected ramp and wall propagate the predecessor bounds. -/
lemma back_step {K c : ℝ} {p q : Pt h} {e : Pt h → ℝ}
    (hh : 0 < h) (hc : 0 < c) (he : 0 < e q) (hes : outMass q ≤ e q)
    (hk : surplusK e q = inj (c*h^2) q + ∑ r, forward r q * normZ e r)
    (hi : (∑ r, forward r q) = outMass q) (ha : a h q = outMass q + ∑ r, forward r q)
    (hn : ∀ r, 0 ≤ forward r q)
    (hl : ∀ r, 0 < forward r q → layer q-layer r = h)
    (hw : (∑ r, forward r q * wall p r) ≤ (∑ r, forward r q)*wall p q)
    (hb : 0 ≤ backRamp K c q)
    (ih : ∀ r, 0 < forward r q → normZ e r ≤ backRamp K c r + wall p r) :
    normZ e q ≤ backRamp K c q + wall p q := by
  have hs : 0 ≤ outMass q := hi ▸ sum_nonneg (s:=univ) (fun r _ => hn r)
  have hj : inj (c*h^2) q ≤ 2*c*h^2*outMass q := by
    unfold inj
    split
    · positivity
    · rw [ha,hi]; exact le_of_eq (by ring)
  have hr : (∑ r, forward r q * normZ e r) ≤
      (∑ r, forward r q) * (backRamp K c q - 2*c*h^2) + ∑ r, forward r q * wall p r := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro r _
    rcases (hn r).eq_or_lt with hz|hz
    · simp [← hz]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hz.le
    exact (ih r hz).trans_eq (by
      unfold backRamp
      rw [show layer r = layer q-h by linarith [hl r hz]]
      ring)
  rw [hi] at hr hw
  rw [normZ, div_le_iff₀ he]
  linarith only [hk,hj,hr,hw,
    mul_le_mul_of_nonneg_left hes (add_nonneg hb (wall_nonneg p q))]

end NLA.Statements.IE25ThreeD
end
