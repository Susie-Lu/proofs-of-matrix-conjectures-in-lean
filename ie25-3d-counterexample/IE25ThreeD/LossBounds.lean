import IE25ThreeD.Cutoff
import IE25ThreeD.CapCount
/-! # Size and support of the localized injection -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset Filter
open scoped Classical Topology
variable {h D B c : ℝ} {e : Pt h → ℝ}

/-- The twentieth power of the mesh scale is h. -/
lemma root_eq (hh : 0 < h) : root20 h ^ 20 = h := by
  rw [root20,← Real.rpow_mul_natCast hh.le]
  norm_num

/-- The longitudinal and transverse scales are positive and ordered with the mesh and cap thickness. -/
lemma small_powers (hh : 0 < h) (hs : h < 1/10000) :
    0 < δ h ∧ 0 < width h ∧ h ≤ width h ∧ width h ≤ δ h^2 ∧ δ h^2 ≤ δ h ∧ h ≤ δ h^3*width h := by
  have ht : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have hu : root20 h ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  unfold δ width
  rw [← pow_mul,← pow_mul,← pow_add]
  exact ⟨by positivity,by positivity,(root_eq hh).symm.le.trans
    (pow_le_pow_of_le_one ht.le hu (by decide : 5 ≤ (20:ℕ))),
    pow_le_pow_of_le_one ht.le hu (by decide),
    pow_le_pow_of_le_one ht.le hu (by decide),(root_eq hh).symm.le.trans
      (pow_le_pow_of_le_one ht.le hu (by decide : 2*3+5 ≤ (20:ℕ)))⟩

/-- For fixed cutoff parameters the width and layer correction eventually satisfy their unit bounds. -/
lemma cutoff_small (B D : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    B*width h ≤ 1 ∧ B*(10*(D+1)*δ h) ≤ 1 := by
  have hu : Tendsto (fun h => B*width h) (𝓝[>] 0) (𝓝 0) := by
    simpa [width] using (root_small.pow 5).const_mul B
  have hv : Tendsto (fun h => B*(10*(D+1)*δ h)) (𝓝[>] 0) (𝓝 0) := by
    simpa [δ] using ((root_small.pow 2).const_mul (10*(D+1))).const_mul B
  exact (hu.eventually (ge_mem_nhds zero_lt_one)).and (hv.eventually (ge_mem_nhds zero_lt_one))

/-- The target loss is dominated by the loss weighted with the fourth power of the cutoff. -/
lemma sub_loss (hh : 0 < h) (hs : h < 1/10000) (hB : 0 < B)
    (hb : B*(10*(D+1+1)*δ h) ≤ 1) (hD : 0 < D) (hp : ∀ p, 0 < e p) :
    (∑ p ∈ univ.filter (fun p : Pt h => cap D p ∧ |v p| ≤ 2*width h), surplusK e p^2 / e p) ≤
    ∑ p, fourth (reach D B p) * (surplusK e p^2 / e p) := by
  obtain ⟨hd,hl,hw,hw',_,_⟩ := small_powers hh hs
  rw [sum_filter]
  apply sum_le_sum
  intro p _
  split_ifs with hq
  · have hc : cap (D+1) p := by
      unfold cap
      have hi := hq.1
      unfold cap at hi
      nlinarith
    have hu := (cap_box hh hs (by linarith : 0 < D+1) (hw.trans hw') p hc).1
    have hx : |B*layer p| ≤ 1 := by
      rw [abs_mul,abs_of_pos hB]
      exact (mul_le_mul_of_nonneg_left hu hB.le).trans hb
    simp [fourth,reach_one hd hl p hq.1 hq.2 hx]
  · exact mul_nonneg (by unfold fourth; positivity) (div_nonneg (sq_nonneg _) (hp p).le)

/-- Coefficient for injection in the enlarged cap box. -/
def injConst (D c : ℝ) := 27*(10*(D+1))*(3*(D+4))*10*(6*c)

/-- Localized injection is bounded by a constant times δ³ times width divided by h. -/
lemma inj_estimate (hh : 0 < h) (hs : h < 1/10000) (hB : 0 < B)
    (hb : B*(10*(D+1+1)*δ h) ≤ 1) (hD : 0 < D) (hc : 0 < c)
    (ha : ∀ p, a h p ≤ 6) :
    (∑ p : Pt h, fourth (reach D B p) * inj (c*h^2) p) ≤
      injConst (D+1) c / h * δ h^3 * width h := by
  obtain ⟨hd,hl,hw,hw',hd',_⟩ := small_powers hh hs
  let P := fun p : Pt h => cap (D+1) p ∧ |v p| ≤ 5*width h
  have hi (p : Pt h) : fourth (reach D B p) * inj (c*h^2) p ≤
      if P p then 6*c*h^2 else 0 := by
    by_cases hv : 0 < reach D B p
    · have hu (hhc : cap (D+1) p) : |B*layer p| ≤ 1 := by
        rw [abs_mul,abs_of_pos hB]
        exact (mul_le_mul_of_nonneg_left
          (cap_box hh hs (by linarith : 0 < D+1) (hw.trans hw') p hhc).1 hB.le).trans hb
      have hp : P p := reach_support hd hl p hu hv
      rw [ite_eq_left hp]
      have hf : fourth (reach D B p) ≤ 1 := by
        unfold fourth
        exact pow_le_one₀ (le_max_right _ _) (max_le (min_le_left _ _) zero_le_one)
      have hn : inj (c*h^2) p ≤ 6*c*h^2 := by
        unfold inj
        split
        · positivity
        · linarith only [mul_le_mul_of_nonneg_left (ha p) (by positivity : 0 ≤ c*h^2)]
      exact (mul_le_mul_of_nonneg_left hn (by unfold fourth; positivity)).trans
        (mul_le_of_le_one_left (by positivity) hf)
    · simp only [fourth,max_eq_right (le_of_not_gt hv)]
      split <;> norm_num
      positivity
  apply (sum_le_sum (s:=univ) (fun p _ => hi p)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hn := cap_card hh hs (show 0 < D+1 by positivity) (hw.trans hw') hd' hw
  have hc' : ((univ.filter P).card:ℝ) = countW P := by
    unfold countW
    congr 2
    ext; simp
  rw [hc']
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 6*c*h^2)).trans_eq
    (by unfold injConst; field_simp)

/-- The fourth-order error times total pivot mass fits the localized injection scale. -/
lemma error_estimate (hh : 0 < h) (hs : h < 1/10000) (hc : 0 < c)
    (he : ∀ p, e p ≤ (1+c*h^2)*a h p) (ha : ∀ p, a h p ≤ 6) :
    110*(2*h/width h)^4*(∑ p, e p) ≤
      (110*16*216*((1+c)*6)) / h * δ h^3 * width h := by
  have hu (p : Pt h) : e p ≤ (1+c)*6 := by
    apply (he p).trans
    apply (mul_le_mul_of_nonneg_left (ha p) (by positivity : 0 ≤ 1+c*h^2)).trans
    gcongr
    exact mul_le_of_le_one_right hc.le (by nlinarith)
  have ht := sum_le_sum (s:=univ) (fun p _ => hu p)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  have hm := ht.trans (mul_le_mul_of_nonneg_right (global_card hh hs) (by positivity))
  obtain ⟨hd,hl,_,_,_,hi⟩ := small_powers hh hs
  have hw : width h^4 = h := by rw [width,← pow_mul]; exact root_eq hh
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 110*(2*h/width h)^4)).trans
  rw [div_pow,hw]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+c by positivity)]

end NLA.Statements.IE25ThreeD
end
