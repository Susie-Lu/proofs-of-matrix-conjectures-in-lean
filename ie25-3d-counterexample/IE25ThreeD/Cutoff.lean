import IE25ThreeD.Transfer
/-! # A minimum of affine bounds with nonpositive outgoing drift -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Finset
open scoped Classical
variable {h D B : ℝ}

/-- Normal cutoff equal to one on the inner cap boundary. -/
def capRamp (D : ℝ) (p : Pt h) := D+1-(1-xi p)/δ h^2

/-- Transverse cutoff with a linear layer correction. -/
def sideRamp (B : ℝ) (p : Pt h) := 4-B*layer p-|v p|/width h

/-- Minimum of one and the two cutoff bounds. -/
def reach (D B : ℝ) (p : Pt h) := min 1 (min (capRamp D p) (sideRamp B p))

/-- The cutoff equals one on the target under the layer bound. -/
lemma reach_one (hd : 0 < δ h) (hl : 0 < width h) (p : Pt h) (hc : cap D p)
    (hv : |v p| ≤ 2*width h) (hu : |B*layer p| ≤ 1) : reach D B p = 1 := by
  apply min_eq_left
  apply le_min
  · have hm : (1-xi p)/δ h^2 ≤ D := (div_le_iff₀ (by positivity)).mpr (by unfold cap at hc; linarith)
    unfold capRamp
    linarith
  · unfold sideRamp
    linarith [(div_le_iff₀ hl).mpr hv,(abs_le.mp hu).2]

/-- Positive cutoff requires the larger cap and at most five transverse widths. -/
lemma reach_support (hd : 0 < δ h) (hl : 0 < width h) (p : Pt h)
    (hu : cap (D+1) p → |B*layer p| ≤ 1) (hp : 0 < reach D B p) :
    cap (D+1) p ∧ |v p| ≤ 5*width h := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (lt_min_iff.mp hp).2
  have hc : cap (D+1) p := by
    unfold capRamp at ha
    have hm := (div_lt_iff₀ (by positivity : 0 < δ h^2)).mp (show (1-xi p)/δ h^2 < D+1 by linarith)
    unfold cap
    linarith
  refine ⟨hc,(div_le_iff₀ hl).mp ?_⟩
  unfold sideRamp at hb
  linarith [(abs_le.mp (hu hc)).1]

/-- Taking minima preserves a common increment bound. -/
lemma min_step {a b c d R : ℝ} (ha : |a-b| ≤ R) (hc : |c-d| ≤ R) :
    |min a c - min b d| ≤ R := by
  rw [abs_le] at *
  rcases le_total a c with h1|h1 <;> rcases le_total b d with h2|h2 <;>
    simp only [min_eq_left h1,min_eq_left h2,min_eq_right h1,min_eq_right h2] <;>
    constructor <;> linarith

/-- The cutoff changes by at most twice h divided by the transverse width. -/
lemma reach_step (hh : 0 < h) (hl : 0 < width h) (hw : width h ≤ δ h^2)
    (hB : 0 ≤ B) (hb : B*width h ≤ 1) (D : ℝ) (p q : Pt h)
    (hu : layer q-layer p = h) (hx : |xi q-xi p| ≤ h) (hv : |v q-v p| ≤ h) :
    |reach D B q - reach D B p| ≤ 2*h/width h := by
  apply min_step (by rw [sub_self,abs_zero]; positivity)
  apply min_step
  · have he : capRamp D q-capRamp D p = (xi q-xi p)/δ h^2 := by unfold capRamp; ring
    rw [he,abs_div,abs_of_pos (hl.trans_le hw)]
    gcongr; linarith
  · have he : sideRamp B q-sideRamp B p =
        -(B*(layer q-layer p)) - (|v q|-|v p|)/width h := by unfold sideRamp; ring
    rw [he,hu]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_of_nonneg (mul_nonneg hB hh.le),abs_div,abs_of_pos hl]
    have h1 : B*h ≤ h/width h := (le_div_iff₀ hl).mpr (by nlinarith [mul_le_mul_of_nonneg_right hb hh.le])
    have h2 := div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans hv) hl.le
    rw [mul_div_assoc]
    linarith

/-- A touching upper bound controls the outgoing increment. -/
lemma delta_le_active (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    {f g : Pt h → ℝ} (p : Pt h) (he : f p = g p) (hl : ∀ q, f q ≤ g q) :
    deltaW f p ≤ deltaW g p := by
  apply sum_le_sum
  intro q _
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith [hl q]) (hn p q)

/-- The layer increment is h times outgoing mass. -/
lemma delta_layer (hn : ∀ p q : Pt h, 0 ≤ forward p q)
    (p : Pt h) (hl : ∀ q, 0 < forward p q → layer q-layer p = h) :
    deltaW layer p = outMass p * h := by
  unfold deltaW outMass
  rw [sum_mul]
  apply sum_congr rfl
  intro q _
  rcases (hn p q).eq_or_lt with hh|hh
  · simp [← hh]
  rw [hl q hh]

/-- The weighted increment of absolute transverse position is at least minus the absolute signed increment.
-/
lemma delta_abs (hn : ∀ p q : Pt h, 0 ≤ forward p q) (p : Pt h) :
    -|deltaW v p| ≤ deltaW (fun q => |v q|) p := by
  rcases le_total 0 (v p) with hv|hv
  · exact (neg_abs_le (deltaW v p)).trans
      (delta_le_active hn p (abs_of_nonneg hv).symm (fun q => le_abs_self _))
  · have hd : deltaW (fun q : Pt h => -v q) p = -deltaW v p := by
      unfold deltaW
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intros; ring
    apply (neg_le_neg (le_abs_self (deltaW v p))).trans
    rw [← hd]
    exact delta_le_active hn p (abs_of_nonpos hv).symm (fun q => neg_le_abs _)

/-- Face imbalance bounds make the cutoff drift nonpositive on its positive set. -/
lemma reach_drift (hn : ∀ p q : Pt h, 0 ≤ forward p q) (p : Pt h) (D B : ℝ)
    (hl : 0 < width h) (hu : deltaW layer p = outMass p*h)
    (hx : deltaW xi p ≤ 0) (hv : |deltaW v p| ≤ B*outMass p*h*width h) :
    deltaW (reach D B) p ≤ 0 := by
  rcases le_total 1 (min (capRamp D p) (sideRamp B p)) with ha|ha
  · apply (delta_le_active (f:=reach D B) (g:=fun _ => 1) hn p (min_eq_left ha) (fun q => min_le_left _ _)).trans
    simp [deltaW]
  rcases le_total (capRamp D p) (sideRamp B p) with hb|hb
  · apply (delta_le_active (f:=reach D B) (g:=capRamp D) hn p ((min_eq_right ha).trans (min_eq_left hb))
      (fun q => (min_le_right _ _).trans (min_le_left _ _))).trans
    have he : deltaW (capRamp D) p = deltaW xi p / δ h^2 := by
      unfold deltaW capRamp
      rw [sum_div]
      apply sum_congr rfl
      intros; ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _)
  · apply (delta_le_active (f:=reach D B) (g:=sideRamp B) hn p ((min_eq_right ha).trans (min_eq_right hb))
      (fun q => (min_le_right _ _).trans (min_le_right _ _))).trans
    have he : deltaW (sideRamp B) p =
        -B * deltaW layer p - deltaW (fun q => |v q|) p / width h := by
      unfold deltaW sideRamp
      rw [sum_div,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intros; ring
    rw [he,hu,sub_nonpos,le_div_iff₀ hl]
    linarith only [hv,delta_abs hn p]

end NLA.Statements.IE25ThreeD
end
