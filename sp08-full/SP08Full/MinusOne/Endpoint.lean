import Mathlib
import MinusOne.Stability

open NLA.Statements.SP08 IntervalSpreadNeg

section
open MinusOne
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}

lemma MinusOne.mix_box (hn : 2 ≤ n) (hA : EntryInterval (-1) A)
    (ht : 0 < t) (htn : t ≤ 1 / (n : ℝ)) :
    -1 < -1 + 2*t ∧ -1 + 2*t ≤ 0 ∧ EntryInterval (-1 + 2*t) (mix A t) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht2 : 2*t ≤ 1 := by
    nlinarith only [(le_div_iff₀ (by linarith : (0 : ℝ) < n)).mp htn,
      mul_le_mul_of_nonneg_left hn' ht.le]
  refine ⟨by linarith, by linarith, ?_, fun i j => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, mix, hA.1.apply i j]
  · obtain ⟨lo, hi⟩ := hA.2 i j
    have hpos : 0 ≤ 1 - t := by linarith
    unfold mix
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left lo hpos],
           by linarith only [mul_le_mul_of_nonneg_left hi hpos]⟩

lemma MinusOne.best_half (hn : 2 ≤ n) (ht : 0 < t) (htn : t ≤ 1 / (n : ℝ)) :
    IsBestSize n (n / 2) (-1 + 2*t) := by
  let k := n / 2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htn' := (le_div_iff₀ (by linarith : (0 : ℝ) < n)).mp htn
  have hpos : 0 ≤ 4*(1-t) := by
    nlinarith only [htn', mul_le_mul_of_nonneg_left hn' ht.le]
  refine ⟨by omega, fun j _ => ?_⟩
  change candSq n j _ ≤ candSq n k _
  rw [← sub_nonneg]
  have factor : candSq n k (-1 + 2*t) - candSq n j (-1 + 2*t) =
      4*(1-t)*((k : ℝ)-j)*((n : ℝ)-(1+t)*(k+j)) := by
    unfold candSq
    ring
  rw [factor]
  rcases lt_trichotomy j k with hj | hj | hj
  · have gap : (k : ℝ) + j + 1 ≤ n := by
      exact_mod_cast (show k + j + 1 ≤ n by omega)
    have hkj : (j : ℝ) ≤ k := by exact_mod_cast hj.le
    have small := mul_le_mul_of_nonneg_left (show (k : ℝ) + j ≤ n by linarith) ht.le
    exact mul_nonneg (mul_nonneg hpos (sub_nonneg.mpr hkj))
      (by nlinarith only [gap, small, htn'])
  · rw [hj, sub_self, mul_zero, zero_mul]
  · have gap : (n : ℝ) ≤ k + (j : ℝ) := by
      exact_mod_cast (show n ≤ k + j by omega)
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj.le
    have large : 0 ≤ t * ((k : ℝ) + j) := by positivity
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr hkj))
      (by nlinarith only [gap, large])

lemma MinusOne.mix_compare (h : ExactNegFrom 2) (hn : 2 ≤ n) (hA : EntryInterval (-1) A)
    (ht : 0 < t) (htn : t ≤ 1 / (n : ℝ)) :
    spread (mix A t) ≤ spread (candidate n (n / 2) (-1 + 2*t)) := by
  obtain ⟨ha, ha', hM⟩ := mix_box hn hA ht htn
  obtain ⟨heq, bound⟩ := h _ ha ha' n (by simpa using hn) _ (best_half hn ht htn)
  rw [heq]
  exact (bound _ hM).1

lemma MinusOne.approx_compare (h : ExactNegFrom 2) (hn : 2 ≤ n) (hA : EntryInterval (-1) A)
    (ht : 0 < t) (htn : t ≤ 1 / (n : ℝ)) :
    spread A ≤ spread (candidate n (n / 2) (-1)) +
      4 * ((n : ℝ)^2 + ((n / 2 : ℕ) : ℝ)^2) * t := by
  have hn0 : 0 < n := by omega
  obtain ⟨_, ha, hM⟩ := mix_box hn hA ht htn
  have h₁ := spread_cost hn0 hA.1 hM.1
  have h₂ := mix_compare h hn hA ht htn
  have h₃ := spread_cost hn0
    (candidate_entryInterval n (n / 2) (-1 + 2*t) (by linarith)).1
    (candidate_entryInterval n (n / 2) (-1) (by norm_num)).1
  rw [candidate_cost (Nat.div_le_self n 2) ht.le] at h₃
  linarith only [h₁, h₂, h₃, mix_cost hA ht.le]

lemma MinusOne.endpoint_compare (h : ExactNegFrom 2) (hn : 2 ≤ n) (hA : EntryInterval (-1) A) :
    spread A ≤ spread (candidate n (n / 2) (-1)) := by
  -- If a positive gap remained, choose t so that the error is at most half the gap.
  let C := 4 * ((n : ℝ)^2 + ((n / 2 : ℕ) : ℝ)^2)
  let gap := spread A - spread (candidate n (n / 2) (-1))
  by_contra! hgt
  have hg : 0 < gap := sub_pos.mpr hgt
  have hn0 : 0 < n := by omega
  have hc : 0 < C := by unfold C; positivity
  let t := min (1 / (n : ℝ)) (gap / (2*C))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have small : t * (2*C) ≤ gap := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have bound : gap ≤ C * t :=
    sub_le_iff_le_add'.mpr (approx_compare h hn hA ht (min_le_left _ _))
  nlinarith only [small, bound, hg]

end

-- Witness assembly adapted from `exactNegFrom_implies_fallatXing`
-- (in `NegHalf/Statement.lean`).
theorem fallatXing_minus_one (h : NLA.Statements.SP08.ExactNegFrom 2) :
    NLA.Statements.SP08.TargetMinusOneFrom 2 := by
  intro n hn
  have hn2 : 2 ≤ n := by simpa using hn
  refine ⟨candidate n (n / 2) (-1), (candidate_entryInterval _ _ _ (by norm_num)).1,
    fun i j => ?_, IntervalSpreadNeg.candidate_rank (by norm_num) (by omega) (by omega),
    fun A hA => MinusOne.endpoint_compare h hn2 hA⟩
  simp only [candidate]
  split_ifs <;> simp
