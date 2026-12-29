import Mathlib
import TailBasics
import MinusOne.Classification

/-! # The best block sizes are the integers nearest `n/(3+a)`

`IsBestSize n k a` (in `Defs.lean`) says that `k ≤ n` maximizes `candSq n · a` over `0, …, n`. Completing the square,
`candSq n k a = 4n²/(3+a) − (1−a)(3+a)(k − n/(3+a))²`, and `(1−a)(3+a) > 0` for `−1 ≤ a < 1`, so the best sizes are
the integers nearest to `n/(3+a)`: one of them, or two when `n/(3+a)` is a half-integer. `sp08_best_sizes` proves this
for every `n ≥ 2` and `−1 ≤ a < 1`.

Part 1 (`BestSizes.iff_nearest`) is the proof of `RightSpread.best_iff_nearest` (in `TailBasics.lean`, for
`−1 < a < 1`), with the interiority of best sizes at `a = −1` taken from `MinusOne.best_interior`. Parts 2 and 3 follow
from part 1, because `n/(3+a)` lies between `n/4` and `n/2`. -/

open NLA.Statements.SP08

namespace BestSizes

/-- Best sizes lie strictly between `0` and `n`, for every `−1 ≤ a < 1`. -/
theorem interior {a : ℝ} (hl : -1 ≤ a) (hu : a < 1) {n k : ℕ} (hn : 2 ≤ n)
    (hk : IsBestSize n k a) : 0 < k ∧ k < n := by
  rcases hl.eq_or_lt with h | h
  · subst h
    exact MinusOne.best_interior hn hk
  · exact RightSpread.best_interior h hu hn hk

/-- `n/(3+a)` lies between `n/4` and `n/2`. -/
theorem bounds {a : ℝ} (hl : -1 ≤ a) (hu : a < 1) (n : ℕ) :
    (n:ℝ)/4 ≤ (n:ℝ)/(3+a) ∧ (n:ℝ)/(3+a) ≤ (n:ℝ)/2 := by
  have hd : 0 < 3+a := by linarith
  have hne : (3+a) ≠ 0 := hd.ne'
  have hx : (n:ℝ)/(3+a) * (3+a) = n := by field_simp
  have hx0 : 0 ≤ (n:ℝ)/(3+a) := div_nonneg (Nat.cast_nonneg n) hd.le
  constructor
  · nlinarith [mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1 - a)]
  · nlinarith [mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1 + a)]

/-- A size `k` is best exactly when `k ≤ n` and `k` is within `1/2` of `n/(3+a)`. -/
theorem iff_nearest {a : ℝ} (hl : -1 ≤ a) (hu : a < 1) {n k : ℕ} (hn : 2 ≤ n) :
    IsBestSize n k a ↔ k ≤ n ∧ |(k:ℝ) - (n:ℝ)/(3+a)| ≤ 1/2 := by
  have hd : 0 < 3+a := by linarith
  have hb : 0 < 1-a := by linarith
  constructor
  · intro hk
    refine ⟨hk.1, ?_⟩
    rw [abs_le]
    obtain ⟨hp, hi⟩ := interior hl hu hn hk
    have hleft := hk.2 (k-1) (by omega)
    have hright := hk.2 (k+1) (by omega)
    simp only [candSq, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,
      Nat.cast_add] at hleft hright
    have hm : 0 ≤ (1-a)*(2*(n:ℝ)-(3+a)*(2*k-1)) := by nlinarith only [hleft]
    have hP : 0 ≤ (1-a)*((3+a)*(2*k+1)-2*(n:ℝ)) := by nlinarith only [hright]
    have hh := nonneg_of_mul_nonneg_right hm hb
    have hg := nonneg_of_mul_nonneg_right hP hb
    constructor <;> field_simp <;> linarith
  · rintro ⟨hkn, habs⟩
    rw [abs_le] at habs
    obtain ⟨h₁, h₂⟩ := habs
    field_simp at h₁ h₂
    refine ⟨hkn, fun j _ => ?_⟩
    rcases lt_trichotomy j k with h | rfl | h
    · have hj : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      have hv : 0 ≤ 2*(n:ℝ)-(3+a)*(k+j) := by
        nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr hj) hd.le]
      have hj' : 0 ≤ (k:ℝ)-j := by linarith
      unfold candSq
      nlinarith only [mul_nonneg (mul_nonneg hb.le hj') hv]
    · rfl
    · have hj : (k:ℝ)+1 ≤ j := by exact_mod_cast h
      have hv : 0 ≤ (3+a)*(k+j)-2*(n:ℝ) := by
        nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hj) hd.le]
      have hj' : 0 ≤ (j:ℝ)-k := by linarith
      unfold candSq
      nlinarith only [mul_nonneg (mul_nonneg hb.le hj') hv]

/-- When `n/(3+a) = m + 1/2`, the best sizes are exactly `m` and `m + 1`. -/
theorem half_integer {a : ℝ} (hl : -1 ≤ a) (hu : a < 1) {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (n:ℝ)/(3+a) = m + 1/2) (k : ℕ) :
    IsBestSize n k a ↔ ((k:ℤ) = m ∨ (k:ℤ) = m+1) := by
  obtain ⟨-, hhi⟩ := bounds hl hu n
  rw [hm] at hhi
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [iff_nearest hl hu hn, hm, abs_le]
  constructor
  · rintro ⟨-, h₁, h₂⟩
    have e₁ : (m:ℝ) ≤ ((k:ℤ):ℝ) := by push_cast; linarith
    have e₂ : ((k:ℤ):ℝ) ≤ (m:ℝ) + 1 := by push_cast; linarith
    have f₁ : m ≤ (k:ℤ) := by exact_mod_cast e₁
    have f₂ : (k:ℤ) ≤ m + 1 := by exact_mod_cast e₂
    omega
  · intro h
    have hk : (k:ℝ) = m ∨ (k:ℝ) = m + 1 := by
      rcases h with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hkle : (k:ℝ) ≤ n := by rcases hk with h | h <;> linarith
    refine ⟨by exact_mod_cast hkle, ?_, ?_⟩ <;> rcases hk with h | h <;> linarith

/-- When `n/(3+a)` is not a half-integer, there is exactly one best size. -/
theorem unique_of_not_half {a : ℝ} (hl : -1 ≤ a) (hu : a < 1) {n : ℕ} (hn : 2 ≤ n)
    (hnot : ¬ ∃ m : ℤ, (n:ℝ)/(3+a) = m + 1/2) : ∃! k : ℕ, IsBestSize n k a := by
  obtain ⟨hlo, hhi⟩ := bounds hl hu n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊(n:ℝ)/(3+a) + 1/2⌋ := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact Int.floor_nonneg.mpr (by linarith)
  have hzl : (z:ℝ) ≤ (n:ℝ)/(3+a) + 1/2 := by
    rw [hz]
    exact Int.floor_le _
  have hzu : (n:ℝ)/(3+a) + 1/2 < z + 1 := by
    rw [hz]
    exact Int.lt_floor_add_one _
  have hc : ((z.toNat : ℕ) : ℝ) = z := by
    have h : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    exact_mod_cast h
  have hk : IsBestSize n z.toNat a := by
    rw [iff_nearest hl hu hn, hc, abs_le]
    refine ⟨?_, by linarith, by linarith⟩
    have h : ((z.toNat : ℕ) : ℝ) ≤ n := by
      rw [hc]
      linarith
    exact_mod_cast h
  refine ⟨z.toNat, hk, fun j hj => ?_⟩
  by_contra hne
  obtain ⟨-, a₁, a₂⟩ := And.imp_right abs_le.mp ((iff_nearest hl hu hn).mp hj)
  obtain ⟨-, b₁, b₂⟩ := And.imp_right abs_le.mp ((iff_nearest hl hu hn).mp hk)
  rw [hc] at b₁ b₂
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' : (j:ℝ) + 1 ≤ ((z.toNat : ℕ) : ℝ) := by exact_mod_cast h
    rw [hc] at h'
    exact hnot ⟨(j:ℤ), by push_cast; linarith⟩
  · have h' : ((z.toNat : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [hc] at h'
    exact hnot ⟨z, by linarith⟩

end BestSizes

/-- **The best block sizes**, for every order `n ≥ 2` and every `a ∈ [−1, 1)`: (1) `k` is a best size exactly when
`k ≤ n` and `|k − n/(3+a)| ≤ 1/2`, that is, when `k` is an integer nearest to `n/(3+a)`; (2) if `n/(3+a) = m + 1/2`
for an integer `m`, the best sizes are exactly `m` and `m + 1`; (3) otherwise there is exactly one best size. -/
theorem sp08_best_sizes (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a) (ha1 : a < 1) :
    (∀ k : ℕ, IsBestSize n k a ↔ k ≤ n ∧ |(k:ℝ) - (n:ℝ)/(3+a)| ≤ 1/2) ∧
    (∀ m : ℤ, (n:ℝ)/(3+a) = m + 1/2 → ∀ k : ℕ, IsBestSize n k a ↔ ((k:ℤ) = m ∨ (k:ℤ) = m+1)) ∧
    ((¬ ∃ m : ℤ, (n:ℝ)/(3+a) = m + 1/2) → ∃! k : ℕ, IsBestSize n k a) :=
  ⟨fun _ => BestSizes.iff_nearest ha ha1 hn, fun _ hm k => BestSizes.half_integer ha ha1 hn hm k,
    BestSizes.unique_of_not_half ha ha1 hn⟩
