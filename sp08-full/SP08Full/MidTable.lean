import TailFiveBlocks

/-! # The middle face table (7/50 ≤ b ≤ 9/20, orders n ≥ 18)

The penalty `penalty n b`, the far level
`farLevel n b = 4n²/(4−b) − (penalty/400)·b(4−b)` with its comparison against the best candidate
(`farLevel_lt_best`), the both-words-crossed side condition (`cost18`), and the middle face catalogue
`FarFaceBounds b` (constant 111/400) with its reductions to `farLevel` (`faceLevel_le`, `capLevel_le`,
`far_single_upper`, `far_pair_upper`). The catalogue is certified for 7/50 ≤ b ≤ 9/20 by `ChartChecks`;
`UpperInterval.midTable` packages all of this as a `RightSpread.WordFlow.FarTable`.
-/

open RightCore
open RightSpread (best_rounding_loss fiveQuotient)

/-! ## Far Window -/
section
namespace IntervalSpread.WordFlow
open NLA.Statements.SP08

noncomputable def penalty (n b : ℝ) : ℝ :=
  if n<20 then 65 else if n<21 ∧ b<1/3 then 90 else 10001/100

noncomputable def farLevel (n b : ℝ) : ℝ :=
  4*n^2/(4-b) - (penalty n b/400)*b*(4-b)

theorem farLevel_lt_best {n k : ℕ} {b : ℝ} (hn : 18 ≤ n) (hb : 0 < b)
    (lb : 7/50≤b) (ub : b≤9/20) (hk : IsBestSize n k (1-b)) : farLevel n b < candSq n k (1-b) := by
  have hc : 0 < 4-b := by linarith
  have H := best_rounding_loss (by omega) hb (by linarith) hk
  unfold farLevel penalty
  split
  · next h =>
      have lo : (18:ℝ)≤n := by exact_mod_cast hn
      have hi : (n:ℝ)≤19 := by
        have h20 : n<20 := by exact_mod_cast h
        exact_mod_cast (show n≤19 by omega)
      apply lt_of_lt_of_le _ (hk.2 5 (by omega))
      unfold candSq
      push_cast
      rw [sub_lt_iff_lt_add,div_lt_iff₀ hc]
      have aux : ((n:ℝ)-20+5*b)^2 < (65/400)*(4-b)^2 := by
        have hs := mul_nonneg (show 0≤13/10-((n:ℝ)-20+5*b) by linarith)
          (show 0≤13/10+((n:ℝ)-20+5*b) by linarith)
        nlinarith only [hs,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤71/20)
          (show 71/20≤4-b by linarith) 2]
      nlinarith only [mul_lt_mul_of_pos_left aux hb]
  have n20 : 20≤n := by
    have : ¬ (n:ℝ)<20 := by assumption
    exact_mod_cast le_of_not_gt this
  split
  · next h =>
      have eq : n=20 := by
        have : n<21 := by exact_mod_cast h.1
        omega
      subst n
      apply lt_of_lt_of_le _ (hk.2 5 (by decide))
      unfold candSq
      push_cast
      rw [sub_lt_iff_lt_add,div_lt_iff₀ hc]
      have aux : 25*b^2 < (90/400)*(4-b)^2 := by
        nlinarith only [pow_le_pow_left₀ hb.le h.2.le 2,h.2]
      nlinarith only [mul_lt_mul_of_pos_left aux hb]
  · nlinarith only [H,mul_pos hb hc]

theorem cost18 {n b : ℝ} (hn : 18≤n) (hb : 7/50≤b) (hu : b≤9/20) :
    1600*n^2*b > penalty n b*((4-b)*(8-b))^2 := by
  have bd := mul_le_mul (show 4-b≤193/50 by linarith) (show 8-b≤393/50 by linarith)
    (by linarith) (by norm_num)
  have sq := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) bd 2
  have low (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (nx : x≤n) (by' : y≤b) :=
    mul_le_mul (pow_le_pow_left₀ hx nx 2) by' hy (sq_nonneg _)
  unfold penalty
  split
  · nlinarith only [sq,low _ _ (by norm_num) (by norm_num) hn hb]
  have hn : 20≤n := le_of_not_gt (by assumption)
  split
  · nlinarith only [sq,low _ _ (by norm_num) (by norm_num) hn hb]
  · next h =>
      by_cases h' : n<21
      · have bb : 1/3≤b := le_of_not_gt (fun e => h ⟨h',e⟩)
        nlinarith only [sq,low _ _ (by norm_num) (by norm_num) hn bb]
      · nlinarith only [sq,low _ _ (by norm_num) (by norm_num) (le_of_not_gt h') hb]

end IntervalSpread.WordFlow
end

/-! ## Far Face Bounds -/
section
namespace IntervalSpread.WordFlow
open Matrix NLA.Statements.SP08

/-- Bound checked by the chart for a given total mass and effective squared deficit. -/
noncomputable def faceLevel (M b D : ℝ) : ℝ := 4*M^2/(4-b)-(111/400)*b*(4-b)*D

def FarFaceBounds (b : ℝ) : Prop :=
  ∀ x y z w M : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → x+y+z+w=M →
    (spread (fiveQuotient 0 y x z w b))^2 ≤ faceLevel M b ((min z (min w (M/21)))^2) ∧
    (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b ((min z (min w (M/21)))^2) ∧
    (M/10≤x → z≤M/21 → w≤M/10 →
      (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b ((min w (M/21))^2)) ∧
    (M/10≤x → z≤M/21 → M/10≤w →
      (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b ((M/21)^2*((93+52*b)/111)))

theorem faceLevel_le {M b D : ℝ} (hb : 0<b) (hB : b<1)
    (hn : 18≤M) (hD : (min M 20/21)^2≤D) : faceLevel M b D ≤ farLevel M b := by
  have hc : 0<4-b := by linarith
  have le : penalty M b ≤ 111*D := by
    unfold penalty
    split
    · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤18/21)
        (show (18:ℝ)/21≤ min M 20/21 by linarith [le_min hn (by norm_num : (18:ℝ)≤20)]) 2
      linarith
    rw [min_eq_right (by linarith : 20≤M)] at hD
    split <;> linarith
  unfold faceLevel farLevel
  nlinarith only [mul_le_mul_of_nonneg_right le (mul_pos hb hc).le]

theorem capLevel_le {M b : ℝ} (hn : 18≤M) (hb : 7/50≤b) (hB : b<1) :
    faceLevel M b ((M/21)^2*((93+52*b)/111)) ≤ farLevel M b := by
  have hc : 0<4-b := by linarith
  have le : penalty M b ≤ M^2/441*(93+52*b) := by
    have hh (x y : ℝ) (hx : 0≤x) (hy : 0≤93+52*y) (nx : x≤M) (by' : y≤b) :=
      mul_le_mul (pow_le_pow_left₀ hx nx 2)
        (show 93+52*y≤93+52*b by linarith) hy (sq_nonneg _)
    unfold penalty
    split
    · nlinarith only [hh _ _ (by norm_num) (by norm_num) hn hb]
    have hn : 20≤M := le_of_not_gt (by assumption)
    split
    · nlinarith only [hh _ _ (by norm_num) (by norm_num) hn hb]
    · next h =>
        by_cases h' : M<21
        · have bb : 1/3≤b := le_of_not_gt (fun e => h ⟨h',e⟩)
          nlinarith only [hh _ _ (by norm_num) (by norm_num) hn bb]
        · nlinarith only [hh _ _ (by norm_num) (by norm_num) (le_of_not_gt h') hb]
  unfold faceLevel farLevel
  nlinarith only [mul_le_mul_of_nonneg_right le (mul_pos (by linarith : 0<b) hc).le]

theorem far_single_upper {n : ℕ} {b x y z w : ℝ} (hn : 18≤n)
    (hb : 0<b) (hB : b<1) (B : FarFaceBounds b)
    (hx : 0≤x) (hy : 0≤y) (hz : 1≤z) (hw : 1≤w) (tot : x+y+z+w=n) :
    (spread (fiveQuotient 0 y x z w b))^2 ≤ farLevel n b := by
  have hN : (18:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0≤ min (n:ℝ) 20/21 := by positivity
  have q := min_le_left (n:ℝ) 20
  have r := min_le_right (n:ℝ) 20
  have H := (B _ _ _ _ _ hx hy (by linarith) (by linarith) tot).1
  have hδ : (min (n:ℝ) 20/21) ≤ min z (min w ((n:ℝ)/21)) := le_min (by linarith) (le_min (by linarith) (by linarith))
  exact H.trans (faceLevel_le hb hB hN (by simpa using pow_le_pow_left₀ p hδ 2))

theorem far_pair_upper {n : ℕ} {b x y z w : ℝ} (hn : 18≤n)
    (hb : 0<b) (hB : b<1) (B : FarFaceBounds b)
    (lb : 7/50≤b) (hx : (n:ℝ)/10≤x) (hy : 0≤y) (hz : 0≤z) (hw : 1≤w) (tot : x+y+z+w=n) :
    (spread (fiveQuotient x y 0 z w b))^2 ≤ farLevel n b := by
  have hN : (18:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0≤ min (n:ℝ) 20/21 := by positivity
  have q := min_le_left (n:ℝ) 20
  have r := min_le_right (n:ℝ) 20
  obtain ⟨_,margin,edge,large⟩ := B x y z w n (by linarith) hy hz (by linarith) tot
  have emin : (min (n:ℝ) 20/21)^2 ≤ (min w ((n:ℝ)/21))^2 :=
    pow_le_pow_left₀ p (le_min (by linarith) (by linarith)) 2
  rcases le_total ((n:ℝ)/21) z with zlarge | zsmall
  · have hδ : (min (n:ℝ) 20/21) ≤ min z (min w ((n:ℝ)/21)) := le_min (by linarith) (le_min (by linarith) (by linarith))
    exact margin.trans (faceLevel_le hb hB hN (by simpa using pow_le_pow_left₀ p hδ 2))
  rcases le_total w ((n:ℝ)/10) with wsmall | wlarge
  · exact (edge hx zsmall wsmall).trans (faceLevel_le hb hB hN emin)
  · exact (large hx zsmall wlarge).trans (capLevel_le hN lb hB)

end IntervalSpread.WordFlow
end
