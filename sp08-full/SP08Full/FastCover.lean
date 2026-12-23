import FastSpectral

open RightSpread.WordFlow

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
/-! # Covering a rational endpoint by intervals for the top eigenvalue -/
section
namespace IntervalSpread.WordFlow.Fast
open Matrix NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1200000

def Family {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) :=
  EntryInterval (1-b) M ∧ ∃ l m : ℕ, ∃ E : (Fin l ⊕ Fin m) ≃ Fin n, ∃ X : Fin l → Bool,
    ∃ Y : Fin m → Bool, M.submatrix E E = pairedMatrix X Y (fun _ => 1) (fun _ => 1) b ∧
      (HasYX X ∨ HasYX Y)

def Cap (n : ℕ) (b T : ℝ) := ∀ M : Matrix (Fin n) (Fin n) ℝ, Family M b → spread M ≤ T

def Past (n W B T L : ℕ) := ∀ M : Matrix (Fin n) (Fin n) ℝ, Family M ((B:ℝ)/W) →
    sSup (spectrum ℝ M) ≤ (L:ℝ)/W → spread M ≤ (T:ℝ)/W

variable {n W B T L H : ℕ}

theorem first_clock (ok : 0<n ∧ 0<B ∧ B≤W ∧ 2*L+B*n≤2*T) : Past n W B T L := by
  obtain ⟨hn,hb,hbw,h⟩ := ok
  have hw : 0<W := by omega
  intro M f lo
  have b : (B:ℝ)/W ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hbw)
  have l := (spectral_box hn (by positivity) b f.1).2
  have u : 2*((L:ℝ)/W)+(B:ℝ)/W*n≤2*((T:ℝ)/W) := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,←add_div,←mul_div_assoc,
        div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<W)]
    exact_mod_cast h
  unfold spread
  linarith only [l,u,lo]

theorem extend_clock (A C : ℕ) (prev : Past n W B T L)
    (ok : 0<n ∧ 0<W ∧ 0<B ∧ A%2=1 ∧ C%2=1 ∧ B%2=0 ∧ B*n<2*A ∧ A≤L ∧ H+C≤T)
    (h : trial n W B A C = true) : Past n W B T H := by
  obtain ⟨hn,hw,hb,a,c,b,big,low,high⟩ := ok
  intro M f upper
  by_cases l : sSup (spectrum ℝ M) ≤ (L:ℝ)/W
  · exact prev M f l
  obtain ⟨mem,i,j,E,X,Y,enc,mix⟩ := f
  have z := clock_sound E X Y hw hn mem.1 enc mix ⟨a,c,b,hb⟩ big h
  have u : (H:ℝ)/W+(C:ℝ)/W ≤ (T:ℝ)/W := by
    rw [←add_div,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<W)]
    exact_mod_cast high
  rcases z with z|z
  · exact (l (z.trans (div_le_div_of_nonneg_right (by exact_mod_cast low) (by positivity)))).elim
  · unfold spread
    linarith only [z,u,upper]

theorem finish_clock (prev : Past n W B T L) (ok : 0<n ∧ 0<B ∧ B≤W ∧ n*W ≤ L)
    {b t : ℝ} (e : (B:ℝ)/W=b) (g : (T:ℝ)/W=t) : Cap n b t := by
  subst b t
  obtain ⟨hn,hb,hbw,h⟩ := ok
  have hw : 0<W := by omega
  intro M f
  apply prev M f
  have b : (B:ℝ)/W ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hbw)
  apply (spectral_box hn (by positivity) b f.1).1.trans
  rw [le_div_iff₀ (by positivity : (0:ℝ)<W)]
  exact_mod_cast h
end
end IntervalSpread.WordFlow.Fast
end
