import SP08Tail.Comparison
import SP08Tail.Generated.ShortAtlas

/-!
The short atlas, and the mixed-loss conclusion: the mass coverage `mass_checks_cap14`, the short charts,
and `mixed_max_loses` — the branch the top-level argument takes for `n ≥ 11`.
-/

-- module ShortMassCoverage
section
namespace IntervalSpread.Certificate.Short
noncomputable section
theorem cover00_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hz1 : z≤w) (hz2 : z≤1/14) :
    Represents lowRows ⟨x,y,p,z,w,z⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover00Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover00Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover00Tree cover00_check v ctx
  have eq : cover00Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,z⟩ := by
    simp only [cover00Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover01_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hw1 : w≤z) (hw2 : w≤1/14) :
    Represents lowRows ⟨x,y,p,z,w,w⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover01Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover01Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover01Tree cover01_check v ctx
  have eq : cover01Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,w⟩ := by
    simp only [cover01Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover02_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (_hz : 1/56≤z) (_hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hz1 : 1/14≤z) (hw1 : 1/14≤w) :
    Represents lowRows ⟨x,y,p,z,w,(1/14)⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover02Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover02Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover02Tree cover02_check v ctx
  have eq : cover02Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,(1/14)⟩ := by
    simp only [cover02Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem low_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) :
    Represents lowRows ⟨x,y,p,z,w,min z (min w (1/14))⟩ := by
  by_cases h1 : z ≤ min w (1/14)
  · rw [min_eq_left h1]
    exact cover00_rep hx hy hp hz hw mass (le_min_iff.mp h1).1 (le_min_iff.mp h1).2
  rw [min_eq_right (le_of_not_ge h1)]
  by_cases h2 : w≤1/14
  · rw [min_eq_left h2] at *
    exact cover01_rep hx hy hp hz hw mass (le_of_not_ge h1) h2
  · rw [min_eq_right (le_of_not_ge h2)] at *
    exact cover02_rep hx hy hp hz hw mass (le_of_not_ge h1) (le_of_not_ge h2)

theorem cover10_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hz1 : z≤w) (hz2 : z≤1/14) :
    Represents highRows ⟨x,y,p,z,w,z⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover10Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover10Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover10Tree cover10_check v ctx
  have eq : cover10Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,z⟩ := by
    simp only [cover10Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover11_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hw1 : w≤z) (hw2 : w≤1/14) :
    Represents highRows ⟨x,y,p,z,w,w⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover11Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover11Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover11Tree cover11_check v ctx
  have eq : cover11Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,w⟩ := by
    simp only [cover11Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover12_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (_hz : 1/56≤z) (_hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hz1 : 1/14≤z) (hw1 : 1/14≤w) :
    Represents highRows ⟨x,y,p,z,w,(1/14)⟩ := by
  let v : Fin 5 → ℝ := ![x/14,p/14,z/14,w/14,1/14]
  have ctx : ∀ f∈cover12Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover12Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover12Tree cover12_check v ctx
  have eq : cover12Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,(1/14)⟩ := by
    simp only [cover12Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem high_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) :
    Represents highRows ⟨x,y,p,z,w,min z (min w (1/14))⟩ := by
  by_cases h1 : z ≤ min w (1/14)
  · rw [min_eq_left h1]
    exact cover10_rep hx hy hp hz hw mass (le_min_iff.mp h1).1 (le_min_iff.mp h1).2
  rw [min_eq_right (le_of_not_ge h1)]
  by_cases h2 : w≤1/14
  · rw [min_eq_left h2] at *
    exact cover11_rep hx hy hp hz hw mass (le_of_not_ge h1) h2
  · rw [min_eq_right (le_of_not_ge h2)] at *
    exact cover12_rep hx hy hp hz hw mass (le_of_not_ge h1) (le_of_not_ge h2)

end
end IntervalSpread.Certificate.Short
end

-- module ShortFullCharts
section
namespace IntervalSpread.Certificate.Short
noncomputable section

private theorem signs_of_representation {rows : Array (MassData ChartRow)} {m : MassData ℝ}
    (rep : Represents rows m) (hi : Bool) (j : Fin 4)
    (signs : ∀ (i : Fin rows.size) (v : Fin 4 → ℝ), (∀ k, 0 ≤ v k) →
      0 ≤ shifted Nat.cast (shortData Nat.cast ((rows[i.val]'i.isLt).map (ChartRow.atPoint v)) hi) j) :
    0 ≤ shifted Nat.cast (shortData Nat.cast m hi) j := by
  obtain ⟨i,s,hs,eq⟩ := rep
  rw [←eq]
  exact near_chart_closed hs hi j (signs i)

theorem mass_checks_cap14 {x y p z w d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 1/56 ≤ z) (hw : 1/56 ≤ w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/14))) (hi : Bool) (j : Fin 4) :
    0 ≤ shifted Nat.cast (shortData Nat.cast (scaledData 1 x y p z w d) hi) j := by
  subst d
  simp only [scaledData,one_mul]
  cases hi
  · apply signs_of_representation (low_rep hx hy hp hz hw mass) false j
    intro i v hv
    exact pass_sound false _ (low_chart_checks i) j v hv
  · exact signs_of_representation (high_rep hx hy hp hz hw mass) true j
      (fun i => pass_sound true _ (high_chart_checks i) j)

end
end IntervalSpread.Certificate.Short
end

-- module ShortQuotient
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix SP08
noncomputable section

/-- Coverage and coefficient verification for the rational simplices in the mass domain. -/
theorem short_mass_chart_checks {x y p z w d : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/14))) (hi : Bool) :
    ∃ m : ℝ, 0 < m ∧ ∀ j, 0 ≤ Certificate.shifted Nat.cast
      (Certificate.Short.shortData Nat.cast (Certificate.scaledData m x y p z w d) hi) j := by
  exact ⟨1, zero_lt_one, Certificate.Short.mass_checks_cap14 hx hy hp hz hw mass hd hi⟩

/-- Positivity certificate for the shifted monic quartic on the closed mass simplex. -/
theorem short_shifted_positive {x y p z w d t : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1/56≤z) (hw : 1/56≤w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/14))) (ht : t=0 ∨ t=7/50)
    (u : ℝ) (hu : 0<u) :
    0 < Five.endpointQuartic (shortThreshold x p z w d t+u) x y p z w t := by
  rcases ht with rfl | rfl
  · obtain ⟨m,hm,h⟩ := short_mass_chart_checks hx hy hp hz hw mass hd false
    exact Certificate.Short.normalized_chart_positive mass hm false u hu h
  · obtain ⟨m,hm,h⟩ := short_mass_chart_checks hx hy hp hz hw mass hd true
    exact Certificate.Short.normalized_chart_positive mass hm true u hu h

theorem short_upper_small {x y p z w b d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz1 : 1/56 ≤ z) (hw1 : 1/56 ≤ w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/14)))
    (hb : 0<b) (hbd : b≤7/50) :
    spread (fiveQuotient x y p z w b) ≤ 1+b/8+3*b^2/128-501/1000*b*d^2 := by
  have hz : 0 ≤ z := by linarith only [hz1]
  have hw : 0 ≤ w := by linarith only [hw1]
  have hd0 : 0≤d := hd ▸ le_min hz (le_min hw (by norm_num))
  have hd1 : d≤1/14 := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
  exact spread_of_quartic_band (γ:=111732/100000) hx hy hp hz hw mass hd0
    hd1 hb hbd le_rfl le_rfl (by norm_num)
    (fun _ ht => short_shifted_positive hx hy hp hz1 hw1 mass hd ht)

end
end IntervalSpread
end

-- module MixedLoss
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix
theorem small_fixed_block {n k : ℕ} {b : ℝ} (lo : 11 ≤ n) (hi : n ≤ 13)
    (hb : 0 < b) (hB : b < 7/50) (hk : IsBestSize n k (1-b)) :
    (n:ℝ)*(1+b/8+3*b^2/128-501/1000*b*(1/14)^2) < Real.sqrt (candSq n k (1-b)) := by
  let t : ℝ := 1/8 + 3*b/128 - 501/196000
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : t ≤ 13/100 := by dsimp [t]; linarith
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) hb.le
  have h5 := hk.2 3 (by omega)
  apply Real.lt_sqrt_of_sq_lt
  refine lt_of_lt_of_le ?_ h5
  have id : 1+b/8+3*b^2/128-501/1000*b*(1/14)^2 = 1+b*t := by dsimp [t]; ring
  rw [id]
  have he : candSq n 3 (1-b) - ((n:ℝ)*(1+b*t))^2 =
      b*(6*(n:ℝ)-36+9*b-(n:ℝ)^2*(2*t+b*t^2)) := by
    unfold candSq
    push_cast
    ring
  apply sub_pos.mp
  rw [he]
  apply mul_pos hb
  have ht' : t = 1/8 + 3*b/128 - 501/196000 := rfl
  interval_cases n <;> norm_num <;> linarith only [ht',hsq,hb,hB]

/-- Use the same distance from the boundary in the real comparison and
the integer benchmark. Below order 14 we compare directly to size three. -/
theorem capped_benchmark {n k : ℕ} {b : ℝ} (hn : 11 ≤ n) (hb : 0<b)
    (hB : b<7/50) (hk : IsBestSize n k (1-b)) :
    (n:ℝ)*(1+b/8+3*b^2/128-501/1000*b*(1/max (n:ℝ) 14)^2) <
      Real.sqrt (candSq n k (1-b)) := by
  by_cases large : 14 ≤ n
  · rw [max_eq_left (show (14:ℝ) ≤ n by exact_mod_cast large)]
    have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    exact five_rounding_strict (by omega) hb (by linarith) hk (d:=1/(n:ℝ))
      (by field_simp; norm_num) le_rfl
  · rw [max_eq_right (show (n:ℝ) ≤ 14 by exact_mod_cast (show n ≤ 14 by omega))]
    exact small_fixed_block hn (by omega) hb hB hk

/-- The order determines which atlas supplies the estimate. Both yield
a penalty at least 501 b / (1000 max(n,14)²). -/
theorem capped_five_upper {n : ℕ} {x y p z w b : ℝ}
    (hn : 11 ≤ n) (hb : 0<b) (hB : b<7/50) (hnear : (n:ℝ)^2*b ≤ 441)
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 1≤(n:ℝ)*z) (hw : 1≤(n:ℝ)*w)
    (total : x+y+p+z+w=1) :
    spread (fiveQuotient x y p z w b) ≤
      1+b/8+3*b^2/128-501/1000*b*(1/max (n:ℝ) 14)^2 := by
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zl : 1/(n:ℝ) ≤ z := (div_le_iff₀ hnpos).2 (by linarith)
  have wl : 1/(n:ℝ) ≤ w := (div_le_iff₀ hnpos).2 (by linarith)
  let cap : ℝ := if 57 ≤ n then 1/57 else 1/14
  let d := min z (min w cap)
  have hnle := one_div_le_one_div_of_le hnpos (le_max_left (n:ℝ) 14)
  have hcap : 1/max (n:ℝ) 14 ≤ cap := by
    dsimp [cap]
    split
    · next h =>
        exact one_div_le_one_div_of_le (by norm_num)
          (le_trans (show (57:ℝ) ≤ n by exact_mod_cast h) (le_max_left _ _))
    · exact one_div_le_one_div_of_le (by norm_num) (le_max_right _ _)
  have hd : 1/max (n:ℝ) 14 ≤ d :=
    le_min (hnle.trans zl) (le_min (hnle.trans wl) hcap)
  have dsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/max (n:ℝ) 14) hd 2
  suffices spread (fiveQuotient x y p z w b) ≤
      1+b/8+3*b^2/128-501/1000*b*d^2 from
    this.trans (by nlinarith only [mul_le_mul_of_nonneg_left dsq hb.le])
  by_cases large : 57 ≤ n
  · have hn' : (57:ℝ) ≤ n := by exact_mod_cast large
    have hb' : b ≤ 441*(1/(n:ℝ))^2 := by
      rw [div_pow,one_pow,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hnpos)]
      nlinarith only [hnear]
    have eq : d = min z (min w (1/57)) := by simp only [d,cap,ite_eq_left large]
    have dl : 1/(n:ℝ) ≤ d := by rwa [max_eq_left (show (14:ℝ) ≤ n by linarith)] at hd
    have ds := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(n:ℝ)) dl 2
    exact five_upper_small hx hy hp ((by positivity : 0 ≤ 1/(n:ℝ)).trans zl)
      ((by positivity : 0 ≤ 1/(n:ℝ)).trans wl) total eq hb (hb'.trans (by linarith))
  · have hn56 : (n:ℝ) ≤ 56 := by exact_mod_cast (show n ≤ 56 by omega)
    have h56 := one_div_le_one_div_of_le hnpos hn56
    exact short_upper_small hx hy hp (h56.trans zl) (h56.trans wl) total
      (by simp only [d,cap,ite_eq_right large]) hb hB.le

/-- The far regime itself forces order at least 57. -/
theorem mixed_max_loses {n k : ℕ} {b : ℝ} (hn : 11 ≤ n) (hb : 0<b) (hB : b<7/50)
    (hk : IsBestSize n k (1-b)) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval (1-b) A)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (mixed : ¬ NoMixed (1-b) A) : spread A < Real.sqrt (candSq n k (1-b)) := by
  by_cases far : 441 ≤ (n:ℝ)^2*b
  · have big : 57 ≤ n := by
      by_contra bad
      have h : (n:ℝ) ≤ 56 := by exact_mod_cast (show n ≤ 56 by omega)
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) h 2
      nlinarith only [mul_le_mul_of_nonneg_right hsq hb.le,far,hB]
    exact far_mixed_loses big hb hB far hk ha ends word hm mixed
  refine lt_of_le_of_lt ?_ (capped_benchmark hn hb hB hk)
  apply mixed_word_five_upper (by omega) hb hB ha ends word hm mixed
  intro x y p z w hx hy hp hz hw total
  exact mul_le_mul_of_nonneg_left
    (capped_five_upper hn hb hB (le_of_not_ge far) hx hy hp hz hw total) (Nat.cast_nonneg n)

end IntervalSpread
end
