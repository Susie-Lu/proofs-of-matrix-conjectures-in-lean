import SP08Tail.Generated.NearCover

/-!
The long atlas, assembled: the mass coverage `mass_checks_cap57`, the full charts, and the five-quotient
bounds.
-/

-- module MassCoverage
section
namespace IntervalSpread.Certificate
noncomputable section
theorem cover00_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hz1 : z≤w) (hz2 : z≤1/57) :
    Represents lowRows ⟨x,y,p,z,w,z⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover00Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover00Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover00Tree cover00_check v ctx
  have eq : cover00Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,z⟩ := by
    simp only [cover00Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover01_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hw1 : w≤z) (hw2 : w≤1/57) :
    Represents lowRows ⟨x,y,p,z,w,w⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover01Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover01Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover01Tree cover01_check v ctx
  have eq : cover01Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,w⟩ := by
    simp only [cover01Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover02_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (_hz : 0≤z) (_hw : 0≤w)
    (mass : x+y+p+z+w=1) (hz1 : 1/57≤z) (hw1 : 1/57≤w) :
    Represents lowRows ⟨x,y,p,z,w,(1/57)⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover02Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover02Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover02Tree cover02_check v ctx
  have eq : cover02Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,(1/57)⟩ := by
    simp only [cover02Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem low_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) :
    Represents lowRows ⟨x,y,p,z,w,min z (min w (1/57))⟩ := by
  by_cases h1 : z ≤ min w (1/57)
  · rw [min_eq_left h1]
    exact cover00_rep hx hy hp hz hw mass (le_min_iff.mp h1).1 (le_min_iff.mp h1).2
  rw [min_eq_right (le_of_not_ge h1)]
  by_cases h2 : w≤1/57
  · rw [min_eq_left h2] at *
    exact cover01_rep hx hy hp hz hw mass (le_of_not_ge h1) h2
  · rw [min_eq_right (le_of_not_ge h2)] at *
    exact cover02_rep hx hy hp hz hw mass (le_of_not_ge h1) (le_of_not_ge h2)

theorem cover10_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hz1 : z≤w) (hz2 : z≤1/57) :
    Represents highRows ⟨x,y,p,z,w,z⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover10Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover10Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover10Tree cover10_check v ctx
  have eq : cover10Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,z⟩ := by
    simp only [cover10Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover11_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hw1 : w≤z) (hw2 : w≤1/57) :
    Represents highRows ⟨x,y,p,z,w,w⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover11Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover11Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover11Tree cover11_check v ctx
  have eq : cover11Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,w⟩ := by
    simp only [cover11Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem cover12_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (_hz : 0≤z) (_hw : 0≤w)
    (mass : x+y+p+z+w=1) (hz1 : 1/57≤z) (hw1 : 1/57≤w) :
    Represents highRows ⟨x,y,p,z,w,(1/57)⟩ := by
  let v : Fin 5 → ℝ := ![x/57,p/57,z/57,w/57,1/57]
  have ctx : ∀ f∈cover12Ctx,0≤f.eval v := by
    intro f hf
    simp only [cover12Ctx,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Form.eval,v] <;> linarith
  have rep := CoverTree.sound cover12Tree cover12_check v ctx
  have eq : cover12Target.map (fun f => f.eval v/1000)=⟨x,y,p,z,w,(1/57)⟩ := by
    simp only [cover12Target,MassData.map]; congr 1 <;> norm_num [Form.eval,v] <;> linarith
  rwa [eq] at rep

theorem high_rep {x y p z w : ℝ} (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) :
    Represents highRows ⟨x,y,p,z,w,min z (min w (1/57))⟩ := by
  by_cases h1 : z ≤ min w (1/57)
  · rw [min_eq_left h1]
    exact cover10_rep hx hy hp hz hw mass (le_min_iff.mp h1).1 (le_min_iff.mp h1).2
  rw [min_eq_right (le_of_not_ge h1)]
  by_cases h2 : w≤1/57
  · rw [min_eq_left h2] at *
    exact cover11_rep hx hy hp hz hw mass (le_of_not_ge h1) h2
  · rw [min_eq_right (le_of_not_ge h2)] at *
    exact cover12_rep hx hy hp hz hw mass (le_of_not_ge h1) (le_of_not_ge h2)

end
end IntervalSpread.Certificate
end

-- module FullCharts
section
namespace IntervalSpread.Certificate
noncomputable section

private theorem signs_of_representation {rows : Array (MassData ChartRow)} {m : MassData ℝ}
    (rep : Represents rows m) (hi : Bool) (j : Fin 4)
    (signs : ∀ (i : Fin rows.size) (v : Fin 4 → ℝ), (∀ k, 0 ≤ v k) →
      0 ≤ shifted Nat.cast (chartData Nat.cast ((rows[i.val]'i.isLt).map (ChartRow.atPoint v)) hi) j) :
    0 ≤ shifted Nat.cast (chartData Nat.cast m hi) j := by
  obtain ⟨i,s,hs,eq⟩ := rep
  rw [←eq]
  exact near_chart_closed hs hi j (signs i)

theorem mass_checks_cap57 {x y p z w d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/57))) (hi : Bool) (j : Fin 4) :
    0 ≤ shifted Nat.cast (chartData Nat.cast (scaledData 1 x y p z w d) hi) j := by
  subst d
  simp only [scaledData,one_mul]
  cases hi
  · apply signs_of_representation (low_rep hx hy hp hz hw mass) false j
    intro i v hv
    exact nearLowPass_sound _ (low_chart_checks i) j v hv
  · exact signs_of_representation (high_rep hx hy hp hz hw mass) true j
      (fun i => high_chart_nonneg i j)

end
end IntervalSpread.Certificate
end

-- module FiveQuotient
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix SP08
noncomputable section

/-- Coverage and coefficient verification for the rational simplices in the mass domain. -/
theorem five_mass_chart_checks {x y p z w d : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/57))) (hi : Bool) :
    ∃ m : ℝ, 0 < m ∧ ∀ j, 0 ≤ Certificate.shifted Nat.cast
      (Certificate.chartData Nat.cast (Certificate.scaledData m x y p z w d) hi) j := by
  exact ⟨1, zero_lt_one, Certificate.mass_checks_cap57 hx hy hp hz hw mass hd hi⟩

/-- Positivity certificate for the shifted monic quartic on the closed mass simplex. -/
theorem five_shifted_positive {x y p z w d t : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/57))) (ht : t=0 ∨ t=441*d^2)
    (u : ℝ) (hu : 0<u) :
    0 < Five.endpointQuartic (fiveTestThreshold x p z w d t+u) x y p z w t := by
  rcases ht with rfl | rfl
  · obtain ⟨m,hm,h⟩ := five_mass_chart_checks hx hy hp hz hw mass hd false
    exact Certificate.normalized_chart_positive mass hm false u hu h
  · obtain ⟨m,hm,h⟩ := five_mass_chart_checks hx hy hp hz hw mass hd true
    exact Certificate.normalized_chart_positive mass hm true u hu h

theorem five_upper_small {x y p z w b d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+p+z+w=1) (hd : d=min z (min w (1/57)))
    (hb : 0<b) (hbd : b≤441*d^2) :
    spread (fiveQuotient x y p z w b) ≤ 1+b/8+3*b^2/128-501/1000*b*d^2 := by
  have hd0 : 0≤d := hd ▸ le_min hz (le_min hw (by norm_num))
  have hd1 : d≤1/57 := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
  have ds := pow_le_pow_left₀ hd0 hd1 2
  exact spread_of_quartic_band (γ:=112182/100000) hx hy hp hz hw mass hd0
    (by linarith) hb hbd (by linarith only [ds]) (by norm_num) (by norm_num)
    (fun _ ht => five_shifted_positive hx hy hp hz hw mass hd ht)

end
end IntervalSpread
end
