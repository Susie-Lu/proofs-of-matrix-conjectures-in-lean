import IE25ThreeD.CountBase
/-! # Weighted window volume and boundary counts -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Real Finset
open scoped Classical
variable {h : ℝ} {p : Pt h}

/-- The finite sum of exp(−rn) from zero is at most 1 + 1/r for r positive. -/
lemma decaySum {r : ℝ} (hr : 0 < r) (N : ℕ) :
    (∑ n ∈ range N, exp (-r*n)) ≤ 1+1/r := by
  have h1 : (∑ n ∈ range N, exp (-r*n)) ≤ (1+1/r)*(1-exp (-r*N)) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ,mul_add,mul_one,exp_add]
      have h2 : (1+r)*exp (-r) ≤ 1 := by
        rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,add_comm]
        exact add_one_le_exp _
      have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-(r*n))).le
      apply (add_le_add_left ih _).trans
      field_simp
      linarith only [h3]
  exact h1.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le))

/-- The squared envelope is bounded by exp(1) times geometric decay in the depth index. -/
lemma env_by_key (s : Tiny h) (hs : h < 1/10000) (hw : window p) :
    env p^2 ≤ exp 1 * exp (-(h/(150*ell h))*depthIndex p) := by
  have he := s.ell_pos
  have h1 := (depthIndex_spec s.pos (window_depth s hs hw).1).2
  rw [env,sq,← exp_add,← exp_add,exp_le_exp]
  field_simp
  linarith only [h1,s.mesh_le_ell,he]

/-- Total squared envelope in the window is at most 180000 exp(1) times effective volume. -/
lemma env_sum (s : Tiny h) (hs : h < 1/10000) :
    (∑ p ∈ univ.filter (window (h:=h)), env p ^ 2) ≤ (180000*exp 1)*volW h := by
  let S := univ.filter (window (h:=h))
  let N := S.sup depthIndex + 1
  let r := h/(150*ell h)
  let f := fun k : (ℤ × ℤ) × ℕ => exp 1 * exp (-r*k.2)
  have he := s.ell_pos
  have hh := s.pos
  have hd := s.delta_pos
  have hw := s.width_pos
  have hr : 0 < r := by unfold r; positivity
  have h1 : S.image windowKey ⊆ outerIdx h ×ˢ range N := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨key_mem s (mem_filter.mp hp).2,
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=depthIndex) hp))⟩
  have hinj : Set.InjOn windowKey S := fun _ hp _ hq =>
    windowKey_inj s hs (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have h2 : (∑ p ∈ S, env p^2) ≤ ∑ k ∈ S.image windowKey, f k := by
    rw [sum_image hinj]
    exact sum_le_sum (fun _ hp => env_by_key s hs (mem_filter.mp hp).2)
  have h3 : (∑ k ∈ S.image windowKey, f k) ≤ ∑ k ∈ outerIdx h ×ˢ range N, f k :=
    sum_le_sum_of_subset_of_nonneg h1 (by intros; unfold f; positivity)
  apply (h2.trans h3).trans
  rw [sum_product]
  simp only [f]
  rw [sum_const,nsmul_eq_mul,← mul_sum]
  have h4 : (∑ n ∈ range N, exp (-r*n)) ≤ 151*ell h/h := by
    apply (decaySum hr N).trans
    unfold r
    field_simp
    linarith [s.mesh_le_ell]
  apply (mul_le_mul (outerIdx_card s) (mul_le_mul_of_nonneg_left h4 (exp_pos 1).le)
    (by positivity) (by positivity)).trans
  unfold volW
  field_simp
  norm_num

/-- The window has at most 50000 times δ times width divided by h² cut cells. -/
lemma cut_card (s : Tiny h) (hs : h < 1/10000) :
    countW (fun p : Pt h => window p ∧ ¬full p) ≤ 50000*δ h*width h/h^2 := by
  have hh := s.pos
  have hd := s.delta_pos
  have hw := s.width_pos
  have h1 : ∀ p : Pt h, window p → ¬full p → depthIndex p < 100 := by
    intro p hp hq
    have hc := window_depth s hs hp
    have h1 := (depthIndex_spec hh hc.1).2
    have h2 : max (depth p) 0 ≤ 18*h := max_le (hc.2 hq) (by positivity)
    have h3 : (depthIndex p:ℝ)*h < 100*h := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right h3 hh.le
  apply (window_card s hs _ 100 h1).trans
  norm_num
  field_simp
  norm_num

/-- The window strip count is bounded by 20000 times its volume scale divided by h³. -/
lemma strip_card (s : Tiny h) (hs : h < 1/10000) :
    countW (fun p : Pt h => window p ∧ depth p < strip h) ≤ 20000*δ h*width h*strip h/h^3 := by
  have hh := s.pos
  have hd := s.delta_pos
  have hw := s.width_pos
  have ht : h ≤ strip h := s.pow.symm.le.trans (s.pow_le (by decide))
  have ht' := hh.trans_le ht
  let N := ⌊34*strip h/h⌋₊+1
  have h1 : ∀ p : Pt h, window p → depth p < strip h → depthIndex p < N := by
    intro p hp hq
    have h1 := (depthIndex_spec hh (window_depth s hs hp).1).2
    have h2 : max (depth p) 0 ≤ strip h := max_le hq.le ht'.le
    exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hh).mpr (by linarith)))
  apply (window_card s hs _ N h1).trans
  have h2 : (N:ℝ) ≤ 35*strip h/h := by
    unfold N
    push_cast
    have h3 := Nat.floor_le (show 0 ≤ 34*strip h/h by positivity)
    rw [le_div_iff₀ hh] at h3 ⊢
    linarith
  apply (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 180*δ h*width h/h^2 by positivity)).trans
  field_simp
  norm_num

end NLA.Statements.IE25ThreeD
end
