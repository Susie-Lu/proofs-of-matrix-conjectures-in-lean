import TailFiveBlocks
import NegHalf.Proof

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
open IntervalSpreadNeg (SideForm side_of_spectrum scalar_size MomentScalars moment_box benchmark perron_upper)
open SP08Neg (boxMatrix box_hermitian box_mulVec defect box_zero_spread_le)

/-! # The moment estimate for the lower interval, `0 < a ≤ 11/20`, orders `n ≥ 18`

The moment machinery is shared with the negative proof (`NegHalf/Proof`): the complement measure, the kernel moment,
`scalar_moment` and `moment_box`. This file keeps what is specific to `a > 0`: the clique corollary `moment_clique` (the last conjunct of `scalar_size`), and `sized_budget`, which
instantiates `moment_box` with the middle's budgets (`t = fr`, `u = γr`, `α = 2`). -/

/-! ## Clique corollary -/
section
namespace IntervalSpread
noncomputable section

/-- **The clique corollary** of the moment box, for `a > 0`: with the middle's budgets, the mass `m = λ_max(H)/n`
of the moment data is below `7/20` when `r/n ≤ 1/19` and `9/20 ≤ b ≤ 7/10` (the last conjunct of `scalar_size`). -/
theorem moment_clique {n : ℕ} {b M m η f γ r : ℝ} (hn : 0 < n)
    (hη : 0 ≤ η) (hf : 0 ≤ f) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hα2 : (2-b)*(3-b) ≤ η^2) (hη2 : η<2) (hηbound : 8*(2-b) ≤ η^2*(4-b))
    (hf2 : (3-b)*(4-b) ≤ 16*f^2) (hγ2 : f^2 ≤ (1-η^2/4)*γ^2)
    (hb : 0 < b) (hb₂ : b ≤ 2) (hM : (4-b)*M = 1)
    (data : MomentScalars n b M m ((4-b)*r^2/4)) :
    r/n≤1/19 → 9/20≤b → b≤7/10 → f≤19/25 → (11/20≤b → f≤73/100) → (13/20≤b → f≤71/100) → m<7/20 := by
  obtain ⟨c,d,ρ,z,R,G,ε,hm,hε,gap,hd,hr0,hcd,hR,hG,hid⟩ := data
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := r/(n:ℝ)
  have e0 : 0 < e := div_pos hr hn'
  have hε' : ε ≤ b*(4-b)*e^2/16 := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn')).mp
    have hcancel : b*(4-b)*e^2/16*(n:ℝ)^2 = b*(4-b)*r^2/16 := by dsimp [e]; field_simp
    rw [hcancel]; linarith only [gap]
  have h3 : 0 ≤ 3-b := by linarith
  have Fbound : b*(3-b)*ε ≤ b^2*(3-b)*(4-b)*e^2/16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hε' (mul_nonneg hb.le h3)]
  have fa : b*(3-b)*ε ≤ (f*b*e)^2 := by
    nlinarith only [Fbound,mul_le_mul_of_nonneg_right hf2 (mul_nonneg (sq_nonneg b) (sq_nonneg e))]
  have fu : b*(3-b)*ε ≤ (1-η^2/4)*(γ*b*e)^2 := by
    nlinarith only [fa,mul_le_mul_of_nonneg_right hγ2 (mul_nonneg (sq_nonneg b) (sq_nonneg e))]
  exact (scalar_size hη hf hγ hα2 hη2 hηbound fa fu hb hb₂ hM e0 hε hd hm hr0 hcd hR hG hid).2.2.2

end
end IntervalSpread
end

/-! ## Sized Budget -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem sized_budget {n k : ℕ} {a M η f γ r : ℝ}
    (hl : 0 < a) (hmid : a ≤ 43/50) (hPM : a ≤ (Real.sqrt 17-3)/2)
    (hn : 18 ≤ n) (pub : PublishedInputs) (hk : IsBestSize n k a)
    (hm : (3+a)*M=1)
    (hη : 0 ≤ η) (hη' : η<2) (hf : 0<f) (hγ : 0≤γ) (hr : 0<r) (hr' : r≤1)
    (hL : (1+a)*(2+a) ≤ η^2) (hQ : 8*(1+a) ≤ η^2*(3+a))
    (hf2 : (2+a)*(3+a) ≤ 16*f^2) (hγ2 : f^2 ≤ (1-η^2/4)*γ^2)
    (rounding : |(k:ℝ)-M*n| ≤ r/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    0<spread A ∧ (∀ i j, A i j=a ∨ A i j=1) ∧ SideForm A 1 ((1-a)*(f*r)) ∧
    SideForm A (-1) ((1-a)*(γ*r)) ∧ |A.trace-(1-(1-a)*M)*(n:ℝ)| ≤ (1-a)*r*(f*Real.sqrt n+3*γ) ∧
    (r/n≤1/19 → 3/10≤a → a≤11/20 → f≤19/25 → (11/20≤1-a → f≤73/100) → (13/20≤1-a → f≤71/100) → ∀ Q : Finset (Fin n),
      (∀ i∈Q, ∀ j∈Q, A i j=a) → (Q.card:ℝ)<7/20*n) := by
  have hu : a<1 := by linarith
  classical
  let b := 1-a

  have hb' : b ≤ 2 := by dsimp [b]; linarith
  have hbpos : 0 < b := by dsimp [b]; linarith
  have hd : 0 < 3+a := by linarith
  have hMa : (3+a)*M=1 := by assumption
  have hMb : (4-b)*M=1 := by dsimp [b]; linarith only [hMa]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hkl,hku⟩ := best_interior (by linarith) hu hn2 hk
  have hc := hmax _ (cand_mem (by linarith : a ≤ 1) n k)
  rw [candidate_value (by linarith) hkl hku] at hc
  obtain ⟨hlo,hstrict⟩ := benchmark (by linarith) hu hn2 hk hMa
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  rw [Real.sq_sqrt ((sq_nonneg _).trans hstrict.le)] at hsq
  have hbig : (n:ℝ) < spread A := by
    have hnn := (Real.sqrt_nonneg _).trans hc
    nlinarith only [hstrict,hsq,hnn,Nat.cast_nonneg (α := ℝ) n]
  have hend := pub.2 a hl hmid n hn2 A ha hmax
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j => (1-A i j)/b
  have hH : H.IsHermitian := by
    ext i j; have he := congrFun (congrFun ha.1 i) j
    change star ((1-A j i)/b) = (1-A i j)/b
    rw [star_trivial,show A j i=A i j from he]
  have hbin (i j) : H i j=0 ∨ H i j=1 := by
    rcases hend i j with h|h
    · right; simp [H,h,b,show 1-a ≠ 0 by linarith]
    · left; simp [H,h]
  have hbox : boxMatrix b H = A := by ext i j; dsimp [boxMatrix,H]; field_simp; ring
  have hdef : defect H=0 := by
    have he (i j) : (H i j)^2=H i j := by rcases hbin i j with h|h <;> simp [h]
    simp [defect,he]
  have id : candSq n k a=4*M*(n:ℝ)^2-b*(4-b)*((k:ℝ)-M*n)^2 := by
    unfold candSq; dsimp [b]; linear_combination ((1-a)*M*(n:ℝ)^2-2*(1-a)*(n:ℝ)*k-(n:ℝ)^2)*hMa
  have rr := pow_le_pow_left₀ (abs_nonneg _) rounding 2
  rw [sq_abs] at rr
  have hlow : 4*M*(n:ℝ)^2-b*(4-b)*r^2/4 ≤ (spread (boxMatrix b H))^2 := by
    rw [hbox]; nlinarith only [id,hsq,mul_le_mul_of_nonneg_left rr (mul_nonneg hbpos.le (by linarith : 0≤4-b))]
  have hL' : (2-b)*(3-b) ≤ η^2 := by dsimp [b]; convert hL using 1 <;> ring
  have hQ' : 8*(2-b) ≤ η^2*(4-b) := by dsimp [b]; convert hQ using 1 <;> ring
  have hf2' : (3-b)*(4-b) ≤ 16*f^2 := by dsimp [b]; convert hf2 using 1 <;> ring
  have hn0 : 0 < n := by omega
  have h0 : H ≠ 0 := by
    intro he
    have hh := box_zero_spread_le hn0 b
    rw [← he, hbox] at hh
    exact (not_le_of_gt hbig) hh
  have hr2 := sq_nonneg r
  have hbudget_t : (3-b)*((4-b)*r^2/4) ≤ 4*(f*r)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hf2' hr2]
  have hbudget_u : (3-b)*((4-b)*r^2/4) ≤ 4*(1-η^2/4)*(γ*r)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hf2' hr2, mul_le_mul_of_nonneg_right hγ2 hr2]
  obtain ⟨pos,neg,-,-,ht,data⟩ := moment_box (η := η) (α := 2) (t := f*r) (u := γ*r)
    (D := (4-b)*r^2/4) hn2 hbpos hb' hMb hη hη'
    (by nlinarith only [hL', mul_nonneg (show (0:ℝ) ≤ 2-b by linarith) (show (0:ℝ) ≤ 1-b by dsimp [b]; linarith)])
    hL'
    (Or.inr hQ') (by norm_num) (Or.inr le_rfl) (by positivity) (by positivity) hbudget_t hbudget_u hH
    (fun i j => by rcases hbin i j with h|h <;> rw [h] <;> norm_num)
    (fun i j => by rcases hbin i j with h|h <;> rw [h] <;> norm_num)
    hdef.le h0 (hbox.symm ▸ (Nat.cast_nonneg (α:=ℝ) n).trans_lt hbig) (Or.inl (by omega))
    (by convert hlow using 2; ring) (hbox ▸ perron_upper (by linarith) hPM hMa hn2 pub.1 ha)
  have bound := moment_clique hn0 hη hf.le hγ hr hL' hη' hQ' hf2' hγ2 hbpos hb' hMb data
  rw [hbox] at pos neg ht
  refine ⟨(Nat.cast_nonneg (α:=ℝ) n).trans_lt hbig,hend,?_,?_,?_,?_⟩
  · convert pos using 1 <;> dsimp [b] <;> ring
  · convert neg using 1 <;> dsimp [b] <;> ring
  · convert ht using 1; dsimp [b]; ring

  · intro er al au fu fv fw Q clique
    have npos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have lim := (div_lt_iff₀ npos).mp (bound er (by dsimp [b];linarith) (by dsimp [b];linarith) fu fv fw)
    rcases Q.eq_empty_or_nonempty with empty|ne
    · rw [empty,Finset.card_empty,Nat.cast_zero]; positivity
    have qp : 0<(Q.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
    let v := fun i => if i∈Q then (1:ℝ) else 0
    have sel (x : Fin n → ℝ) : v ⬝ᵥ x = ∑ i∈Q,x i := by
      simp [dotProduct,v,ite_mul,←Finset.sum_filter]
    have val (i) (hi : i∈Q) : (H *ᵥ v) i = Q.card := by
      change H i ⬝ᵥ v = _
      rw [dotProduct_comm,sel]
      have hq (j) (hj : j∈Q) : H i j = 1 := by
        dsimp [H]; rw [clique i hi j hj]; exact div_self hbpos.ne'
      rw [Finset.sum_congr rfl hq];simp
    have h := (rayleigh_bounds hH v).2
    rw [quadratic,normSq,sel,sel,Finset.sum_congr rfl val] at h
    have vv (j) (hj : j∈Q) : v j=1 := if_pos hj
    rw [Finset.sum_congr rfl vv] at h
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact ((mul_le_mul_iff_of_pos_right qp).mp h).trans_lt lim
end
end IntervalSpread
end

/-! ## Sized Anchors -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem side_increase {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {σ β β' : ℝ}
    (h : SideForm A σ β) (le : β ≤ β') : SideForm A σ β' := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun x hx => (hf x hx).trans (mul_le_mul_of_nonneg_right le ?_)⟩
  rw [normSq_eq]; positivity

theorem diag_count_error {n : ℕ} {a M γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : a<1) (ep : ∀ i j, A i j=a ∨ A i j=1)
    (htr : |A.trace-(1-(1-a)*M)*(n:ℝ)| ≤ (1-a)*γ)
    (P : Finset (Fin n)) (mem : ∀ i, i∈P ↔ A i i=1) :
    |(P.card:ℝ)-(1-M)*n| ≤ γ := by
  have tr : A.trace=a*n+(1-a)*P.card := by
    have eq (i) : A i i=a+(1-a)*(if i∈P then (1:ℝ) else 0) := by
      by_cases h : i∈P
      · rw [(mem i).mp h,if_pos h]; ring
      · rw [(ep i i).resolve_right (fun he => h ((mem i).2 he)),if_neg h]; ring
    simp only [Matrix.trace,Matrix.diag,eq,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]; simp;ring
  apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr hu)).mp
  rw [← abs_of_pos (sub_pos.mpr hu),← abs_mul,abs_of_pos (sub_pos.mpr hu)]
  rw [tr] at htr; convert htr using 1 <;> first | ring | congr 1 <;> ring

end
end IntervalSpread
end
