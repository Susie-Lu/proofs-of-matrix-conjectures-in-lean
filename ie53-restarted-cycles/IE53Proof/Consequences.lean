import IE53Proof.Projection

/-!
# Consequences: the support size and the single λ for three and four components

The polynomial `(1 − x)²(1 − αx)(1 − βx) − λ` vanishes on `S`, is nonzero, and has degree at most four (its value at
`1` is `−λ`). So `S` has at most four elements and `1 ∉ S` (`support_bound`). With four components, `S` is the whole
set of roots, and Vieta's formulas give `FourCondition` (`four_roots_formula`). With three components, the three
conditions are linear in `α + β`, `αβ`, and `λ`; Cramer's rule gives `λ·Q(S) = Π(1 − a)²` with
`Q(S) = (1 − e₁ + e₂)² − (e₁ − 2)e₃`, and since `1 ∉ S` this gives `ThreeCondition` (`three_algebra`).
-/

set_option autoImplicit false

namespace NLA.Statements.IE53

open Polynomial

/-- The polynomial `(1 − x)²(1 − αx)(1 − βx) − λ`, written out by coefficients so that Vieta's formulas apply. -/
noncomputable def cyclePoly (α β lam : ℝ) : ℝ[X] :=
  C (1-lam) * X^0 + C (-(2+α+β)) * X^1 + C (1+2*(α+β)+α*β) * X^2 +
    C (-(α+β+2*α*β)) * X^3 + C (α*β) * X^4

/-- `cyclePoly α β λ` evaluates to `(1 − x)²(1 − αx)(1 − βx) − λ`. -/
lemma cyclePoly_eval (α β lam x : ℝ) :
    (cyclePoly α β lam).eval x = (1-x)^2 * (1-α*x) * (1-β*x) - lam := by
  simp [cyclePoly]
  ring

variable {α β lam : ℝ} {S : Finset ℝ}

/-- If the polynomial condition holds on `S` with `λ ≠ 0`, the elements of `S` are roots of `cyclePoly`, which has
degree at most four, and `1 ∉ S`. -/
lemma cycle_roots (hl : lam ≠ 0)
    (hq : ∀ a ∈ S, (1-a)^2 * (1-α*a) * (1-β*a) = lam) :
    S.val ≤ (cyclePoly α β lam).roots ∧ (cyclePoly α β lam).natDegree ≤ 4 ∧ (1 : ℝ) ∉ S := by
  have hn : cyclePoly α β lam ≠ 0 := by
    intro hz
    have he := cyclePoly_eval α β lam 1
    simp [hz, hl] at he
  refine ⟨(Multiset.le_iff_subset S.nodup).mpr ?_, ?_, ?_⟩
  · intro a ha
    apply (mem_roots hn).mpr
    rw [IsRoot, cyclePoly_eval, hq a ha, sub_self]
  · unfold cyclePoly
    compute_degree
  · intro h
    exact hl (by simpa using (hq 1 h).symm)

/-- At most four components, and never the eigenvalue `1` (`AtMostFour`). -/
theorem support_bound : AtMostFour := by
  intro n A v S lam h _ hl hs hf
  obtain ⟨hr,hd,h1⟩ := cycle_roots hl ((cycle_iff h.1 hs).mp hf)
  exact ⟨(Multiset.card_le_card hr).trans ((card_roots' _).trans hd), h1⟩

/-- With four components, the four elements of `S` are all the roots, and Vieta's formulas give the conditions. -/
lemma four_roots_formula (hl : lam ≠ 0)
    (hq : ∀ a ∈ S, (1-a)^2 * (1-α*a) * (1-β*a) = lam) (hc : S.card = 4) :
    2 * S.val.esymm 2 - 3 * S.val.esymm 1 - S.val.esymm 3 + 4 = 0 ∧
    S.val.esymm 2 - 2 * S.val.esymm 1 + 3 ≠ 0 ∧
    lam = 1 - S.val.esymm 4 / (S.val.esymm 2 - 2 * S.val.esymm 1 + 3) := by
  let P := cyclePoly α β lam
  obtain ⟨hr,hd,_⟩ := cycle_roots hl hq
  have hc' : S.val.card = 4 := hc
  have he : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le hr ((card_roots' P).trans (hd.trans hc'.ge))
  have hd' : P.natDegree = 4 :=
    le_antisymm hd (hc'.ge.trans ((Multiset.card_le_card hr).trans (card_roots' P)))
  have hr' : P.roots.card = P.natDegree := by rw [← he, hc', hd']
  have hv (i : ℕ) (hi : i ≤ 4) :
      P.coeff i = P.coeff 4 * (-1)^(4-i) * S.val.esymm (4-i) := by
    have e := coeff_eq_esymm_roots_of_card hr' (k := i) (by rwa [hd'])
    rw [leadingCoeff, hd', ← he] at e
    exact e
  have h3 := hv 3 (by decide)
  have h2 := hv 2 (by decide)
  have h1 := hv 1 (by decide)
  have h0 := hv 0 (by decide)
  simp only [P, cyclePoly, coeff_add, coeff_C_mul_X_pow] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  have hD : α*β * (S.val.esymm 2 - 2*S.val.esymm 1 + 3) = 1 := by
    linear_combination -h2 - 2*h3
  have hp : α*β ≠ 0 := left_ne_zero_of_mul_eq_one hD
  have hn := right_ne_zero_of_mul_eq_one hD
  refine ⟨?_, hn, ?_⟩
  · apply mul_left_cancel₀ hp
    linear_combination -2*h2 - 3*h3 - h1
  · suffices 1 - lam = S.val.esymm 4 / (S.val.esymm 2 - 2*S.val.esymm 1 + 3) by
      rw [← this, sub_sub_cancel]
    rw [eq_div_iff hn]
    rw [show 1 - lam = α*β * S.val.esymm 4 by linear_combination h0]
    linear_combination S.val.esymm 4 * hD

/-- The four-component conditions (`FourCondition`). -/
theorem four_formula : FourCondition := by
  intro n A v S lam h _ hl hs hf hc
  exact four_roots_formula hl ((cycle_iff h.1 hs).mp hf) hc

/-- **Cramer's rule for three components.** The three conditions are linear in `α + β`, `αβ`, and `λ`; combining
them with the cofactors of the `λ` column gives `(x − y)(x − z)(y − z)·(λ·Q − Π²) = 0`, with
`Q = (1 − e₁ + e₂)² − (e₁ − 2)e₃` and `Π = (1 − x)(1 − y)(1 − z) = 1 − e₁ + e₂ − e₃`. Since `Π ≠ 0`, it follows that
`Q ≠ 0` and `λ = Π²/Q`. -/
lemma three_algebra {x y z α β lam : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (hx : (1-x)^2 * (1-α*x) * (1-β*x) = lam) (hy : (1-y)^2 * (1-α*y) * (1-β*y) = lam)
    (hz : (1-z)^2 * (1-α*z) * (1-β*z) = lam) :
    (1 - (x+y+z) + (x*y+x*z+y*z))^2 - ((x+y+z) - 2) * (x*y*z) ≠ 0 ∧
    lam = (1 - (x+y+z) + (x*y+x*z+y*z) - x*y*z)^2 /
      ((1 - (x+y+z) + (x*y+x*z+y*z))^2 - ((x+y+z) - 2) * (x*y*z)) := by
  set Q := (1 - (x+y+z) + (x*y+x*z+y*z))^2 - ((x+y+z) - 2) * (x*y*z) with hQ
  set P := 1 - (x+y+z) + (x*y+x*z+y*z) - x*y*z with hP
  have hV : (x-y)*(x-z)*(y-z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)
  have key : (x-y)*(x-z)*(y-z) * (lam*Q - P^2) = 0 := by
    rw [hQ, hP]
    linear_combination (-(y*z*(y-1)^2*(y-z)*(z-1)^2)) * hx + (x*z*(x-1)^2*(x-z)*(z-1)^2) * hy +
      (-(x*y*(x-1)^2*(x-y)*(y-1)^2)) * hz
  have hlq : lam * Q = P^2 := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hV)
  have hPne : P ≠ 0 := by
    have : P = (1-x)*(1-y)*(1-z) := by rw [hP]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx1.symm) (sub_ne_zero.mpr hy1.symm))
      (sub_ne_zero.mpr hz1.symm)
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlq
    exact hPne (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hlq.symm)
  exact ⟨hQne, by rw [eq_div_iff hQne, hlq]⟩

/-- The elementary symmetric functions of three distinct reals. -/
lemma esymm_three {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset ℝ).val.esymm 1 = x + y + z ∧
    ({x, y, z} : Finset ℝ).val.esymm 2 = x * y + x * z + y * z ∧
    ({x, y, z} : Finset ℝ).val.esymm 3 = x * y * z := by
  have hv : ({x, y, z} : Finset ℝ).val = x ::ₘ y ::ₘ {z} := by
    rw [Finset.insert_val_of_notMem (by simp [hxy, hxz]), Finset.insert_val_of_notMem (by simp [hyz])]
    rfl
  rw [hv]
  simp [Multiset.esymm, Multiset.powersetCard_one]
  exact ⟨by ring, by ring, by ring⟩

/-- The three-component formula (`ThreeCondition`). -/
theorem three_formula : ThreeCondition := by
  intro n A v S lam h _ hl hs hf hc
  have hq := (cycle_iff h.1 hs).mp hf
  have h1 : (1 : ℝ) ∉ S := (cycle_roots hl hq).2.2
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  obtain ⟨e1, e2, e3⟩ := esymm_three hxy hxz hyz
  rw [e1, e2, e3]
  have mem : x ∈ ({x, y, z} : Finset ℝ) ∧ y ∈ ({x, y, z} : Finset ℝ) ∧ z ∈ ({x, y, z} : Finset ℝ) := by simp
  exact three_algebra hxy hxz hyz (fun e => h1 (e ▸ mem.1)) (fun e => h1 (e ▸ mem.2.1))
    (fun e => h1 (e ▸ mem.2.2)) (hq x mem.1) (hq y mem.2.1) (hq z mem.2.2)

end NLA.Statements.IE53
