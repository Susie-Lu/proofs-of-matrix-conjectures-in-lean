import Mathlib
/-!
# IE-25 in three dimensions on the unit ball: refuting the PMILU conjecture (statement only)

Source: OpenProblemsInNLA
`linear-systems-and-elimination/IE-25` (catalog commit 2276c87c); original source B. Lee and C. Min,
J. Comput. Phys. 433 (2021) 110189. Toolchain: Lean 4.34.1 with Mathlib.

Domain: the open unit ball `Ω = {x² + y² + z² < 1}` in `ℝ³`, a fixed bounded connected domain with smooth boundary,
so this is the catalog statement specialised to one domain with `d = 3`. For grid width `h > 0` the retained points
are the `p ∈ ℤ³` whose closed control cube `C_p = h p + [-h/2, h/2]³` meets `Ω`; face weights are
`w_pq = area(C_p ∩ C_q ∩ Ω) / h²` (two-dimensional Lebesgue measure of the shared face inside `Ω`); `A` is the
Purvis–Burkhalter Neumann matrix and `L` its strictly lower part in the lexicographic order (first coordinate major).
The pivots are given by the PMILU recurrence verbatim, as a predicate, and `M = (L + E) E⁻¹ (E + Lᵀ)`.

`KappaLe h K e` is `κ₊(M⁻¹A) ≤ K/h` in Rayleigh-quotient form: for every `x` and every `y` that is `M`-orthogonal to
the kernel of `A`, `h · A[x] · M[y] ≤ K · M[x] · A[y]`. `ConjBall` is the catalog's IE-25 conjecture for this domain.
`GrowthFrom N` is the growth statement: `κ₊(M⁻¹A) ≥ C h^{-(1+γ)}` with `γ = (10 - N)/100`, witnessed by vectors `x`
and `y` with `M[x] > 0` and `A[y] > 0`. `N ≤ 9` (any `γ > 0`) refutes `ConjBall`; `N = 0` is `γ = 1/10`.
-/

set_option autoImplicit false

namespace NLA.Statements.IE25ThreeD

open MeasureTheory Matrix

/-- The open unit ball in `ℝ³`. -/
def Ball : Set (ℝ × ℝ × ℝ) := {z | z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 < 1}

/-- The closed control cube `h p + [-h/2, h/2]³` of the grid point `p`. -/
def cell (h : ℝ) (p : ℤ × ℤ × ℤ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc ((p.1 : ℝ) * h - h / 2) ((p.1 : ℝ) * h + h / 2) ×ˢ
    (Set.Icc ((p.2.1 : ℝ) * h - h / 2) ((p.2.1 : ℝ) * h + h / 2) ×ˢ
      Set.Icc ((p.2.2 : ℝ) * h - h / 2) ((p.2.2 : ℝ) * h + h / 2))

/-- A box of grid points containing every retained point when `h > 0`. -/
noncomputable def box (h : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(⌈1 / h⌉ + 1)) (⌈1 / h⌉ + 1) ×ˢ
    (Finset.Icc (-(⌈1 / h⌉ + 1)) (⌈1 / h⌉ + 1) ×ˢ Finset.Icc (-(⌈1 / h⌉ + 1)) (⌈1 / h⌉ + 1))

open Classical in
/-- The retained grid points: those whose closed control cube meets the ball. -/
noncomputable def retained (h : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (box h).filter fun p => (cell h p ∩ Ball).Nonempty

/-- The retained points as a finite index type. -/
abbrev Pt (h : ℝ) : Type := {p : ℤ × ℤ × ℤ // p ∈ retained h}

/-- Weight of the face of `p` shared with `p + (1,0,0)`: area of the face inside the ball, over `h²`. -/
noncomputable def wX (h : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (volume {yz : ℝ × ℝ | yz.1 ∈ Set.Icc ((p.2.1 : ℝ) * h - h / 2) ((p.2.1 : ℝ) * h + h / 2) ∧
      yz.2 ∈ Set.Icc ((p.2.2 : ℝ) * h - h / 2) ((p.2.2 : ℝ) * h + h / 2) ∧
      ((p.1 : ℝ) * h + h / 2) ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 < 1}).toReal / h ^ 2

/-- Weight of the face of `p` shared with `p + (0,1,0)`. -/
noncomputable def wY (h : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (volume {xz : ℝ × ℝ | xz.1 ∈ Set.Icc ((p.1 : ℝ) * h - h / 2) ((p.1 : ℝ) * h + h / 2) ∧
      xz.2 ∈ Set.Icc ((p.2.2 : ℝ) * h - h / 2) ((p.2.2 : ℝ) * h + h / 2) ∧
      xz.1 ^ 2 + ((p.2.1 : ℝ) * h + h / 2) ^ 2 + xz.2 ^ 2 < 1}).toReal / h ^ 2

/-- Weight of the face of `p` shared with `p + (0,0,1)`. -/
noncomputable def wZ (h : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (volume {xy : ℝ × ℝ | xy.1 ∈ Set.Icc ((p.1 : ℝ) * h - h / 2) ((p.1 : ℝ) * h + h / 2) ∧
      xy.2 ∈ Set.Icc ((p.2.1 : ℝ) * h - h / 2) ((p.2.1 : ℝ) * h + h / 2) ∧
      xy.1 ^ 2 + xy.2 ^ 2 + ((p.2.2 : ℝ) * h + h / 2) ^ 2 < 1}).toReal / h ^ 2

/-- The symmetric face weight `w_pq`; zero unless `p, q` are face neighbours. -/
noncomputable def w (h : ℝ) (p q : ℤ × ℤ × ℤ) : ℝ :=
  if q = p + (1, 0, 0) then wX h p
  else if p = q + (1, 0, 0) then wX h q
  else if q = p + (0, 1, 0) then wY h p
  else if p = q + (0, 1, 0) then wY h q
  else if q = p + (0, 0, 1) then wZ h p
  else if p = q + (0, 0, 1) then wZ h q
  else 0

/-- `a_p = Σ_q w_pq` over the retained points. -/
noncomputable def a (h : ℝ) (p : Pt h) : ℝ := ∑ q : Pt h, w h p.1 q.1

/-- The Purvis–Burkhalter Neumann matrix. -/
noncomputable def A (h : ℝ) : Matrix (Pt h) (Pt h) ℝ :=
  fun p q => if p = q then a h p else -w h p.1 q.1

/-- The lexicographic order on retained points (first coordinate major): `q` comes before `p`. -/
def Before {h : ℝ} (q p : Pt h) : Prop := toLex (q.1.1, toLex q.1.2) < toLex (p.1.1, toLex p.1.2)

open Classical in
/-- `L`: the strictly lower triangular part of `A` in the lexicographic order. -/
noncomputable def L (h : ℝ) : Matrix (Pt h) (Pt h) ℝ :=
  fun p q => if Before q p then A h p q else 0

open Classical in
/-- The PMILU pivot recurrence of IE-25 (Lee–Min, Definition 5), for parameter `ε`: `e_1 = a_1` at the first point,
and for later points `e_p = (1+ε) a_p − Σ_{q<p, w_pq>0} (w_pq / e_q) Σ_{s>q} w_qs`. -/
def IsPMILU (h ε : ℝ) (e : Pt h → ℝ) : Prop :=
  ∀ p : Pt h, e p =
    if (∀ q : Pt h, ¬ Before q p) then a h p
    else (1 + ε) * a h p -
      ∑ q ∈ Finset.univ.filter (fun q : Pt h => Before q p ∧ 0 < w h p.1 q.1),
        (w h p.1 q.1 / e q) * ∑ s ∈ Finset.univ.filter (fun s : Pt h => Before q s), w h q.1 s.1

/-- The preconditioner `M = (L + E) E⁻¹ (E + Lᵀ)`, `E = diag(e)`. -/
noncomputable def M (h : ℝ) (e : Pt h → ℝ) : Matrix (Pt h) (Pt h) ℝ :=
  (L h + diagonal e) * diagonal (fun p => (e p)⁻¹) * (diagonal e + (L h)ᵀ)

/-- `κ₊(M⁻¹A) ≤ K/h` in Rayleigh-quotient form: for every `x` and every `y` that is `M`-orthogonal to `ker A`,
`h · A[x] · M[y] ≤ K · M[x] · A[y]`. With positive pivots this is `λ_max ≤ (K/h) · λ_min,+`. -/
def KappaLe (h K : ℝ) (e : Pt h → ℝ) : Prop :=
  ∀ x y : Pt h → ℝ, (∀ z : Pt h → ℝ, A h *ᵥ z = 0 → z ⬝ᵥ (M h e *ᵥ y) = 0) →
    h * (x ⬝ᵥ (A h *ᵥ x)) * (y ⬝ᵥ (M h e *ᵥ y)) ≤ K * (x ⬝ᵥ (M h e *ᵥ x)) * (y ⬝ᵥ (A h *ᵥ y))

/-- **The catalog's IE-25 conjecture for `Ω` = the unit ball (`d = 3`).** There are `c, K, h₀ > 0` such that for
every real `h ∈ (0, h₀)`, the pivots of PMILU with `ε = c h²` are positive and `κ₊(M⁻¹A) ≤ K/h`. -/
def ConjBall : Prop :=
  ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ e : Pt h → ℝ, IsPMILU h (c * h ^ 2) e → (∀ p, 0 < e p) ∧ KappaLe h K e

/-- **The growth statement.** With `γ = (10 - N)/100`: for every `c > 0` there are `C, h₀ > 0` such that for every
real `h ∈ (0, h₀)` and every pivot vector satisfying PMILU with `ε = c h²`, some `x` and some `y` that is
`M`-orthogonal to `ker A`, with `M[x] > 0` and `A[y] > 0`, satisfy `C · M[x] · A[y] ≤ h^{1+γ} · A[x] · M[y]`, i.e.
`κ₊(M⁻¹A) ≥ C h^{-(1+γ)}`. `N ≤ 9` refutes `ConjBall`; `N = 0` is the exponent `11/10`. -/
def GrowthFrom (N : ℕ) : Prop :=
  ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ e : Pt h → ℝ, IsPMILU h (c * h ^ 2) e →
      ∃ x y : Pt h → ℝ, (∀ z : Pt h → ℝ, A h *ᵥ z = 0 → z ⬝ᵥ (M h e *ᵥ y) = 0) ∧
        0 < x ⬝ᵥ (M h e *ᵥ x) ∧ 0 < y ⬝ᵥ (A h *ᵥ y) ∧
        C * (x ⬝ᵥ (M h e *ᵥ x)) * (y ⬝ᵥ (A h *ᵥ y)) ≤
          h ^ ((1 : ℝ) + (10 - (N : ℝ)) / 100) * (x ⬝ᵥ (A h *ᵥ x)) * (y ⬝ᵥ (M h e *ᵥ y))

end NLA.Statements.IE25ThreeD
