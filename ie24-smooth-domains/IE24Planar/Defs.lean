import Mathlib
/-!
# IE-24 and IE-25 (2D) on every smooth planar domain: RILU / PMILU two-sided spectral bounds (statement only)

Source: OpenProblemsInNLA `linear-systems-and-elimination/IE-24` and `IE-25` (catalog commit
2276c87c); original source B. Lee and C. Min, J. Comput. Phys. 433 (2021) 110189. Toolchain: Lean 4.34.1 with Mathlib.

`SmoothDomain Ω`: `Ω ⊂ ℝ²` is bounded and connected, and `Ω = {ρ < 0}` for a C^∞ function `ρ : ℝ² → ℝ` whose
derivative is nonzero wherever `ρ = 0` (a smooth defining function; equivalently, `Ω` is a bounded connected domain
with C^∞ boundary). For grid width `h > 0` the retained points are the `p ∈ ℤ²` whose closed control cell
`C_p = h p + [-h/2, h/2]²` meets `Ω`; face weights are `w_pq = length(C_p ∩ C_q ∩ Ω) / h` (Lebesgue measure of the
shared face segment inside `Ω`); `A` is the Purvis–Burkhalter Neumann matrix and `L` its strictly lower part in the
lexicographic order (first coordinate major). The pivots are given by the RILU (IE-24) and PMILU (IE-25) recurrences
verbatim, as predicates, and `M = (L + E) E⁻¹ (E + Lᵀ)`.

The statement (`KappaFrom N`; `N > 0` weakens it by `h^{N/12}`): for every smooth domain `Ω`, each recurrence with
parameter `c h²` (some `c > 0`, for all small `h`) has positive pivots, `h^{1+N/12} · xᵀAx ≤ K · xᵀMx` for all `x`,
and `h^{N/12} · xᵀMx ≤ K · xᵀAx` for all `x` with `xᵀM𝟏 = 0`. `N = 0` is the catalog's `κ₊(M⁻¹A) ≤ K' h⁻¹` (both
conjectures in the plane), proved with separate bounds on the largest and the smallest positive eigenvalue.
-/

set_option autoImplicit false

namespace NLA.Statements.IE24Planar

open MeasureTheory Matrix

/-- `Ω` is a bounded connected planar domain with C^∞ boundary, given by a smooth defining function: `Ω = {ρ < 0}` for
a C^∞ function `ρ` on `ℝ²` whose derivative does not vanish where `ρ = 0`. -/
def SmoothDomain (Ω : Set (ℝ × ℝ)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∃ ρ : ℝ × ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n ρ) ∧ Ω = {z | ρ z < 0} ∧
      ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0

/-- The closed control cell `h p + [-h/2, h/2]²` of the grid point `p`. -/
def cell (h : ℝ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((p.1 : ℝ) * h - h / 2) ((p.1 : ℝ) * h + h / 2) ×ˢ
    Set.Icc ((p.2 : ℝ) * h - h / 2) ((p.2 : ℝ) * h + h / 2)

open Classical in
/-- The retained grid points: those whose closed control cell meets `Ω`. This set is finite when `Ω` is bounded and
`h > 0` (`GridOrder.mem_retained_iff`); the empty set is only a convention for the other cases. -/
noncomputable def retained (h : ℝ) (Ω : Set (ℝ × ℝ)) : Finset (ℤ × ℤ) :=
  if hf : {p : ℤ × ℤ | (cell h p ∩ Ω).Nonempty}.Finite then hf.toFinset else ∅

/-- The retained points as a finite index type. -/
abbrev Pt (h : ℝ) (Ω : Set (ℝ × ℝ)) : Type := {p : ℤ × ℤ // p ∈ retained h Ω}

/-- Weight of the east face of `p` (shared with `p + (1,0)`): length of the face segment inside `Ω`, over `h`. -/
noncomputable def wE (h : ℝ) (Ω : Set (ℝ × ℝ)) (p : ℤ × ℤ) : ℝ :=
  (volume {y : ℝ | y ∈ Set.Icc ((p.2 : ℝ) * h - h / 2) ((p.2 : ℝ) * h + h / 2) ∧
      ((p.1 : ℝ) * h + h / 2, y) ∈ Ω}).toReal / h

/-- Weight of the north face of `p` (shared with `p + (0,1)`). -/
noncomputable def wN (h : ℝ) (Ω : Set (ℝ × ℝ)) (p : ℤ × ℤ) : ℝ :=
  (volume {x : ℝ | x ∈ Set.Icc ((p.1 : ℝ) * h - h / 2) ((p.1 : ℝ) * h + h / 2) ∧
      (x, (p.2 : ℝ) * h + h / 2) ∈ Ω}).toReal / h

/-- The symmetric face weight `w_pq`; zero unless `p, q` are face neighbours. -/
noncomputable def w (h : ℝ) (Ω : Set (ℝ × ℝ)) (p q : ℤ × ℤ) : ℝ :=
  if q = p + (1, 0) then wE h Ω p
  else if p = q + (1, 0) then wE h Ω q
  else if q = p + (0, 1) then wN h Ω p
  else if p = q + (0, 1) then wN h Ω q
  else 0

/-- `a_p = Σ_q w_pq` over the retained points. -/
noncomputable def a (h : ℝ) (Ω : Set (ℝ × ℝ)) (p : Pt h Ω) : ℝ := ∑ q : Pt h Ω, w h Ω p.1 q.1

/-- The Purvis–Burkhalter Neumann matrix. -/
noncomputable def A (h : ℝ) (Ω : Set (ℝ × ℝ)) : Matrix (Pt h Ω) (Pt h Ω) ℝ :=
  fun p q => if p = q then a h Ω p else -w h Ω p.1 q.1

/-- The lexicographic order on retained points (first coordinate major): `q` comes before `p`. -/
def Before {h : ℝ} {Ω : Set (ℝ × ℝ)} (q p : Pt h Ω) : Prop := toLex q.1 < toLex p.1

open Classical in
/-- `L`: the strictly lower triangular part of `A` in the lexicographic order. -/
noncomputable def L (h : ℝ) (Ω : Set (ℝ × ℝ)) : Matrix (Pt h Ω) (Pt h Ω) ℝ :=
  fun p q => if Before q p then A h Ω p q else 0

open Classical in
/-- The RILU pivot recurrence of IE-24 (Lee–Min, Definition 4), for parameter `r`:
`e_p = a_p − Σ_{q<p, w_pq>0} (w_pq / e_q) (w_pq + (1−r) Σ_{s>q, s≠p} w_qs)`; the first point has an empty sum. -/
def IsRILU (h : ℝ) (Ω : Set (ℝ × ℝ)) (r : ℝ) (e : Pt h Ω → ℝ) : Prop :=
  ∀ p : Pt h Ω, e p = a h Ω p -
    ∑ q ∈ Finset.univ.filter (fun q : Pt h Ω => Before q p ∧ 0 < w h Ω p.1 q.1),
      (w h Ω p.1 q.1 / e q) *
        (w h Ω p.1 q.1 + (1 - r) *
          ∑ s ∈ Finset.univ.filter (fun s : Pt h Ω => Before q s ∧ s ≠ p), w h Ω q.1 s.1)

open Classical in
/-- The PMILU pivot recurrence of IE-25 (Lee–Min, Definition 5), for parameter `ε`: `e_1 = a_1`, and for later
points `e_p = (1+ε) a_p − Σ_{q<p, w_pq>0} (w_pq / e_q) Σ_{s>q} w_qs`. -/
def IsPMILU (h : ℝ) (Ω : Set (ℝ × ℝ)) (ε : ℝ) (e : Pt h Ω → ℝ) : Prop :=
  ∀ p : Pt h Ω, e p =
    if (∀ q : Pt h Ω, ¬ Before q p) then a h Ω p
    else (1 + ε) * a h Ω p -
      ∑ q ∈ Finset.univ.filter (fun q : Pt h Ω => Before q p ∧ 0 < w h Ω p.1 q.1),
        (w h Ω p.1 q.1 / e q) * ∑ s ∈ Finset.univ.filter (fun s : Pt h Ω => Before q s), w h Ω q.1 s.1

/-- The preconditioner `M = (L + E) E⁻¹ (E + Lᵀ)`, `E = diag(e)`. -/
noncomputable def M (h : ℝ) (Ω : Set (ℝ × ℝ)) (e : Pt h Ω → ℝ) : Matrix (Pt h Ω) (Pt h Ω) ℝ :=
  (L h Ω + diagonal e) * diagonal (fun p => (e p)⁻¹) * (diagonal e + (L h Ω)ᵀ)

/-- **The conjectures, weakened by `h^{N/12}` for `N > 0`.** For every smooth planar domain `Ω`: IE-24 (RILU,
`r = c h²`) and IE-25 in 2D (PMILU, `ε = c h²`), each with its own constants, give positive pivots,
`h^{1+N/12} · xᵀAx ≤ K · xᵀMx` for every `x`, and `h^{N/12} · xᵀMx ≤ K · xᵀAx` for every `x` with `xᵀM𝟏 = 0`. `N = 0`
is the conjectured `κ₊(M⁻¹A) = O(h⁻¹)`. -/
def KappaFrom (N : ℕ) : Prop :=
  ∀ Ω : Set (ℝ × ℝ), SmoothDomain Ω →
    (∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
        ∀ e : Pt h Ω → ℝ, IsRILU h Ω (c * h ^ 2) e →
          (∀ p, 0 < e p) ∧
          (∀ x : Pt h Ω → ℝ, h ^ ((1 : ℝ) + (N : ℝ) / 12) * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤
            K * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
          (∀ x : Pt h Ω → ℝ, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1 : ℝ))) = 0 →
            h ^ ((N : ℝ) / 12) * (x ⬝ᵥ (M h Ω e *ᵥ x)) ≤ K * (x ⬝ᵥ (A h Ω *ᵥ x)))) ∧
    (∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
        ∀ e : Pt h Ω → ℝ, IsPMILU h Ω (c * h ^ 2) e →
          (∀ p, 0 < e p) ∧
          (∀ x : Pt h Ω → ℝ, h ^ ((1 : ℝ) + (N : ℝ) / 12) * (x ⬝ᵥ (A h Ω *ᵥ x)) ≤
            K * (x ⬝ᵥ (M h Ω e *ᵥ x))) ∧
          (∀ x : Pt h Ω → ℝ, x ⬝ᵥ (M h Ω e *ᵥ (fun _ => (1 : ℝ))) = 0 →
            h ^ ((N : ℝ) / 12) * (x ⬝ᵥ (M h Ω e *ᵥ x)) ≤ K * (x ⬝ᵥ (A h Ω *ᵥ x))))

end NLA.Statements.IE24Planar
