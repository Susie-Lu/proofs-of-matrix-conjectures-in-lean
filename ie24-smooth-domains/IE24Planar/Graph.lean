import IE24Planar.PaidPaths
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology

/-- Extend an array by zero off the retained grid. -/
def extendGrid (x : Pt h Ω → ℝ) (p : ℤ × ℤ) :=
  if hp : p ∈ retained h Ω then x ⟨p,hp⟩ else 0

/-- The zero extension equals the array on retained points. -/
lemma extend_eq (x : Pt h Ω → ℝ) (p : Pt h Ω) : extendGrid x p.val = x p := by
  simp [extendGrid,p.property]

/-- Every sufficiently fine mesh has a vertex with two distinct unit outgoing weights. -/
lemma full_start (ho : SmoothDomain Ω) :
    ∃ H > (0:ℝ), ∀ h : ℝ, 0 < h → h < H →
      ∃ p q z : Pt h Ω, q ≠ z ∧ forward p q = 1 ∧ forward p z = 1 := by
  obtain ⟨z,hz⟩ := ho.2.1.1
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp (domain_open ho) z hz
  refine ⟨R/4,by positivity,?_⟩
  intro h hh hs
  let i := ⌊z.1/h⌋
  let j := ⌊z.2/h⌋
  have hi : |i*h-z.1| < R/2 := (round_dist hh _).trans (by linarith)
  have hj : |j*h-z.2| < R/2 := (round_dist hh _).trans (by linarith)
  have hE : face Ω false h i j = 1 := by
    apply full_frac hh
    intro t ht
    apply hb
    change dist (xy false (i*h+h/2) t) (xy false z.1 z.2) < R
    rw [xy_dist]
    exact max_lt (span_close ⟨by linarith,le_rfl⟩ hi (by linarith)) (span_close ht hj (by linarith))
  have hN : face Ω true h j i = 1 := by
    apply full_frac hh
    intro t ht
    apply hb
    change dist (xy true (j*h+h/2) t) (xy true z.2 z.1) < R
    rw [xy_dist]
    exact max_lt (span_close ⟨by linarith,le_rfl⟩ hj (by linarith)) (span_close ht hi (by linarith))
  obtain ⟨hp,hq⟩ := face_mem ho hh (one_pos.trans_eq hE.symm)
  have hu := (face_mem ho hh (one_pos.trans_eq hN.symm)).2
  refine ⟨⟨_,hp⟩,⟨_,hq⟩,⟨_,hu⟩,?_,?_,?_⟩
  · simp [xy]
  · exact (face_forward (b := false) (i := i) (j := j) rfl rfl).trans hE
  · exact (face_forward (b := true) (i := j) (j := i) rfl rfl).trans hN

/-- On all sufficiently fine meshes a zero-energy array is constant by the line bound at zero
charge. -/
lemma constant_of_zero_energy (ho : SmoothDomain Ω) :
    ∃ H > (0:ℝ), ∀ h : ℝ, 0 < h → h < H → ∀ x : Pt h Ω → ℝ,
      x ⬝ᵥ (A h Ω *ᵥ x) = 0 → ∃ d, ∀ u, x u = d := by
  obtain ⟨z,hz⟩ := ho.2.1.1
  obtain ⟨H,hH,C,_,ha⟩ := uniform_oscillation ho hz
  refine ⟨H,hH,?_⟩
  intro h hh hs x he
  have account := tally_account ho hh _ x (extend_eq x)
  rw [he] at account
  have zero (j : ℤ) : tally x j ≤ 0 := by simpa using account.2.1 {j}
  have free (u : ℤ × ℤ) : Affordable (tally x) 0 u := ⟨zero _,zero _⟩
  have cost : 4*h*0 ≤ H*0 := by simp
  obtain ⟨m,hm,_⟩ := low_charge_point hh hs cost account z
  have hcst (u : Pt h Ω) : x u = extendGrid x m := by
    obtain ⟨v,hv,hv'⟩ := (mem_retained_iff ho.1 hh _).mp u.property
    obtain ⟨hu,ht⟩ := ha h hh hs _ _ _ 0 le_rfl cost account u
      ⟨v,hv,subset_closure hv'⟩ m hm (free _) (free _)
    rw [extend_eq,mul_zero] at ht
    by_contra hn
    exact (mul_pos (mul_pos hh hu) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).not_ge ht
  exact ⟨_,hcst⟩

/-- Zero line charges force component indicators to be constant, and an interior ball gives a full
branch. -/
theorem eventually_graphOK : ConnectedPart := by
  intro Ω ho
  obtain ⟨H,hH,ha⟩ := constant_of_zero_energy ho
  obtain ⟨G,hG,hg⟩ := full_start ho
  refine ⟨min H G,by positivity,?_⟩
  intro h hh hs
  rw [lt_min_iff] at hs
  refine ⟨?_,hg h hh hs.2⟩
  rintro S ⟨p,hp⟩ hc q
  let x (v : Pt h Ω) : ℝ := if S v then 1 else 0
  have he : x ⬝ᵥ (A h Ω *ᵥ x) = 0 := by
    rw [A_energy]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    rcases (forward_nonneg hh u v).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    have hw : 0 < w h Ω u.val v.val := by
      rw [← forward_add_reverse]; exact add_pos_of_pos_of_nonneg hz (forward_nonneg hh v u)
    have hiff : S u ↔ S v :=
      ⟨fun hu => hc u v hu hw,fun hv => hc v u hv (by rwa [w_symm])⟩
    simp [x,hiff]
  obtain ⟨_,hcst⟩ := ha h hh hs.1 x he
  by_contra hn
  have heq := (hcst p).trans (hcst q).symm
  simp [x,hp,hn] at heq
end NLA.Statements.IE24Planar
end
