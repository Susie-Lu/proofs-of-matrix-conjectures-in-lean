import IE24Planar.GridOrder
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset
open scoped Classical
open GridOrder
variable {h : ℝ} {Ω : Set (ℝ × ℝ)}

/-- W is the face matrix restricted to edges going forward in the ordering. -/
def forward (p q : Pt h Ω) := if Before p q then w h Ω p.val q.val else 0

/-- Outgoing mass s at a cell. -/
def outMass (p : Pt h Ω) := ∑ q, forward p q

/-- Both orientations give the same weight for a shared face. -/
lemma w_symm (p q : ℤ × ℤ) : w h Ω p q = w h Ω q p := by
  simp only [w, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  split_ifs <;> first | rfl | omega

/-- Forward weights are nonnegative for positive mesh width. -/
lemma forward_nonneg (hh : 0 < h) (p q : Pt h Ω) : 0 ≤ forward p q := by
  unfold forward w wE wN
  split_ifs <;> positivity

/-- The two directed weights add to the undirected face weight. -/
lemma forward_add_reverse (p q : Pt h Ω) : forward p q + forward q p = w h Ω p.val q.val := by
  unfold forward Before
  rcases lt_trichotomy (toLex p.val) (toLex q.val) with hl|he|hg
  · simp [hl, not_lt_of_ge hl.le]
  · have hp : p = q := Subtype.ext (congrArg ofLex he)
    subst q
    simp [w, Prod.ext_iff]
  · simp [hg, not_lt_of_ge hg.le, w_symm q.val p.val]

/-- The diagonal is the sum of outgoing and incoming mass. -/
lemma a_eq (p : Pt h Ω) : a h Ω p = outMass p + ∑ q, forward q p := by
  unfold a outMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => (forward_add_reverse p q).symm

/-- Outgoing mass is nonnegative. -/
lemma outMass_nonneg (hh : 0 < h) (p : Pt h Ω) : 0 ≤ outMass p := sum_nonneg fun q _ => forward_nonneg hh p q

/-- Each edge weight is at most its source's outgoing mass. -/
lemma forward_le_outMass (hh : 0 < h) (p q : Pt h Ω) : forward p q ≤ outMass p :=
  single_le_sum (f := forward p) (fun i _ => forward_nonneg hh p i) (mem_univ q)

/-- A positive forward weight implies strict lexicographic precedence. -/
lemma before_of_forward_pos {p q : Pt h Ω} (hp : 0 < forward p q) : Before p q := by
  by_contra hn
  simp [forward, hn] at hp

/-- The east neighbor is later and has the prescribed vertical face weight. -/
lemma forward_east {p q : Pt h Ω} (he : q.val = p.val + (1,0)) :
    forward p q = wE h Ω p.val := by
  have hb : Before p q := by
    rw [Before, he, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp)
  simp [forward,hb,w,he]

/-- The north neighbor is later and has the prescribed horizontal face weight. -/
lemma forward_north {p q : Pt h Ω} (he : q.val = p.val + (0,1)) :
    forward p q = wN h Ω p.val := by
  have hb : Before p q := by
    rw [Before, he, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨by simp, by simp⟩
  simp [forward,hb,w,he,Prod.ext_iff]

/-- The positive face graph is connected and contains a vertex with two unit outgoing edges. -/
def GraphOK (h : ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ S : Pt h Ω → Prop, (∃ p, S p) →
    (∀ p q, S p → 0 < w h Ω p.val q.val → S q) → ∀ p, S p) ∧
  ∃ p q z : Pt h Ω, q ≠ z ∧ forward p q = 1 ∧ forward p z = 1

end NLA.Statements.IE24Planar
end
