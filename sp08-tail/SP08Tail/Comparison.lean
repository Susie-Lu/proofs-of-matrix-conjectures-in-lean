import SP08Tail.Generated.FaceTests
import SP08Tail.NearBound

/-!
Joins the catalogue's face checks into `all_catalogue_constants`, and derives the far-regime face bounds
and `far_mixed_loses`.
-/

-- module FarAllRanges
section
namespace IntervalSpread.Certificate
open FourFace

theorem all_catalogue_constants : FarConstantChartSigns :=
  constants_of_prefixes complete_single_signs complete_margin_signs complete_edge_signs complete_cap_signs catalogue_tail_empty

end IntervalSpread.Certificate
end

-- module WordComparison
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix
noncomputable section

theorem far_low_face_signs {b : ℝ} (hb : 0<b) (hB : b<7/50) : FourFace.LowFaceSigns b :=
  Certificate.far_low_of_constant hb hB Certificate.all_catalogue_constants

theorem far_face_bounds {b : ℝ} (hb : 0<b) (hB : b<7/50) : WordFlow.FarFaceBounds b :=
  FourFace.far_faces_of_low_signs hb hB (far_low_face_signs hb hB)

/-- Fixed-order far comparison. -/
theorem far_mixed_loses {n k : ℕ} {b : ℝ} (hn : 57 ≤ n) (hb : 0<b) (hB : b<7/50)
    (hnear : 441 ≤ (n:ℝ)^2*b) (hk : IsBestSize n k (1-b))
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval (1-b) A)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (mixed : ¬ NoMixed (1-b) A) :
    spread A < Real.sqrt (candSq n k (1-b)) := by
  exact WordFlow.far_mixed_max_loses_of_faces hn hb hB hnear hk ha ends word hm mixed
    (far_face_bounds hb hB)

/-- Preserve a mixed Y,X pair while replacing the two words by real runs.
    The bound U is on the scale of the original n-vertex matrix. -/
theorem mixed_word_five_upper {n : ℕ} {b U : ℝ} (hn : 2 ≤ n) (hb : 0<b) (hB : b<7/50)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval (1-b) A)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (mixed : ¬ NoMixed (1-b) A)
    (bound : ∀ x y p z w : ℝ, 0≤x → 0≤y → 0≤p → 1≤(n:ℝ)*z → 1≤(n:ℝ)*w →
      x+y+p+z+w=1 → (n:ℝ)*spread (fiveQuotient x y p z w b) ≤ U) :
    spread A ≤ U := by
  exact WordFlow.mixed_five_upper_of_exchange (by omega) hb (by linarith) ha ends word hm mixed bound

end
end IntervalSpread
end
