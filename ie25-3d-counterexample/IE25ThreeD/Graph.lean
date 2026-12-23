import IE25ThreeD.Parts
/-! # Positive faces, descent to the origin and lexicographic pivot recursion -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory Matrix
/-- For `h > 0` the box loses nothing: the retained points are exactly the cubes meeting the ball. -/
theorem mem_retained_iff {h : ℝ} (hh : 0 < h) (p : ℤ × ℤ × ℤ) :
    p ∈ retained h ↔ (cell h p ∩ Ball).Nonempty := by
  classical
  unfold retained
  rw [Finset.mem_filter]
  refine ⟨fun hp => hp.2, fun hne => ⟨?_, hne⟩⟩
  have hc : (1 : ℝ) / h ≤ ⌈1 / h⌉ := Int.le_ceil _
  have h1 : (1 : ℝ) ≤ ⌈1 / h⌉ * h := by rwa [div_le_iff₀ hh] at hc
  have key : ∀ (k : ℤ) (x : ℝ), (k : ℝ) * h - h / 2 ≤ x → x ≤ (k : ℝ) * h + h / 2 → x ^ 2 < 1 →
      -(⌈1 / h⌉ + 1) ≤ k ∧ k ≤ ⌈1 / h⌉ + 1 := by
    intro k x hx1 hx2 hx
    have hxlt : x < 1 := by nlinarith
    have hxgt : -1 < x := by nlinarith
    constructor
    · have hlt : ((-(⌈1 / h⌉ + 1) : ℤ) : ℝ) * h < (k : ℝ) * h := by push_cast; nlinarith
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hh.le).le
    · have hlt : (k : ℝ) * h < ((⌈1 / h⌉ + 1 : ℤ) : ℝ) * h := by push_cast; nlinarith
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hh.le).le
  obtain ⟨z, hzc, hzD⟩ := hne
  rw [cell, Set.mem_prod, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc] at hzc
  simp only [Ball, Set.mem_ofPred_eq] at hzD
  have hz1 : z.1 ^ 2 < 1 := by nlinarith [sq_nonneg z.2.1, sq_nonneg z.2.2]
  have hz2 : z.2.1 ^ 2 < 1 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.2]
  have hz3 : z.2.2 ^ 2 < 1 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1]
  obtain ⟨a1, b1⟩ := key p.1 z.1 hzc.1.1 hzc.1.2 hz1
  obtain ⟨a2, b2⟩ := key p.2.1 z.2.1 hzc.2.1.1 hzc.2.1.2 hz2
  obtain ⟨a3, b3⟩ := key p.2.2 z.2.2 hzc.2.2.1 hzc.2.2.2 hz3
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩

open Classical in
/-- The number of points before `p` in the lexicographic order. -/
def rank {h : ℝ} (p : Pt h) : ℕ :=
  (Finset.univ.filter (fun q : Pt h => Before q p)).card

/-- Lexicographic precedence strictly increases rank. -/
theorem rank_lt {h : ℝ} {q p : Pt h} (hqp : Before q p) : rank q < rank p := by
  classical
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hqp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_irrefl _
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact lt_trans hs hqp

open Classical in
/-- PMILU pivots, defined by well-founded recursion on the lexicographic rank. -/
def pmiluPivots (h ε : ℝ) : Pt h → ℝ :=
  (measure (rank (h := h))).wf.fix fun p rec =>
    if (∀ q : Pt h, ¬ Before q p) then a h p
    else (1 + ε) * a h p -
      ∑ q ∈ (Finset.univ.filter (fun q : Pt h => Before q p ∧ 0 < w h p.1 q.1)).attach,
        (w h p.1 q.1.1 / rec q.1 (rank_lt (Finset.mem_filter.mp q.2).2.1)) *
          ∑ s ∈ Finset.univ.filter (fun s : Pt h => Before q.1 s), w h q.1.1 s.1

/-- The lexicographic recursion solves the PMILU equations for every mesh and perturbation. -/
theorem exists_isPMILU (h ε : ℝ) : ∃ e : Pt h → ℝ, IsPMILU h ε e := by
  classical
  refine ⟨pmiluPivots h ε, fun p => ?_⟩
  rw [pmiluPivots, WellFounded.fix_eq]
  split_ifs with hfirst
  · rfl
  · congr 1
    conv_rhs => rw [← Finset.sum_attach]

open Finset
open scoped Classical
variable {h : ℝ}

/-- Both orientations give the same weight for a shared face. -/
lemma w_symm (p q : ℤ × ℤ × ℤ) : w h p q = w h q p := by
  simp only [w, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  split_ifs <;> first | rfl | omega

/-- Forward weights are nonnegative for positive mesh width. -/
lemma forward_nonneg (hh : 0 < h) (p q : Pt h) : 0 ≤ forward p q := by
  unfold forward w wX wY wZ
  split_ifs <;> positivity

/-- The two directed weights add to the undirected face weight. -/
lemma forward_split (p q : Pt h) : forward p q + forward q p = w h p.val q.val := by
  unfold forward Before
  rcases lt_trichotomy (toLex (p.val.1,toLex p.val.2)) (toLex (q.val.1,toLex q.val.2)) with hl|he|hg
  · simp [hl, not_lt_of_ge hl.le]
  · have hp : p = q := by
      have he' := congrArg ofLex he
      simp [Prod.ext_iff] at he'
      exact Subtype.ext (Prod.ext he'.1 (Prod.ext he'.2.1 he'.2.2))
    subst q
    simp [w, Prod.ext_iff]
  · simp [hg, not_lt_of_ge hg.le, w_symm q.val p.val]

/-- The diagonal is the sum of outgoing and incoming mass. -/
lemma degree_split (p : Pt h) : a h p = outMass p + ∑ q, forward q p := by
  unfold a outMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => (forward_split p q).symm

/-- Outgoing mass is nonnegative. -/
lemma outMass_nonneg (hh : 0 < h) (p : Pt h) : 0 ≤ outMass p := sum_nonneg fun q _ => forward_nonneg hh p q

/-- Each edge weight is at most its source's outgoing mass. -/
lemma forward_le_outMass (hh : 0 < h) (p q : Pt h) : forward p q ≤ outMass p :=
  single_le_sum (f := forward p) (fun i _ => forward_nonneg hh p i) (mem_univ q)

/-- A positive forward weight implies strict lexicographic precedence. -/
lemma before_of_forward_pos {p q : Pt h} (hp : 0 < forward p q) : Before p q := by
  by_contra hn
  simp [forward, hn] at hp

/-- A strict sublevel set meeting a closed nondegenerate rectangle has positive area there for continuous
data. -/
lemma face_pos {l u b t : ℝ} {y z : ℝ} {f : ℝ × ℝ → ℝ}
    (hh : 0 < h) (hl : l < u) (hb : b < t)
    (hy : y ∈ Set.Icc l u) (hz : z ∈ Set.Icc b t) (hf : Continuous f) (hd : f (y,z) < 1) :
    0 < (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc b t ∧ f p < 1}).toReal / h^2 := by
  have ho := isOpen_lt hf (continuous_const (y := (1:ℝ)))
  have hc : (y,z) ∈ closure (Set.Ioo l u ×ˢ Set.Ioo b t) := by
    rw [closure_prod_eq, closure_Ioo hl.ne, closure_Ioo hb.ne]
    exact ⟨hy,hz⟩
  obtain ⟨x,hx,hx'⟩ := (mem_closure_iff.mp hc) _ ho hd
  apply div_pos _ (sq_pos_of_pos hh)
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    refine Measure.measure_pos_of_mem_nhds (μ := (volume : Measure (ℝ × ℝ))) (x := x) ?_
    exact Filter.mem_of_superset (Filter.inter_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx')
      (ho.mem_nhds hx)) fun _ hp =>
        ⟨Set.Ioo_subset_Icc_self hp.1.1, Set.Ioo_subset_Icc_self hp.1.2,hp.2⟩
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (show _ ⊆ Set.Icc l u ×ˢ Set.Icc b t
      from fun _ hp => ⟨hp.1,hp.2.1⟩)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

/-- In a noncentral grid interval the endpoint nearer zero minimizes the square. -/
lemma inward_sq {i : ℤ} {x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc ((i:ℝ)*h-h/2) ((i:ℝ)*h+h/2)) :
    (i < 0 → ((i:ℝ)*h+h/2)^2 ≤ x^2) ∧ (0 < i → ((i:ℝ)*h-h/2)^2 ≤ x^2) := by
  constructor
  · intro hi
    have ha : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have hn : (i:ℝ)*h+h/2 ≤ 0 := by nlinarith
    nlinarith [hx.2]
  · intro hi
    have ha : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    have hn : 0 ≤ (i:ℝ)*h-h/2 := by nlinarith
    nlinarith [hx.1]

/-- On a positive x step the directed weight equals the corresponding face fraction. -/
lemma W_X {p q : Pt h} (he : q.val = p.val + (1,0,0)) :
    forward p q = wX h p.val := by
  have hb : Before p q := by
    rw [Before, he, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp)
  simp [forward,hb,w,he]

/-- A ball point on the positive x-face gives a retained successor with positive weight. -/
lemma plusX (hh : 0 < h) (p : Pt h) (y z : ℝ)
    (hy : y ∈ Set.Icc ((p.val.2.1:ℝ)*h-h/2) ((p.val.2.1:ℝ)*h+h/2))
    (hz : z ∈ Set.Icc ((p.val.2.2:ℝ)*h-h/2) ((p.val.2.2:ℝ)*h+h/2))
    (hd : ((p.val.1:ℝ)*h+h/2)^2 + y^2 + z^2 < 1) :
    ∃ q : Pt h, q.val = p.val + (1,0,0) ∧ 0 < forward p q := by
  have hm : p.val + (1,0,0) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(((p.val.1:ℝ)*h+h/2),y,z), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
    push_cast
    simp only [add_zero]
    exact ⟨⟨by linarith,by linarith⟩,hy,hz⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : q.val = p.val + (1,0,0) := rfl
  rw [W_X he, wX]
  apply face_pos (f := fun b => ((p.val.1:ℝ)*h+h/2)^2 + b.1^2 + b.2^2) hh (by linarith) (by linarith) (y := y) (z := z)
  · exact hy
  · exact hz
  · fun_prop
  · exact hd

/-- A ball point on the negative x-face gives a retained predecessor with positive weight. -/
lemma minusX (hh : 0 < h) (p : Pt h) (y z : ℝ)
    (hy : y ∈ Set.Icc ((p.val.2.1:ℝ)*h-h/2) ((p.val.2.1:ℝ)*h+h/2))
    (hz : z ∈ Set.Icc ((p.val.2.2:ℝ)*h-h/2) ((p.val.2.2:ℝ)*h+h/2))
    (hd : ((p.val.1:ℝ)*h-h/2)^2 + y^2 + z^2 < 1) :
    ∃ q : Pt h, q.val = p.val - (1,0,0) ∧ 0 < forward q p := by
  have hm : p.val - (1,0,0) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(((p.val.1:ℝ)*h-h/2),y,z), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    push_cast
    simp only [sub_zero]
    exact ⟨⟨by linarith,by linarith⟩,hy,hz⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : p.val = q.val + (1,0,0) := (sub_add_cancel _ _).symm
  rw [W_X he, wX]
  apply face_pos (f := fun b => ((q.val.1:ℝ)*h+h/2)^2 + b.1^2 + b.2^2) hh (by linarith) (by linarith) (y := y) (z := z)
  · simpa [q] using hy
  · simpa [q] using hz
  · fun_prop
  · simp [q]
    convert hd using 1; ring_nf

/-- On a positive y step the directed weight equals the corresponding face fraction. -/
lemma W_Y {p q : Pt h} (he : q.val = p.val + (0,1,0)) :
    forward p q = wY h p.val := by
  have hb : Before p q := by
    rw [Before, he, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨by simp, by rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl (by simp)⟩
  simp [forward,hb,w,he,Prod.ext_iff]

/-- A ball point on the positive y-face gives a retained successor with positive weight. -/
lemma plusY (hh : 0 < h) (p : Pt h) (x z : ℝ)
    (hx : x ∈ Set.Icc ((p.val.1:ℝ)*h-h/2) ((p.val.1:ℝ)*h+h/2))
    (hz : z ∈ Set.Icc ((p.val.2.2:ℝ)*h-h/2) ((p.val.2.2:ℝ)*h+h/2))
    (hd : x^2 + ((p.val.2.1:ℝ)*h+h/2)^2 + z^2 < 1) :
    ∃ q : Pt h, q.val = p.val + (0,1,0) ∧ 0 < forward p q := by
  have hm : p.val + (0,1,0) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(x,((p.val.2.1:ℝ)*h+h/2),z), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
    push_cast
    simp only [add_zero]
    exact ⟨hx,⟨by linarith,by linarith⟩,hz⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : q.val = p.val + (0,1,0) := rfl
  rw [W_Y he, wY]
  apply face_pos (f := fun b => b.1^2 + ((p.val.2.1:ℝ)*h+h/2)^2 + b.2^2) hh (by linarith) (by linarith) (y := x) (z := z)
  · exact hx
  · exact hz
  · fun_prop
  · exact hd

/-- A ball point on the negative y-face gives a retained predecessor with positive weight. -/
lemma minusY (hh : 0 < h) (p : Pt h) (x z : ℝ)
    (hx : x ∈ Set.Icc ((p.val.1:ℝ)*h-h/2) ((p.val.1:ℝ)*h+h/2))
    (hz : z ∈ Set.Icc ((p.val.2.2:ℝ)*h-h/2) ((p.val.2.2:ℝ)*h+h/2))
    (hd : x^2 + ((p.val.2.1:ℝ)*h-h/2)^2 + z^2 < 1) :
    ∃ q : Pt h, q.val = p.val - (0,1,0) ∧ 0 < forward q p := by
  have hm : p.val - (0,1,0) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(x,((p.val.2.1:ℝ)*h-h/2),z), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    push_cast
    simp only [sub_zero]
    exact ⟨hx,⟨by linarith,by linarith⟩,hz⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : p.val = q.val + (0,1,0) := (sub_add_cancel _ _).symm
  rw [W_Y he, wY]
  apply face_pos (f := fun b => b.1^2 + ((q.val.2.1:ℝ)*h+h/2)^2 + b.2^2) hh (by linarith) (by linarith) (y := x) (z := z)
  · simpa [q] using hx
  · simpa [q] using hz
  · fun_prop
  · simp [q]
    convert hd using 1; ring_nf

/-- On a positive z step the directed weight equals the corresponding face fraction. -/
lemma W_Z {p q : Pt h} (he : q.val = p.val + (0,0,1)) :
    forward p q = wZ h p.val := by
  have hb : Before p q := by
    rw [Before, he, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨by simp, by rw [Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨by simp,by simp⟩⟩
  simp [forward,hb,w,he,Prod.ext_iff]

/-- A ball point on the positive z-face gives a retained successor with positive weight. -/
lemma plusZ (hh : 0 < h) (p : Pt h) (x y : ℝ)
    (hx : x ∈ Set.Icc ((p.val.1:ℝ)*h-h/2) ((p.val.1:ℝ)*h+h/2))
    (hy : y ∈ Set.Icc ((p.val.2.1:ℝ)*h-h/2) ((p.val.2.1:ℝ)*h+h/2))
    (hd : x^2 + y^2 + ((p.val.2.2:ℝ)*h+h/2)^2 < 1) :
    ∃ q : Pt h, q.val = p.val + (0,0,1) ∧ 0 < forward p q := by
  have hm : p.val + (0,0,1) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(x,y,((p.val.2.2:ℝ)*h+h/2)), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add]
    push_cast
    simp only [add_zero]
    exact ⟨hx,hy,⟨by linarith,by linarith⟩⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : q.val = p.val + (0,0,1) := rfl
  rw [W_Z he, wZ]
  apply face_pos (f := fun b => b.1^2 + b.2^2 + ((p.val.2.2:ℝ)*h+h/2)^2) hh (by linarith) (by linarith) (y := x) (z := y)
  · exact hx
  · exact hy
  · fun_prop
  · exact hd

/-- A ball point on the negative z-face gives a retained predecessor with positive weight. -/
lemma minusZ (hh : 0 < h) (p : Pt h) (x y : ℝ)
    (hx : x ∈ Set.Icc ((p.val.1:ℝ)*h-h/2) ((p.val.1:ℝ)*h+h/2))
    (hy : y ∈ Set.Icc ((p.val.2.1:ℝ)*h-h/2) ((p.val.2.1:ℝ)*h+h/2))
    (hd : x^2 + y^2 + ((p.val.2.2:ℝ)*h-h/2)^2 < 1) :
    ∃ q : Pt h, q.val = p.val - (0,0,1) ∧ 0 < forward q p := by
  have hm : p.val - (0,0,1) ∈ retained h := by
    rw [mem_retained_iff hh]
    refine ⟨(x,y,((p.val.2.2:ℝ)*h-h/2)), ?_, hd⟩
    simp only [cell, Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    push_cast
    simp only [sub_zero]
    exact ⟨hx,hy,⟨by linarith,by linarith⟩⟩
  let q : Pt h := ⟨_,hm⟩
  refine ⟨q, rfl, ?_⟩
  have he : p.val = q.val + (0,0,1) := (sub_add_cancel _ _).symm
  rw [W_Z he, wZ]
  apply face_pos (f := fun b => b.1^2 + b.2^2 + ((q.val.2.2:ℝ)*h+h/2)^2) hh (by linarith) (by linarith) (y := x) (z := y)
  · simpa [q] using hx
  · simpa [q] using hy
  · fun_prop
  · simp [q]
    convert hd using 1; ring_nf

/-- Sum of absolute grid indices. -/
def radiusIdx (p : Pt h) := p.val.1.natAbs + p.val.2.1.natAbs + p.val.2.2.natAbs

/-- The central cube contains the origin and is retained. -/
lemma origin_mem (hh : 0 < h) : (0,0,0) ∈ retained h := by
  rw [mem_retained_iff hh]
  refine ⟨(0,0,0),?_,?_⟩
  · simp [cell, Set.mem_Icc]; linarith
  · norm_num [Ball]

/-- Every noncentral retained cube has a positive face leading to a smaller index radius. -/
lemma descent (hh : 0 < h) (p : Pt h) (hn : p.val ≠ (0,0,0)) :
    ∃ q : Pt h, radiusIdx q < radiusIdx p ∧ (0 < forward p q ∨ 0 < forward q p) := by
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,hd⟩ := (mem_retained_iff hh p.val).mp p.property
  change x^2+y^2+z^2 < 1 at hd
  have ax := inward_sq hh hx
  have ay := inward_sq hh hy
  have az := inward_sq hh hz
  simp only [ne_eq,Prod.ext_iff] at hn
  rcases lt_trichotomy p.val.1 0 with h1|h1|h1
  · obtain ⟨q,hq,hw⟩ := plusX hh p y z hy hz (by linarith [ax.1 h1])
    exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inl hw⟩
  · rcases lt_trichotomy p.val.2.1 0 with h2|h2|h2
    · obtain ⟨q,hq,hw⟩ := plusY hh p x z hx hz (by linarith [ay.1 h2])
      exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inl hw⟩
    · rcases lt_trichotomy p.val.2.2 0 with h3|h3|h3
      · obtain ⟨q,hq,hw⟩ := plusZ hh p x y hx hy (by linarith [az.1 h3])
        exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inl hw⟩
      · exact (hn ⟨h1,h2,h3⟩).elim
      · obtain ⟨q,hq,hw⟩ := minusZ hh p x y hx hy (by linarith [az.2 h3])
        exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inr hw⟩
    · obtain ⟨q,hq,hw⟩ := minusY hh p x z hx hz (by linarith [ay.2 h2])
      exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inr hw⟩
  · obtain ⟨q,hq,hw⟩ := minusX hh p y z hy hz (by linarith [ax.2 h1])
    exact ⟨q,by simp [radiusIdx,hq]; omega, Or.inr hw⟩

/-- Degrees are positive and every function constant across positive faces equals its value at the origin.
-/
theorem positive_connected (hh : 0 < h) (hs : h < 1/2) :
    (∀ p, 0 < a h p) ∧ ∀ x : Pt h → ℝ, (∀ p q, 0 < forward p q → x p = x q) →
      ∀ p, x p = x ⟨(0,0,0),origin_mem hh⟩ := by
  constructor
  · intro p
    have hed : ∃ q, 0 < forward p q ∨ 0 < forward q p := by
      by_cases hz : p.val = (0,0,0)
      · obtain ⟨q,_,hq⟩ := plusX hh p 0 0 (by rw [hz]; norm_num; linarith)
          (by rw [hz]; norm_num; linarith) (by rw [hz]; norm_num; rw [abs_of_pos (by positivity : 0 < h/2)]; linarith)
        exact ⟨q,Or.inl hq⟩
      · obtain ⟨q,_,hqs⟩ := descent hh p hz
        exact ⟨q,hqs⟩
    obtain ⟨q,hq⟩ := hed
    rw [degree_split]
    rcases hq with hw|hw
    · exact add_pos_of_pos_of_nonneg (hw.trans_le (forward_le_outMass hh p q)) (sum_nonneg fun i _ => forward_nonneg hh i p)
    · exact add_pos_of_nonneg_of_pos (outMass_nonneg hh p) (hw.trans_le
        (single_le_sum (f := fun i => forward i p) (fun i _ => forward_nonneg hh i p) (mem_univ q)))
  · intro x hx p
    induction p using (measure radiusIdx).wf.induction with
    | h p ih =>
      by_cases hz : p.val = (0,0,0)
      · exact congrArg x (Subtype.ext hz)
      obtain ⟨q,hq,hpq⟩ := descent hh p hz
      exact Eq.trans (hpq.elim (hx p q) (fun hw => (hx q p hw).symm)) (ih q hq)

end NLA.Statements.IE25ThreeD
end
