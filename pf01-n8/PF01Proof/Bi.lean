import PF01Proof.Weights
import PF01Proof.PairForms
import PF01Proof.FactorLift
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
abbrev V2 := ℝ × ℝ

/-- The configuration given by applying two linear forms to centered coordinate vectors. -/
def pts (P Q : Slice.Form) (i : Fin 8) : V2 := (P (center i),Q (center i))

/-- Its cut sums are the values of the two forms on sign vectors. -/
lemma pts_eval (P Q : Slice.Form) (s : Cut) :
    ∑ i ∈ s, pts P Q i = (P (Slice.sign s),Q (Slice.sign s)) := by
  change _ = (P (∑ i ∈ s, center i),Q (∑ i ∈ s, center i))
  apply Prod.ext <;> simp [pts,Prod.fst_sum,Prod.snd_sum,map_sum]

/-- A configuration represented by two forms independent on the zero-sum space. -/
structure Bi (p : Fin 8 → V2) : Prop where
  rep : ∃ P Q, Slice.Independent P Q ∧ p = pts P Q

variable {p : Fin 8 → V2} {a b : Family} {S T : Mat}

/-- The two-form configuration is centered. -/
lemma Bi.total (h : Bi p) : ∑ i, p i = 0 := by
  obtain ⟨P,Q,_,rfl⟩ := h.rep
  apply Prod.ext <;> simp [pts,Prod.fst_sum,Prod.snd_sum,← map_sum,center_sum]

/-- Some cut is detected by the two forms. -/
lemma Bi.exists_good (h : Bi p) : ∃ s, Good p s := by
  obtain ⟨P,Q,hi,rfl⟩ := h.rep
  by_contra! hn
  have aux (s : Cut) (hs : s.card = 4) : P (Slice.sign s) = 0 := by
    have e : ∑ i ∈ s, pts P Q i = 0 := by
      by_contra n
      exact hn s ⟨hs,n⟩
    rw [pts_eval] at e
    exact congrArg Prod.fst e
  have e := Slice.off_linear P Q hi P (fun s hs => by simp [aux s hs])
  exact one_ne_zero (hi 1 0 (fun x hx => by simp [e _ hx])).1

/-- A cut detected by the two forms has detected complement. -/
lemma Bi.compl (h : Bi p) {s : Cut} (hs : Good p s) : Good p sᶜ := by
  refine ⟨card_compl8 hs.1,fun he => hs.2 ?_⟩
  have e := sum_add_sum_compl s p
  rwa [he,add_zero,h.total] at e

/-- Sums over cuts detected by two independent forms determine every coefficient. -/
lemma Bi.detect (h : Bi p) {G : Type} [AddCommGroup G] [Module ℝ G]
    (g : Fin 8 → G) (hg : ∀ s, Good p s → ∑ i ∈ s, g i = 0) (i : Fin 8) : g i = 0 := by
  obtain ⟨t,ht⟩ := h.exists_good
  have e : ∑ i, g i = 0 := by rw [← sum_add_sum_compl t,hg t ht,hg _ (h.compl ht),zero_add]
  obtain ⟨P,Q,hi,rfl⟩ := h.rep
  by_contra hn
  obtain ⟨A,an,_⟩ := Submodule.exists_le_ker_of_notMem
    (show g i ∉ (⊥ : Submodule ℝ G) from hn)
  obtain ⟨R,hR⟩ := Slice.extend_form (fun i => A (g i)) (by rw [← map_sum,e,map_zero])
  have aux := Slice.off_linear P Q hi R (by
    intro s hs
    by_cases he : (P (Slice.sign s), Q (Slice.sign s)) = (0,0)
    · simp [show P (Slice.sign s) = 0 from congrArg Prod.fst he,
        show Q (Slice.sign s) = 0 from congrArg Prod.snd he]
    have hh : Good (pts P Q) s := ⟨hs,by rw [pts_eval]; exact he⟩
    rw [hR,← map_sum,hg s hh,map_zero]
    simp)
  apply an
  apply slice_linear univ 3 (by simp) (fun j => A (g j)) _ i (mem_univ _)
  intro s _ hs
  rw [← hR]
  exact aux _ (Slice.sign_mem hs)

namespace Pair
/-- The detected rows span representatives of every trace coordinate. -/
lemma bi_coords (pairing : Pair a b) (twoForms : Bi p) :
    ∃ X : Fin 8 → Mat, (∀ i, X i ∈ localSpan p a) ∧
    ∀ i (t : Cut), t.card = 4 → (X i * b t).trace = miss i t := by
  obtain ⟨Y,_,hb,hm⟩ := pairing.coords
  let U := localSpan p a ⊔ extra a b
  have inc (i : Fin 8) : Y i ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    refine twoForms.detect (fun j => U.mkQ (Y j)) ?_ i
    intro s hs
    rw [← map_sum]
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    have ha : a s ∈ U := Submodule.mem_sup_left (local_mem a hs)
    have he : a s - ∑ j ∈ s, Y j ∈ U := Submodule.mem_sup_right (pairing.correction hb hm s hs.1)
    simpa using U.sub_mem ha he
  choose X hx E he eq using fun i => Submodule.mem_sup.mp (inc i)
  refine ⟨X,hx,fun i t ht => ?_⟩
  have heq := hb i t ht
  rwa [← eq i,Matrix.add_mul,trace_add,(he i).2 t ht,add_zero] at heq

/-- A common complementary sum on cuts detected by two independent forms is positive definite. -/
lemma bi_pd (pairing : Pair a b) (twoForms : Bi p) (rowFixed : FixedSum p a S) : S.PosDef := by
  obtain ⟨s,hs⟩ := twoForms.exists_good
  have ps : S.PosSemidef := by
    rw [← rowFixed s hs]
    exact (pairing.psdA s hs.1).add (pairing.psdA _ (card_compl8 hs.1))
  apply pd_of_kernel ps
  intro x hx
  by_contra xn
  have hk (t : Cut) (ht : Good p t) : a t *ᵥ x = 0 := by
    rw [← rowFixed t ht] at hx
    exact sum_kill (pairing.psdA t ht.1) (pairing.psdA _ (card_compl8 ht.1)) hx
  obtain ⟨X,hm,hb⟩ := pairing.bi_coords twoForms
  classical
  have hh (i : Fin 8) : X i *ᵥ x = 0 := by
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i)
    rw [← hg,sum_mulVec]
    exact sum_eq_zero fun j _ => by rw [smul_mulVec,hk _ j.property,smul_zero]
  have := kernel_bound X (fun i => pairing.sym (local_le _ _ (hm i))) x xn hh (independent hb)
  simp at this

end Pair
end
end NLA.Statements.PF01.Eight
