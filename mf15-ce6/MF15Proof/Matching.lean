import MF15Proof.EarlyRecovery

/-! Find covering return windows in a suffix starting at level two. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

def mates (W : Eight) (q a : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 8 → k ≠ q → k ≠ a →
    ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧ r ≠ q ∧ r ≠ a ∧ r ≠ k ∧ r+1 ≠ k ∧ k+1 ≠ r ∧ W.v r = W.v k

lemma separate (W : Eight) {k p r n : ℕ}
    (hk : k ≤ 8) (hp : p ≤ 8) (hr : r ≤ 8) (hpr : p ≠ r)
    (hkp : k ≠ p) (hkr : k ≠ r)
    (he : W.v r = W.v p) (hn : W.v n = W.v k) : n ≠ p ∧ n ≠ r := by
  have hh := W.neg r hr
  rw [he] at hh
  have hne : W.v k ≠ W.v p := by
    intro h
    have h' := W.neg k hk
    rw [h] at h'
    exact h'.not_ge (no_third W.ha W.hd W.hl W.hs (W.neg p hp) hh hpr k hkp.symm hkr.symm)
  exact ⟨fun e => hne (hn.symm.trans (congrArg W.v e)),
    fun e => hne (hn.symm.trans ((congrArg W.v e).trans he))⟩

namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma mateData {a : ℕ} (ha : 2 ≤ a) (hm : a ≤ 8) (hn : W.v a ∈ W.N 0) :
    3 ≤ a ∧ a ≠ q ∧ W.mates q a := by
  have hi : W.v 2 ∉ W.N 0 := by
    intro hx
    have hq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
    exact (W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
      (W.inN.mp hq) D.hq.ne 0 (by decide) (by have := D.hq; omega))
  have ha' : a ≠ 2 := by rintro rfl; contradiction
  have haq : a ≠ q := by rintro rfl; exact hi (D.he ▸ hn)
  refine ⟨by omega,haq,?_⟩
  intro k hk hkm hkq hka
  have hnk : W.v k ≠ W.v a := by
    intro e
    have h' := W.neg k hkm
    rw [e] at h'
    exact h'.not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hn) (W.neg a hm)
      (by omega) k (by omega) hka.symm)
  have hx := W.earlyFill D.card
    (mem_image_of_mem W.v (mem_Icc.mpr ⟨ha,hm⟩) : W.v a ∈ W.suffix 2)
    hn (W.v k) (mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,hkm⟩))
  obtain ⟨p,r,hpr,hp,hr⟩ := hx.2
  have hother : ∃ n, 2 ≤ n ∧ n ≤ 8 ∧ n ≠ k ∧ W.v n = W.v k := by
    rcases hp with ⟨hp,hp',ep⟩|⟨_,e⟩
    · rcases hr with ⟨hr,hr',er⟩|⟨_,e⟩
      · by_cases h : p = k
        · exact ⟨r,hr,hr',by omega,er⟩
        exact ⟨p,hp,hp',h,ep⟩
      contradiction
    contradiction
  obtain ⟨n,hn',hnm,hne,he⟩ := hother
  obtain ⟨hn2,hnq⟩ := W.separate hkm (by decide : 2 ≤ 8) D.hm D.hq.ne (by omega) hkq D.he he
  refine ⟨n,by omega,hnm,hnq,fun e => hnk (he.symm.trans (congrArg W.v e)),hne,?_,?_,he⟩
  · intro e
    exact W.different n (by omega) ((congrArg W.v e).trans he.symm)
  intro e
  exact W.different k (by omega) ((congrArg W.v e).trans he)

end Small

lemma earlyMark (W : Eight) {p r i L : ℕ} (he : W.v r = W.v p)
    (hp : L < p) (hr : p < r) (hm : r ≤ 8)
    (hw : (i ≤ p ∧ p < i+L) ∨ (i ≤ r ∧ r < i+L)) : W.lateIn i L := by
  rcases hw with h|h
  · exact ⟨p,mem_Ico.mpr h,p,r,hp,hr,hm,he,rfl⟩
  exact ⟨r,mem_Ico.mpr h,p,r,hp,hr,hm,he,he⟩

def ends (W : Eight) (q : ℕ) : Prop :=
  (q=4 ∧ W.v 5 = W.v 7 ∧ W.v 6 = W.v 8) ∨
  (q=8 ∧ W.v 4 = W.v 6 ∧ W.v 5 = W.v 7)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma match4 (D : W.Small R ρ 4) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (_hc : W.AllCost R)
    {a : ℕ} (ha : 3 ≤ a) (hm : a ≤ 8) (haq : a ≠ 4) (hn : W.v a ∈ W.N 0)
    (hpair : W.mates 4 a) (hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1)) :
    ¬W.cover (W.v a) ∧ W.ends 4 := by
  rcases (show a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 by omega) with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 7 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exact (D.nextDifferent hd (L:=2) (by decide) (by decide) hn hcov D.he).elim
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exact ⟨hnc,Or.inl ⟨rfl,e1.symm,e2.symm⟩⟩
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 5 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 7 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 7 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.afterCover hd (p:=3) (L:=4) (by decide) (by decide) (by decide) e1 hn hcov
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=3) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 6 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 7 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 7 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 7 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=4) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.later hd (p:=5) (L:=2) (by decide) (by decide) (by decide) e2
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=4) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=5) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
  · have hcov := hmode.resolve_right (fun h => (by decide : 7 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.short hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1 D.he (W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide))
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 8 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.short hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1 D.he (W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide))
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma match5 (D : W.Small R ρ 5) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {a : ℕ} (ha : 3 ≤ a) (hm : a ≤ 8) (haq : a ≠ 5) (hn : W.v a ∈ W.N 0)
    (hpair : W.mates 5 a) (hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1)) :
    ¬W.cover (W.v a) ∧ W.ends 5 := by
  rcases (show a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 7 ∨ a = 8 by omega) with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 7 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 7 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exact (D.cut hd hc (r:=7) (by decide) (by decide) e1
          (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e1 (by decide) (by decide) (by decide) (by decide)) D.he).elim
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exact (D.exclude hd h2 (p:=2) (L:=3) le_rfl (by decide) (by decide) D.he
        (by intro i hi hj; have : i = 2 := le_antisymm hj hi; subst i; exact W.earlyMark (i:=2) (L:=3) e1 (by decide) (by decide) (by decide) (by decide))).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 4 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 7 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 7 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exact (D.nextDifferent hd (L:=3) (by decide) (by decide) hn hcov D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 6 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 7 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exact (D.cut hd hc (r:=8) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exact (D.cut hd hc (r:=7) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
  · have hcov := hmode.resolve_right (fun h => (by decide : 7 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exact (D.cut hd hc (r:=8) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exact (D.cut hd hc (r:=6) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
  · have hcov := hmode.resolve_right (fun h => (by decide : 8 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exact (D.cut hd hc (r:=7) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exact (D.cut hd hc (r:=6) (by decide) (by decide) e2
        (L:=3) (by decide) (by decide) (W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma match6 (D : W.Small R ρ 6) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {a : ℕ} (ha : 3 ≤ a) (hm : a ≤ 8) (haq : a ≠ 6) (hn : W.v a ∈ W.N 0)
    (hpair : W.mates 6 a) (hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1)) :
    ¬W.cover (W.v a) ∧ W.ends 6 := by
  rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7 ∨ a = 8 by omega) with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 7 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exact (D.cut hd hc (r:=7) (by decide) (by decide) e1
          (L:=4) (by decide) (by decide) (W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exact (D.exclude hd h2 (p:=2) (L:=4) le_rfl (by decide) (by decide) D.he
        (by intro i hi hj; have : i = 2 := le_antisymm hj hi; subst i; exact W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide))).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exact (D.cut hd hc (r:=8) (by decide) (by decide) e1
          (L:=4) (by decide) (by decide) (W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)) D.he).elim
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exact (D.exclude hd h2 (p:=2) (L:=4) le_rfl (by decide) (by decide) D.he
        (by intro i hi hj; have : i = 2 := le_antisymm hj hi; subst i; exact W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide))).elim
  · have hcov := hmode.resolve_right (fun h => (by decide : 4 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 7 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 7 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 7 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=4) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=4) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.later hd (p:=5) (L:=2) (by decide) (by decide) (by decide) e2
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=4) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=5) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
  · have hcov := hmode.resolve_right (fun h => (by decide : 5 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 7 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exact (D.nextDifferent hd (L:=4) (by decide) (by decide) hn hcov D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exact (D.nextDifferent hd (L:=4) (by decide) (by decide) hn hcov D.he).elim
  · have hcov := hmode.resolve_right (fun h => (by decide : 7 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 8 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 7 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma match7 (D : W.Small R ρ 7) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (_hc : W.AllCost R)
    {a : ℕ} (ha : 3 ≤ a) (hm : a ≤ 8) (haq : a ≠ 7) (hn : W.v a ∈ W.N 0)
    (hpair : W.mates 7 a) (hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1)) :
    ¬W.cover (W.v a) ∧ W.ends 7 := by
  rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 8 by omega) with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exfalso
        apply D.afterCover hd (p:=4) (L:=2) (by decide) (by decide) (by decide) e1 hn hcov
        intro i hi hj
        interval_cases i
        · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
        · exact W.earlyMark (i:=4) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exfalso
      apply D.later hd (p:=5) (L:=3) (by decide) (by decide) (by decide) e2
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=3) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=3) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=4) (L:=3) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=5) (L:=3) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 4 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 ∨ r = 8 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.afterCover hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1 hn hcov
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 5 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exfalso
      apply D.later hd (p:=4) (L:=2) (by decide) (by decide) (by decide) e2
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=4) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
  · have hcov := hmode.resolve_right (fun h => (by decide : 6 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 8 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 8 by omega) with rfl
      exact (D.nextDifferent hd (L:=5) (by decide) (by decide) hn hcov D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 8 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ}

set_option maxHeartbeats 1000000 in
lemma match8 (D : W.Small R ρ 8) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (_hc : W.AllCost R)
    {a : ℕ} (ha : 3 ≤ a) (hm : a ≤ 8) (haq : a ≠ 8) (hn : W.v a ∈ W.N 0)
    (hpair : W.mates 8 a) (hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1)) :
    ¬W.cover (W.v a) ∧ W.ends 8 := by
  rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      by_cases hcov : W.cover (W.v 3)
      · exfalso
        apply D.afterCover hd (p:=4) (L:=2) (by decide) (by decide) (by decide) e1 hn hcov
        intro i hi hj
        interval_cases i
        · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
        · exact W.earlyMark (i:=4) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      have hnc := hcov
      have h2 := (hmode.resolve_left hcov).2
      exact ⟨hnc,Or.inr ⟨rfl,e1.symm,e2.symm⟩⟩
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 4 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl|rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 6 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 6 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.afterCover hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1 hn hcov
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 5 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 5 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 5 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 6 ∨ r = 7 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=3) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=3) e2 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exfalso
      apply D.later hd (p:=4) (L:=2) (by decide) (by decide) (by decide) e2
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=4) (L:=2) e2 (by decide) (by decide) (by decide) (by decide)
  · have hcov := hmode.resolve_right (fun h => (by decide : 6 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 7 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 7 by omega) with rfl
      exfalso
      apply D.later hd (p:=3) (L:=2) (by decide) (by decide) (by decide) e1
      intro i hi hj
      interval_cases i
      · exact W.earlyMark (i:=2) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
      · exact W.earlyMark (i:=3) (L:=2) e1 (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega
  · have hcov := hmode.resolve_right (fun h => (by decide : 7 ≠ 3) h.1)
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5,hr6,hr7,e1⟩ := hpair 3 (by decide) (by decide) (by decide) (by decide)
    rcases (show r = 5 ∨ r = 6 by omega) with rfl|rfl
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      rcases (show l = 6 by omega) with rfl
      exact (D.nextDifferent hd (L:=6) (by decide) (by decide) hn hcov D.he).elim
    · obtain ⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7,e2⟩ := hpair 4 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hl8,hl9⟩ := W.separate (by decide : 4 ≤ 8) (by decide) (by decide) (by decide) (by decide) (by decide) e1 e2
      omega

end Small
end NLA.Statements.MF15.Eight
