import MF15Proof.LayoutEstimates

/-! Exclude the remaining layouts by explicit cases on membership in negative layers. -/

namespace NLA.Statements.MF15.Eight.Layout
open Finset Matrix
variable {W : Eight} {z y a b c t e x : Fin 6}
variable (F : W.Layout a b c t e x) (D : W.Tiny z y)
include F D

/- The six rows are a,b,c,t,e,x. A hypothesis like he4 records the answer
to the question whether e dips at 4. A suffix Y or N in a lemma name
records the successive yes/no answers on the path from closeLayout.
Only actual membership tests and matrix inequalities enter this proof. -/

omit D
lemma onlyX (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∈ W.N k) :
    W.N k = {x} :=
  one (F.into k {x} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun h => (he
      h).elim) (fun _ => (mem_singleton.mpr rfl))) hx

lemma withinAB (k : ℕ) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k ⊆ {a,b} :=
  (F.into k {a,b} (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc
      h).elim) (fun h => (ht h).elim) (fun h => (he h).elim) (fun h => (hx h).elim))

lemma returnsC (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N q) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k)
    :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => hc) (fun h => (ht h).elim) (fun h => (he h).elim)
      (fun h => (hx h).elim))

lemma withinB (k : ℕ) (ha : a ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k ⊆ {b} :=
  (F.into k {b} (fun h => (ha h).elim) (fun _ => (mem_singleton.mpr rfl)) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun h
      => (he h).elim) (fun h => (hx h).elim))

lemma returnsBT (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N q) (hc : c ∉ W.N k) (ht : t ∈ W.N q) (he : e ∉ W.N k) (hx : x ∉ W.N
    k) :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun _ => hb) (fun h => (hc h).elim) (fun _ => ht) (fun h => (he h).elim) (fun h =>
      (hx h).elim))

lemma onlyBT (k : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {b,t} :=
  two (F.into k {b,t} (fun h => (ha h).elim) (fun _ => (mem_insert_self _ _)) (fun h => (hc h).elim) (fun _ =>
      (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (he h).elim) (fun h => (hx h).elim)) hb ht

lemma onlyB (k : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {b} :=
  one (F.into k {b} (fun h => (ha h).elim) (fun _ => (mem_singleton.mpr rfl)) (fun h => (hc h).elim) (fun h => (ht h).elim)
      (fun h => (he h).elim) (fun h => (hx h).elim)) hb

lemma onlyC (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {c} :=
  one (F.into k {c} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => (mem_singleton.mpr rfl)) (fun h => (ht h).elim)
      (fun h => (he h).elim) (fun h => (hx h).elim)) hc

lemma returnsX (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∈ W.N q)
    :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun h => (he
      h).elim) (fun _ => hx))

lemma onlyT (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {t} :=
  one (F.into k {t} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun _ => (mem_singleton.mpr rfl))
      (fun h => (he h).elim) (fun h => (hx h).elim)) ht

lemma returnsT (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N q) (he : e ∉ W.N k) (hx : x ∉ W.N k)
    :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun _ => ht) (fun h => (he h).elim)
      (fun h => (hx h).elim))

lemma onlyTB (k : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {t,b} :=
  two (F.into k {t,b} (fun h => (ha h).elim) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc h).elim)
      (fun _ => (mem_insert_self _ _)) (fun h => (he h).elim) (fun h => (hx h).elim)) ht hb

lemma onlyA (k : ℕ) (ha : a ∈ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {a} :=
  one (F.into k {a} (fun _ => (mem_singleton.mpr rfl)) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun h => (ht h).elim)
      (fun h => (he h).elim) (fun h => (hx h).elim)) ha

lemma onlyE (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∈ W.N k) (hx : x ∉ W.N k) :
    W.N k = {e} :=
  one (F.into k {e} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun _ =>
      (mem_singleton.mpr rfl)) (fun h => (hx h).elim)) he

lemma returnsE (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∈ W.N q) (hx : x ∉ W.N k)
    :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun _ => he)
      (fun h => (hx h).elim))

lemma returnsB (k q : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N q) (hc : c ∉ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k)
    :
    W.N k ⊆ (W.N q) :=
  (F.into k (W.N q) (fun h => (ha h).elim) (fun _ => hb) (fun h => (hc h).elim) (fun h => (ht h).elim) (fun h => (he h).elim)
      (fun h => (hx h).elim))

lemma onlyEC (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∉ W.N k) (he : e ∈ W.N k) (hx : x ∉ W.N k) :
    W.N k = {e,c} :=
  two (F.into k {e,c} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl)))
      (fun h => (ht h).elim) (fun _ => (mem_insert_self _ _)) (fun h => (hx h).elim)) he hc

lemma onlyCT (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {c,t} :=
  two (F.into k {c,t} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => (mem_insert_self _ _)) (fun _ =>
      (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (he h).elim) (fun h => (hx h).elim)) hc ht

lemma onlyAC (k : ℕ) (ha : a ∈ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {a,c} :=
  two (F.into k {a,c} (fun _ => (mem_insert_self _ _)) (fun h => (hb h).elim) (fun _ => (mem_insert_of_mem (mem_singleton.mpr
      rfl))) (fun h => (ht h).elim) (fun h => (he h).elim) (fun h => (hx h).elim)) ha hc

lemma onlyTC (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {t,c} :=
  two (F.into k {t,c} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl)))
      (fun _ => (mem_insert_self _ _)) (fun h => (he h).elim) (fun h => (hx h).elim)) ht hc

lemma onlyBC (k : ℕ) (ha : a ∉ W.N k) (hb : b ∈ W.N k) (hc : c ∈ W.N k) (ht : t ∉ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {b,c} :=
  two (F.into k {b,c} (fun h => (ha h).elim) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr
      rfl))) (fun h => (ht h).elim) (fun h => (he h).elim) (fun h => (hx h).elim)) hb hc

lemma onlyAT (k : ℕ) (ha : a ∈ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N k) (he : e ∉ W.N k) (hx : x ∉ W.N k) :
    W.N k = {a,t} :=
  two (F.into k {a,t} (fun _ => (mem_insert_self _ _)) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun _ =>
      (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (he h).elim) (fun h => (hx h).elim)) ha ht

lemma onlyCE (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∈ W.N k) (ht : t ∉ W.N k) (he : e ∈ W.N k) (hx : x ∉ W.N k) :
    W.N k = {c,e} :=
  two (F.into k {c,e} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun _ => (mem_insert_self _ _)) (fun h => (ht h).elim)
      (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hx h).elim)) hc he

lemma onlyTE (k : ℕ) (ha : a ∉ W.N k) (hb : b ∉ W.N k) (hc : c ∉ W.N k) (ht : t ∈ W.N k) (he : e ∈ W.N k) (hx : x ∉ W.N k) :
    W.N k = {t,e} :=
  two (F.into k {t,e} (fun h => (ha h).elim) (fun h => (hb h).elim) (fun h => (hc h).elim) (fun _ => (mem_insert_self _ _))
      (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hx h).elim)) ht he

include D

lemma closeYYYNNYN (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4)
    (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3) (hc4 : c ∉ W.N
    4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht0 : t ∉ W.N 0) (ht1 : t ∈ W.N 1) (ht2 : t ∉ W.N 2) (ht5 : t ∉
    W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x
    ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∈ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate
    : W.lateSlot c) : False := by
  have ht3 : t ∉ W.N 3 := fun ht3 => by
    have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hh := (F.avoids 2 hc2 he2 hx2)
    exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _
        _)) hd (m:=0) (fun k hk hk2 => by
      rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
      · exact hE k hk h
      exact hh)).1 ht1 ht3
  by_cases he3 : e ∈ W.N 3
  · have he4 : e ∉ W.N 4 := fun he4 => W.near he3 he4
    have he5 : e ∉ W.N 5 := fun he5 => W.thirdBan he3 he5 (by decide) (by decide : 7 ≠ 3) (by decide) he7
    have hFresh : t ∉ W.freshUnion := fun hFresh => by
      have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
      exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
            (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he1 (mem_inter.mp h).2).elim) (fun h => (hx3 (mem_inter.mp
            h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr
    have ht4 : t ∉ W.N 4 := fun ht4 => hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have hb2 : b ∈ W.N 2 := Classical.byContradiction fun hb2 => by
      have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd
          (m:=1) hE (F.onlyA 2 ha2 hb2 hc2 ht2 he2 hx2)
      exact hK.2 2 (.inr rfl) (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
    have hb3 : b ∉ W.N 3 := fun hb3 => W.near hb2 hb3
    have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨3,7,by decide,by decide,he3,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
    have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
        (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=1) hE (F.onlyE 3 ha3 hb3 hc3
        ht3 he3 hx3) (q:=7) (by decide) (by decide) he7
    exact hh.2 1 (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
  · have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
    have ht4 : t ∉ W.N 4 := fun ht4 => F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
    have he4 : e ∈ W.N 4 := Classical.byContradiction fun he4 => by
      have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by
          decide) (by decide) hx6
      exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
    have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hh := (F.avoids 2 hc2 he2 hx2)
    exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
      rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
      · exact hE k hk h
      exact hh)).1 hb1 hb3

lemma closeYYYNNY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5)
    (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N
    3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht1 : t ∈ W.N 1) (ht5 : t ∉ W.N 5) (he0 : e ∉
    W.N 0) (he1 : e ∉ W.N 1) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x
    ∉ W.N 3) (hx4 : x ∈ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have ht0 : t ∉ W.N 0 := fun ht0 => W.near ht0 ht1
  have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
  by_cases he2 : e ∈ W.N 2
  · have he3 : e ∉ W.N 3 := fun he3 => W.near he2 he3
    have he4 : e ∉ W.N 4 := fun he4 => W.thirdBan he2 he4 (by decide) (by decide : 7 ≠ 2) (by decide) he7
    have he5 : e ∉ W.N 5 := fun he5 => W.thirdBan he2 he5 (by decide) (by decide : 7 ≠ 2) (by decide) he7
    by_cases hb3 : b ∈ W.N 3
    · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
      have ht3 : t ∉ W.N 3 := fun ht3 => by
        have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have ha := F.apart (j:=e) (fun h => (hc2 h).elim) (fun _ => rfl) (fun h => (hx2 h).elim)
        exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_self _ _)) hd (between (F.avoids 0 hc0 he0
            hx0) (F.avoids 1 hc1 he1 hx1)) ha he2 (.inl ⟨7,by decide,he7⟩) (F.returnsBT 1 3 ha1 hb3 hc1 ht3 he1 hx1)
      have ht4 : t ∉ W.N 4 := fun ht4 => F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have ha := F.apart (j:=e) (fun h => (hc2 h).elim) (fun _ => rfl) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_self _ _)) hd (between (F.avoids 0
          hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha he2 (.inl ⟨7,by decide,he7⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyB
          3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=6) (by decide) hx6
      exact hr.1 (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
    · have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
      have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
        have h1 := (F.onlyT 1 ha1 hb1 hc1 ht1 he1 hx1)
        exact W.keepFour D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (fun i hi => (between (F.avoids 0 hc0 he0 hx0) (F.avoids
            1 hc1 he1 hx1)) i (Nat.zero_le _) hi) (by rw [h1]; simp) (F.returnsT 3 1 ha3 hb3 hc3 ht1 he3 hx3) (.inl (F.returnsX 4 6
            ha4 hb4 hc4 ht4 he4 hx6))
      have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have ha := F.apart (j:=e) (fun h => (hc2 h).elim) (fun _ => rfl) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_self _ _)) hd (between (F.avoids 0
          hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha he2 (.inl ⟨7,by decide,he7⟩) F.bt.symm (F.onlyTB 1 ha1 hb1 hc1 ht1 he1 hx1)
          (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=6) (by decide) hx6
      exact hr.1 (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
  · exact F.closeYYYNNYN D ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht0 ht1 ht2 ht5 he0 he1 he2 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate

lemma closeYYYNNN (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5)
    (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N
    3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht1 : t ∉ W.N 1) (ht5 : t ∉ W.N 5) (he0 : e ∉
    W.N 0) (he1 : e ∉ W.N 1) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x
    ∉ W.N 3) (hx4 : x ∈ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
  have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb1 hb2
  have hb3 : b ∉ W.N 3 := fun hb3 => by
    have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd
        (m:=0) hE (F.onlyB 1 ha1 hb1 hc1 ht1 he1 hx1)
    exact hK.1 hb3
  by_cases he3 : e ∈ W.N 3
  · have he2 : e ∉ W.N 2 := fun he2 => W.near he2 he3
    have he4 : e ∉ W.N 4 := fun he4 => W.near he3 he4
    have he5 : e ∉ W.N 5 := fun he5 => W.thirdBan he3 he5 (by decide) (by decide : 7 ≠ 3) (by decide) he7
    by_cases ht4 : t ∈ W.N 4
    · have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
        exact F.base D hFresh (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 1 hc1 ht1 he1 hx1)
      have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
      exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
            (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he1 (mem_inter.mp h).2).elim) (fun h => (hx3 (mem_inter.mp
            h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr
    · have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
        have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd
            (m:=1) hE (F.onlyA 2 ha2 hb2 hc2 ht2 he2 hx2)
        exact hK.2 2 (.inr rfl) (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht2 ht3
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨3,7,by decide,by decide,he3,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=1) hE (F.onlyE 3 ha3 hb3 hc3
          ht3 he3 hx3) (q:=7) (by decide) (by decide) he7
      exact hh.2 1 (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
  · have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
    have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (fresh (W:=W) (i:=t) (k:=1) (by decide) ht3 ht1)
    have he4 : e ∈ W.N 4 := Classical.byContradiction fun he4 => by
      exact F.branch D (.inl hLate) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3) ht1 (i:=c) (mem_insert_self _ _) (p:=5) (q:=8) (by decide)
          (by decide) hc5 hc8 (.inl (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6))
    have he5 : e ∉ W.N 5 := fun he5 => W.near he4 he5
    have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he4 (by decide) (by decide : 7 ≠ 2) (by decide) he7
    have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
    exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
      (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
          (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
          (fun h => (ht1 (mem_inter.mp h).2).elim) (fun h => (he3 (mem_inter.mp h).1).elim) (fun h => (hx3 (mem_inter.mp
          h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr

lemma closeYYY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4
    : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3)
    (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he7 : e ∈ W.N 7) (hx4 : x ∈ W.N
    4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hx3 : x ∉ W.N 3 := fun hx3 => W.near hx3 hx4
  have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx4 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
  have hx1 : x ∉ W.N 1 := fun hx1 => W.thirdBan hx1 hx4 (by decide) (by decide : 6 ≠ 1) (by decide) hx6
  have hx2 : x ∉ W.N 2 := fun hx2 => W.thirdBan hx2 hx4 (by decide) (by decide : 6 ≠ 2) (by decide) hx6
  by_cases he1 : e ∈ W.N 1
  · have he0 : e ∉ W.N 0 := fun he0 => W.near he0 he1
    have he2 : e ∉ W.N 2 := fun he2 => W.near he1 he2
    have he3 : e ∉ W.N 3 := fun he3 => W.thirdBan he1 he3 (by decide) (by decide : 7 ≠ 1) (by decide) he7
    have he4 : e ∉ W.N 4 := fun he4 => W.thirdBan he1 he4 (by decide) (by decide : 7 ≠ 1) (by decide) he7
    have he5 : e ∉ W.N 5 := fun he5 => W.thirdBan he1 he5 (by decide) (by decide : 7 ≠ 1) (by decide) he7
    have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by
          decide) (by decide) hx6
      exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
    have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
      exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
    have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht0 ht1
    have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
    exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
      (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
          (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
          (fun h => (ht1 (mem_inter.mp h).2).elim) (fun h => (he3 (mem_inter.mp h).1).elim) (fun h => (hx3 (mem_inter.mp
          h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr
  · by_cases he0 : e ∈ W.N 0
    · have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he0 he2 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have he3 : e ∉ W.N 3 := fun he3 => W.thirdBan he0 he3 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have he4 : e ∉ W.N 4 := fun he4 => W.thirdBan he0 he4 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have he5 : e ∉ W.N 5 := fun he5 => W.thirdBan he0 he5 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
        have hd := F.twice (j:=e) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inl rfl) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
        have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by
            decide) (by decide) hx6
        exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
            (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
        have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
        exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
              (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
              (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he1 (mem_inter.mp h).2).elim) (fun h => (hx3 (mem_inter.mp
              h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr
      have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
      have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
          (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
          (mem_inter.mp h).1).elim) i)
    · by_cases ht1 : t ∈ W.N 1
      · exact F.closeYYYNNY D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht1 ht5 he0 he1 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate
      · exact F.closeYYYNNN D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht1 ht5 he0 he1 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate

lemma closeYYNYYY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5)
    (hb1 : b ∈ W.N 1) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N
    2) (hc3 : c ∉ W.N 3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he0 : e ∉
    W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∈ W.N 4) (he7 : e ∈ W.N 7) (hx0 : x
    ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∈ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 :
    x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb1 hb2
  have hb3 : b ∉ W.N 3 := fun hb3 => by
    have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hh := (F.avoids 2 hc2 he2 hx2)
    exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
      rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
      · exact hE k hk h
      exact hh)).1 hb1 hb3
  by_cases ht2 : t ∈ W.N 2
  · have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
    have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht2 ht3
    have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      exact (W.slideEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=0) (by decide) hE (F.onlyB 1
          ha1 hb1 hc1 ht1 he1 hx1) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) (F.onlyX 3 ha3 hb3 hc3 ht3 he3
          hx3)).2 (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
    have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (fresh (W:=W) (i:=t) (k:=0) (by decide) ht2 ht0)
    exact F.base D hFresh (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 1 hc1 ht1 he1 hx1)
  · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      exact (W.slideEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=1) (by decide) hE (F.onlyA 2
          ha2 hb2 hc2 ht2 he2 hx2) (mem_insert_of_mem (mem_insert_self _ _)) (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4)).2 (F.returnsE 4 7
          ha4 hb4 hc4 ht4 he7 hx4)
    have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have hr := (F.returnsX 3 6 ha3 hb3 hc3 ht3 he3 hx6)
    exact F.turn D hFresh (m:=1) (p:=3) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
      (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
          (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
          (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he3 (mem_inter.mp h).1).elim) (fun h => (hx1 (mem_inter.mp
          h).2).elim) i) (F.each (P:=fun j => j ∈ W.N 5 → ∃ q, 5 < q ∧ j ∈ W.N q) (fun h => (ha5 h).elim) (fun h => (hb5 h).elim)
          (fun _ => ⟨8,by decide,hc8⟩) (fun h => (ht5 h).elim) (fun _ => ⟨7,by decide,he7⟩) (fun h => (hx5 h).elim)) hr

lemma closeYYNYNY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4)
    (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3) (hc4 : c ∉ W.N
    4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉
    W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∈ W.N 4) (he5 : e ∉ W.N 5) (he7 : e ∈ W.N 7) (hx2 : x ∈ W.N 2) (hx3 : x
    ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hx1 : x ∉ W.N 1 := fun hx1 => W.near hx1 hx2
  have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx2 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
  by_cases ht3 : t ∈ W.N 3
  · have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
    have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
    have hb3 : b ∉ W.N 3 := fun hb3 => by
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
      exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd (between
          (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) (F.returnsBT 1 3 ha1 hb3 hc1 ht3 he1
          hx1)
    by_cases ht1 : t ∈ W.N 1
    · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
        have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
            (mem_singleton.mpr rfl))) hd (m:=0) hE (F.onlyT 1 ha1 hb1 hc1 ht1 he1 hx1)
        exact hK.1 ht3
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd
          (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) F.bt.symm (F.onlyTB 1 ha1 hb1
          hc1 ht1 he1 hx1) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=7) (by decide) he7
      exact hr.2.2.2 hc8 he7
    · have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (fresh (W:=W) (i:=t) (k:=1) (by decide) ht3 ht1)
      have hr := (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
      exact F.turn D hFresh (m:=0) (p:=4) (L:=3) (r:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 1 hc1 ht1 he1 hx1) (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).1).elim)
            (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx0 (mem_inter.mp
            h).2).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
  · have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
    by_cases ht4 : t ∈ W.N 4
    · have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
        exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht0 ht1
      have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc0
          (mem_inter.mp h).2).elim) (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx0
          (mem_inter.mp h).2).elim) i)
    · have ht1 : t ∈ W.N 1 := Classical.byContradiction fun ht1 => by
        have h1 := (F.onlyB 1 ha1 hb1 hc1 ht1 he1 hx1)
        exact W.keepFour D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (fun i hi => (between (F.avoids 0 hc0 he0 hx0) (F.avoids
            1 hc1 he1 hx1)) i (Nat.zero_le _) hi) (by rw [h1]; simp) (F.returnsB 3 1 ha3 hb1 hc3 ht3 he3 hx3) (.inr (F.returnsE 4 7
            ha4 hb4 hc4 ht4 he7 hx4))
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd
          (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1
          ht1 he1 hx1) (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=7) (by decide) he7
      exact hr.2.2.2 hc8 he7

lemma closeYYNY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4
    : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3)
    (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he4 : e ∈ W.N 4) (he7 : e ∈ W.N
    7) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have he3 : e ∉ W.N 3 := fun he3 => W.near he3 he4
  have he5 : e ∉ W.N 5 := fun he5 => W.near he4 he5
  have he0 : e ∉ W.N 0 := fun he0 => W.thirdBan he0 he4 (by decide) (by decide : 7 ≠ 0) (by decide) he7
  have he1 : e ∉ W.N 1 := fun he1 => W.thirdBan he1 he4 (by decide) (by decide : 7 ≠ 1) (by decide) he7
  have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he4 (by decide) (by decide : 7 ≠ 2) (by decide) he7
  by_cases hx3 : x ∈ W.N 3
  · have hx2 : x ∉ W.N 2 := fun hx2 => W.near hx2 hx3
    have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx3 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
    have hx1 : x ∉ W.N 1 := fun hx1 => W.thirdBan hx1 hx3 (by decide) (by decide : 6 ≠ 1) (by decide) hx6
    by_cases hb1 : b ∈ W.N 1
    · exact F.closeYYNYYY D ha1 ha2 ha3 ha4 ha5 hb1 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he0 he1 he2 he3 he4 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate
    · have ht1 : t ∈ W.N 1 := Classical.byContradiction fun ht1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
      have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
      have hb3 : b ∉ W.N 3 := fun hb3 => hb1 (F.noFresh (k:=1) (by decide) hb3)
      have ht3 : t ∉ W.N 3 := fun ht3 => by
        have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
            (mem_singleton.mpr rfl))) hd (m:=0) hE (F.onlyT 1 ha1 hb1 hc1 ht1 he1 hx1)
        exact hK.1 ht3
      have hFresh : t ∉ W.freshUnion := fun hFresh => by
        have hr := (F.returnsX 3 6 ha3 hb3 hc3 ht3 he3 hx6)
        exact F.turn D hFresh (m:=1) (p:=3) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
              (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
              (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he3 (mem_inter.mp h).1).elim) (fun h => (hx1 (mem_inter.mp
              h).2).elim) i) (F.each (P:=fun j => j ∈ W.N 5 → ∃ q, 5 < q ∧ j ∈ W.N q) (fun h => (ha5 h).elim) (fun h => (hb5 h).elim)
              (fun _ => ⟨8,by decide,hc8⟩) (fun h => (ht5 h).elim) (fun _ => ⟨7,by decide,he7⟩) (fun h => (hx5 h).elim)) hr
      have ht4 : t ∉ W.N 4 := fun ht4 => hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      exact (W.slideEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=0) (by decide) hE (F.onlyT 1
          ha1 hb1 hc1 ht1 he1 hx1) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) (F.onlyX 3 ha3 hb3 hc3 ht3 he3
          hx3)).2 (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
  · by_cases hx2 : x ∈ W.N 2
    · exact F.closeYYNYNY D ha1 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he0 he1 he2 he3 he4 he5 he7 hx2 hx3 hx4 hx5 hx6 hLate
    · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
        have hd := F.twice (j:=x) (.inr ⟨5,8,by decide,by decide,hc5,hc8⟩) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
        exact W.netEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) hE (F.onlyE 4 ha4 hb4 hc4 ht4 he4
            hx4) he7
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
        have hr := (F.returnsC 5 8 ha5 hb5 hc8 ht5 he5 hx5)
        exact F.turn D hFresh (m:=1) (p:=5) (L:=3) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (F.withinAB 2 hc2 ht2 he2 hx2) (fun i => F.each (P:=fun j => j ∈ W.N 3 ∩ W.N 1 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
              (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc3 (mem_inter.mp h).1).elim)
              (fun h => (ht3 (mem_inter.mp h).1).elim) (fun h => (he1 (mem_inter.mp h).2).elim) (fun h => (hx3 (mem_inter.mp
              h).1).elim) i) (fun _ hi => ⟨8,by decide,hr hi⟩) hr
      have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
      have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      have hx0 : x ∈ W.N 0 := Classical.byContradiction fun hx0 => by
        exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have hx1 : x ∉ W.N 1 := fun hx1 => W.near hx0 hx1
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
          (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
          (mem_inter.mp h).1).elim) i)

lemma closeYNYNNYNN (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4)
    (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N
    8) (ht0 : t ∉ W.N 0) (ht1 : t ∈ W.N 1) (ht2 : t ∉ W.N 2) (ht3 : t ∉ W.N 3) (ht5 : t ∉ W.N 5) (he0 : e ∉
    W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he7 : e
    ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∈ W.N 4) (hx5 :
    x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  by_cases hc3 : c ∈ W.N 3
  · have hc4 : c ∉ W.N 4 := fun hc4 => W.near hc3 hc4
    have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => by
      have hd := F.twice (j:=x) (.inr ⟨3,8,by decide,by decide,hc3,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=1) hE (F.onlyC 3 ha3 hb3 hc3
          ht3 he3 hx3) (q:=8) (by decide) (by decide) hc8
      exact hh.2 2 (by decide) (by decide) (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
    have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb2 hb3
    have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=1) hE (F.onlyA 2
          ha2 hb2 hc2 ht2 he2 hx2)
      exact hK.2 2 (.inr rfl) (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have h0 := (F.avoids 0 hc0 he0 hx0)
    have h1 := (F.avoids 1 hc1 he1 hx1)
    have h2 := (F.avoids 2 hc2 he2 hx2)
    exact F.few D hFresh hLate ht1 hb3 (fun k hk => by interval_cases k <;> assumption)
  · have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
    have ht4 : t ∉ W.N 4 := fun ht4 => F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
    have hc4 : c ∈ W.N 4 := Classical.byContradiction fun hc4 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_self _ _) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by decide) (by decide)
          hx6
      exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
    have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hh := (F.avoids 2 hc2 he2 hx2)
    exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
      rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
      · exact hE k hk h
      exact hh)).1 hb1 hb3

lemma closeYNYNNY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5)
    (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N
    8) (ht1 : t ∈ W.N 1) (ht5 : t ∉ W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉
    W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x
    ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∈ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) :
    False := by
  have ht0 : t ∉ W.N 0 := fun ht0 => W.near ht0 ht1
  have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
  by_cases hc2 : c ∈ W.N 2
  · have hc3 : c ∉ W.N 3 := fun hc3 => W.near hc2 hc3
    have hc4 : c ∉ W.N 4 := fun hc4 => W.thirdBan hc2 hc4 (by decide) (by decide : 8 ≠ 2) (by decide) hc8
    by_cases ht3 : t ∈ W.N 3
    · have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
      have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=0) hE (F.onlyT 1
            ha1 hb1 hc1 ht1 he1 hx1)
        exact hK.1 ht3
      have hb3 : b ∉ W.N 3 := fun hb3 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
        exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
            he1 hx1)) ha hc2 (.inl ⟨8,by decide,hc8⟩) (F.returnsBT 1 3 ha1 hb3 hc1 ht3 he1 hx1)
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
          (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inl ⟨8,by decide,hc8⟩) F.bt.symm (F.onlyTB 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyT 3 ha3
          hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=6) (by decide) hx6
      exact hr.1 (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
    · have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
      have ht4 : t ∉ W.N 4 := fun ht4 => F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
          (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inl ⟨8,by decide,hc8⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyB 3 ha3 hb3 hc3
          ht3 he3 hx3)
      have hr := hl.2 (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=6) (by decide) hx6
      exact hr.1 (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
  · by_cases ht3 : t ∈ W.N 3
    · have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
      have hc4 : c ∉ W.N 4 := fun hc4 => by
        have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hh := (F.avoids 2 hc2 he2 hx2)
        exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
            (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
          rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
          · exact hE k hk h
          exact hh)).1 ht1 ht3
      have hb2 : b ∈ W.N 2 := Classical.byContradiction fun hb2 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=1) hE (F.onlyA 2
            ha2 hb2 hc2 ht2 he2 hx2)
        exact hK.2 2 (.inr rfl) (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
      have hb1 : b ∉ W.N 1 := fun hb1 => W.near hb1 hb2
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=0) hE (F.onlyT 1
          ha1 hb1 hc1 ht1 he1 hx1)
      exact hK.1 ht3
    · exact F.closeYNYNNYNN D ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc5 hc8 ht0 ht1 ht2 ht3 ht5 he0 he1 he2 he3 he4 he5 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate

lemma closeYNYN (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4
    : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc1 : c ∉ W.N 1) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5)
    (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N
    5) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∈
    W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  by_cases hc0 : c ∈ W.N 0
  · have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc0 hc2 (by decide) (by decide : 8 ≠ 0) (by decide) hc8
    have hc3 : c ∉ W.N 3 := fun hc3 => W.thirdBan hc0 hc3 (by decide) (by decide : 8 ≠ 0) (by decide) hc8
    have hc4 : c ∉ W.N 4 := fun hc4 => W.thirdBan hc0 hc4 (by decide) (by decide : 8 ≠ 0) (by decide) hc8
    have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
      have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_self _ _) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by decide) (by decide)
          hx6
      exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
    have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
    have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
      have hr := (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
      exact F.turn D hFresh (m:=2) (p:=5) (L:=2) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 3 hc3 ht3 he3 hx3) (fun i => F.each (P:=fun j => j ∈ W.N 4 ∩ W.N 2 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).2).elim)
            (fun h => (ht2 (mem_inter.mp h).2).elim) (fun h => (he4 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
            h).2).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
    have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
    have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
        Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
        (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
        (mem_inter.mp h).1).elim) i)
  · by_cases ht1 : t ∈ W.N 1
    · exact F.closeYNYNNY D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc5 hc8 ht1 ht5 he0 he1 he2 he3 he4 he5 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate
    · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
      have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb1 hb2
      have hb3 : b ∉ W.N 3 := fun hb3 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=0) hE (F.onlyB 1
            ha1 hb1 hc1 ht1 he1 hx1)
        exact hK.1 hb3
      by_cases hc3 : c ∈ W.N 3
      · have hc2 : c ∉ W.N 2 := fun hc2 => W.near hc2 hc3
        have hc4 : c ∉ W.N 4 := fun hc4 => W.near hc3 hc4
        have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => by
          have hd := F.twice (j:=x) (.inr ⟨3,8,by decide,by decide,hc3,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
          have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
          have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
              (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=1) hE (F.onlyC 3 ha3 hb3 hc3
              ht3 he3 hx3) (q:=8) (by decide) (by decide) hc8
          exact hh.2 2 (by decide) (by decide) (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
        have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
        have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=1) hE (F.onlyA 2
            ha2 hb2 hc2 ht2 he2 hx2)
        exact hK.2 2 (.inr rfl) (by decide) (by decide) (F.returnsX 4 6 ha4 hb4 hc4 ht4 he4 hx6)
      · have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
        exact F.branch D (.inl hLate) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3) ht1 (i:=e) (mem_insert_of_mem (mem_insert_self _ _)) (p:=5)
            (q:=7) (by decide) (by decide) he5 he7 (.inr (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5))

lemma closeYNNYY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4)
    (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3) (hc4 : c ∈ W.N
    4) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉
    W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he7 : e ∈ W.N 7) (hx3 : x ∈ W.N 3) (hx4 : x
    ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hx2 : x ∉ W.N 2 := fun hx2 => W.near hx2 hx3
  have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx3 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
  have hx1 : x ∉ W.N 1 := fun hx1 => W.thirdBan hx1 hx3 (by decide) (by decide : 6 ≠ 1) (by decide) hx6
  by_cases ht1 : t ∈ W.N 1
  · have ht3 : t ∉ W.N 3 := fun ht3 => by
      have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hh := (F.avoids 2 hc2 he2 hx2)
      exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
          (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
        rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
        · exact hE k hk h
        exact hh)).1 ht1 ht3
    have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨3,6,by decide,by decide,hx3,hx6⟩)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_self _ _) hd) (m:=1) hE (F.onlyX 3 ha3 hb3 hc3 ht3 he3 hx3) (q:=6) (by decide) (by decide)
          hx6
      exact hh.2 2 (by decide) (by decide) (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
    have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
    have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
    have hh := (F.avoids 2 hc2 he2 hx2)
    exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
      rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
      · exact hE k hk h
      exact hh)).1 hb1 hb3
  · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
    have hb3 : b ∉ W.N 3 := fun hb3 => by
      have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hh := (F.avoids 2 hc2 he2 hx2)
      exact disjoint_left.mp (W.shiftEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
          (mem_singleton.mpr rfl))) hd (m:=0) (fun k hk hk2 => by
        rcases (show k ≤ 1 ∨ k = 2 by omega) with h|rfl
        · exact hE k hk h
        exact hh)).1 hb1 hb3
    have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨3,6,by decide,by decide,hx3,hx6⟩)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_self _ _) hd) (m:=1) hE (F.onlyX 3 ha3 hb3 hc3 ht3 he3 hx3) (q:=6) (by decide) (by decide)
          hx6
      exact hh.2 2 (by decide) (by decide) (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
    have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
    have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (fresh (W:=W) (i:=t) (k:=1) (by decide) ht3 ht1)
    have hr := (F.returnsC 4 8 ha4 hb4 hc8 ht4 he4 hx4)
    exact F.turn D hFresh (m:=0) (p:=4) (L:=4) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
      (F.withinAB 1 hc1 ht1 he1 hx1) (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
          (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).1).elim)
          (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
          h).1).elim) i) (F.each (P:=fun j => j ∈ W.N 5 → ∃ q, 5 < q ∧ j ∈ W.N q) (fun h => (ha5 h).elim) (fun h => (hb5 h).elim)
          (fun h => (hc5 h).elim) (fun h => (ht5 h).elim) (fun _ => ⟨7,by decide,he7⟩) (fun h => (hx5 h).elim)) hr

lemma closeYNNYNY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4)
    (hb5 : b ∉ W.N 5) (hc0 : c ∉ W.N 0) (hc1 : c ∉ W.N 1) (hc2 : c ∉ W.N 2) (hc3 : c ∉ W.N 3) (hc4 : c ∈ W.N
    4) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉
    W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he7 : e ∈ W.N 7) (hx2 : x ∈ W.N 2) (hx3 : x
    ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hx1 : x ∉ W.N 1 := fun hx1 => W.near hx1 hx2
  have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx2 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
  by_cases ht1 : t ∈ W.N 1
  · have ht0 : t ∉ W.N 0 := fun ht0 => W.near ht0 ht1
    by_cases ht3 : t ∈ W.N 3
    · have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
      have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
        have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
        have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
            (mem_singleton.mpr rfl))) hd (m:=0) hE (F.onlyT 1 ha1 hb1 hc1 ht1 he1 hx1)
        exact hK.1 ht3
      have hb3 : b ∉ W.N 3 := fun hb3 => by
        have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
        have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
        exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd (between
            (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) (F.returnsBT 1 3 ha1 hb3 hc1 ht3 he1
            hx1)
      have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd
          (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) F.bt.symm (F.onlyTB 1 ha1 hb1
          hc1 ht1 he1 hx1) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=8) (by decide) hc8
      exact hr.2.1 (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
    · have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
      have ht4 : t ∉ W.N 4 := fun ht4 => F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have ha := F.apart (j:=x) (fun h => (hc2 h).elim) (fun h => (he2 h).elim) (fun _ => rfl)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd
          (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1)) ha hx2 (.inl ⟨6,by decide,hx6⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1
          ht1 he1 hx1) (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3)
      have hr := hl.2 (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=8) (by decide) hc8
      exact hr.2.1 (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
  · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
    have hb3 : b ∉ W.N 3 := fun hb3 => by
      have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem
          (mem_singleton.mpr rfl))) hd (m:=0) hE (F.onlyB 1 ha1 hb1 hc1 ht1 he1 hx1)
      exact hK.1 hb3
    have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
    exact F.branch D (.inl hLate) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3) ht1 (i:=e) (mem_insert_of_mem (mem_insert_self _ _)) (p:=5)
        (q:=7) (by decide) (by decide) he5 he7 (.inr (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5))

lemma closeYNNY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 : b ∉ W.N 4) (hb5
    : b ∉ W.N 5) (hc4 : c ∈ W.N 4) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he0 : e ∉ W.N 0)
    (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he7 : e ∈ W.N
    7) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have hc3 : c ∉ W.N 3 := fun hc3 => W.near hc3 hc4
  have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc4 (by decide) (by decide : 8 ≠ 0) (by decide) hc8
  have hc1 : c ∉ W.N 1 := fun hc1 => W.thirdBan hc1 hc4 (by decide) (by decide : 8 ≠ 1) (by decide) hc8
  have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc2 hc4 (by decide) (by decide : 8 ≠ 2) (by decide) hc8
  by_cases hx3 : x ∈ W.N 3
  · exact F.closeYNNYY D ha1 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he0 he1 he2 he3 he4 he5 he7 hx3 hx4 hx5 hx6 hLate
  · by_cases hx2 : x ∈ W.N 2
    · exact F.closeYNNYNY D ha1 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he0 he1 he2 he3 he4 he5 he7 hx2 hx3 hx4 hx5 hx6 hLate
    · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
        have hd := F.twice (j:=x) (.inr ⟨4,8,by decide,by decide,hc4,hc8⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
        have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
        have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=2) hE (F.onlyC 4 ha4 hb4 hc4
            ht4 he4 hx4) (q:=8) (by decide) (by decide) hc8
        exact hh.2 1 (by decide) (by decide) (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
        have hr := (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
        exact F.turn D hFresh (m:=2) (p:=5) (L:=2) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (F.withinAB 3 hc3 ht3 he3 hx3) (fun i => F.each (P:=fun j => j ∈ W.N 4 ∩ W.N 2 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
              (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).2).elim)
              (fun h => (ht2 (mem_inter.mp h).2).elim) (fun h => (he4 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
              h).2).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
      have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
      have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      have hx0 : x ∈ W.N 0 := Classical.byContradiction fun hx0 => by
        exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have hx1 : x ∉ W.N 1 := fun hx1 => W.near hx0 hx1
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
          (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
          (mem_inter.mp h).1).elim) i)

lemma closeYN (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (hb4 :
    b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hc5 : c ∉ W.N 5) (hc8 : c ∈ W.N 8) (ht5 : t ∉ W.N 5) (he7 : e ∈ W.N 7) (hx5
    : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hLate : W.lateSlot c) : False := by
  have he5 : e ∈ W.N 5 := Classical.byContradiction fun he5 => F.nonempty 5 (by decide) ha5 hb5 hc5 ht5 he5 hx5
  have he4 : e ∉ W.N 4 := fun he4 => W.near he4 he5
  have he0 : e ∉ W.N 0 := fun he0 => W.thirdBan he0 he5 (by decide) (by decide : 7 ≠ 0) (by decide) he7
  have he1 : e ∉ W.N 1 := fun he1 => W.thirdBan he1 he5 (by decide) (by decide : 7 ≠ 1) (by decide) he7
  have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he5 (by decide) (by decide : 7 ≠ 2) (by decide) he7
  have he3 : e ∉ W.N 3 := fun he3 => W.thirdBan he3 he5 (by decide) (by decide : 7 ≠ 3) (by decide) he7
  by_cases hx4 : x ∈ W.N 4
  · have hx3 : x ∉ W.N 3 := fun hx3 => W.near hx3 hx4
    have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx4 (by decide) (by decide : 6 ≠ 0) (by decide) hx6
    have hx1 : x ∉ W.N 1 := fun hx1 => W.thirdBan hx1 hx4 (by decide) (by decide : 6 ≠ 1) (by decide) hx6
    have hx2 : x ∉ W.N 2 := fun hx2 => W.thirdBan hx2 hx4 (by decide) (by decide : 6 ≠ 2) (by decide) hx6
    by_cases hc1 : c ∈ W.N 1
    · have hc0 : c ∉ W.N 0 := fun hc0 => W.near hc0 hc1
      have hc2 : c ∉ W.N 2 := fun hc2 => W.near hc1 hc2
      have hc3 : c ∉ W.N 3 := fun hc3 => W.thirdBan hc1 hc3 (by decide) (by decide : 8 ≠ 1) (by decide) hc8
      have hc4 : c ∉ W.N 4 := fun hc4 => W.thirdBan hc1 hc4 (by decide) (by decide : 8 ≠ 1) (by decide) hc8
      have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨4,6,by decide,by decide,hx4,hx6⟩)
        have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
        have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_self _ _) hd) (m:=2) hE (F.onlyX 4 ha4 hb4 hc4 ht4 he4 hx4) (q:=6) (by decide) (by decide)
            hx6
        exact (W.inN.mp hx6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
            (neg_pos.mpr (W.inN.mp hx4)).le) hh.1.le)
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
        exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
      have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      have hr := (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
      exact F.turn D hFresh (m:=2) (p:=5) (L:=2) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 3 hc3 ht3 he3 hx3) (fun i => F.each (P:=fun j => j ∈ W.N 4 ∩ W.N 2 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).2).elim)
            (fun h => (ht2 (mem_inter.mp h).2).elim) (fun h => (he4 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
            h).2).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
    · exact F.closeYNYN D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc1 hc5 hc8 ht5 he0 he1 he2 he3 he4 he5 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hLate
  · by_cases hc4 : c ∈ W.N 4
    · exact F.closeYNNY D ha1 ha3 ha4 ha5 hb4 hb5 hc4 hc5 hc8 ht5 he0 he1 he2 he3 he4 he5 he7 hx4 hx5 hx6 hLate
    · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => F.nonempty 4 (by decide) ha4 hb4 hc4 ht4 he4 hx4
      exact W.afterEnd D.hz D.hy D.hy' D.hs (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) F.tripleCard (by simp [F.ct.symm,F.te,F.tx])
          (F.eligible hLate) (.inr (.inl ⟨e,(F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5),.inl he7⟩))

lemma closeNYYY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (ha6 : a ∉ W.N 6) (hb4
    : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N 3) (hc4 : c ∈ W.N 4) (hc5 : c ∉ W.N 5)
    (ht3 : t ∈ W.N 3) (ht6 : t ∉ W.N 6) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N
    3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he6 : e ∉ W.N 6) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉
    W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hx8 : x
    ∈ W.N 8) : False := by
  have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
  have ht5 : t ∉ W.N 5 := fun ht5 => F.tBan D ⟨5,by decide,by decide,ht5⟩ (.inr ⟨3,5,by decide,by decide,ht3,ht5⟩)
  by_cases hc6 : c ∈ W.N 6
  · have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc2 hc4 (by decide) (by decide : 6 ≠ 2) (by decide) hc6
    have hLate : W.lateSlot c := Classical.byContradiction fun hLate => hLate (.inl ⟨6,by decide,hc6⟩)
    have hd := F.twice (j:=x) (.inr ⟨4,6,by decide,by decide,hc4,hc6⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
    have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
    have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
        (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=2) hE (F.onlyC 4 ha4 hb4 hc4
        ht4 he4 hx4) (q:=6) (by decide) (by decide) hc6
    exact (W.inN.mp hc6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
        (neg_pos.mpr (W.inN.mp hc4)).le) hh.1.le)
  · have hc2 : c ∈ W.N 2 := Classical.byContradiction fun hc2 => by
      exact W.bridgeEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) (F.otherTwo ⟨5,7,by decide,by decide,he5,he7⟩
          ⟨6,8,by decide,by decide,hx6,hx8⟩) (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3)) (mem_insert_self _ _)
          (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4) (.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4)) (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)
    have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
    have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 4 ≠ 0) (by decide) hc4
    have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
          he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4)⟩) (F.returnsT 1
          3 ha1 hb1 hc1 ht3 he1 hx1)
    have hb3 : b ∉ W.N 3 := fun hb3 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
          he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4)⟩) (F.returnsBT 1
          3 ha1 hb3 hc1 ht3 he1 hx1)
    have ht1 : t ∉ W.N 1 := fun ht1 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
          (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4
          hx4)⟩) F.bt.symm (F.onlyTB 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3)
      exact hl.1 hc4
    exact F.branch D (.inr ⟨(F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4),(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)⟩) (F.onlyT 3 ha3 hb3 hc3
        ht3 he3 hx3) ht1 (i:=e) (mem_insert_of_mem (mem_insert_self _ _)) (p:=5) (q:=7) (by decide) (by decide) he5 he7 (.inr
        (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5))

lemma closeNYYNNY (ha0 : a ∈ W.N 0) (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4)
    (ha5 : a ∉ W.N 5) (ha6 : a ∉ W.N 6) (hb0 : b ∉ W.N 0) (hb1 : b ∈ W.N 1) (hb2 : b ∉ W.N 2) (hb3 : b ∈ W.N
    3) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N 3) (hc4 : c ∈ W.N 4) (hc5 : c ∉
    W.N 5) (hc6 : c ∉ W.N 6) (ht3 : t ∉ W.N 3) (ht4 : t ∈ W.N 4) (ht6 : t ∉ W.N 6) (he0 : e ∉ W.N 0) (he1 : e
    ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he6 : e ∉ W.N 6) (he7 :
    e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5
    : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have ht5 : t ∉ W.N 5 := fun ht5 => W.near ht4 ht5
  have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
    exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
  by_cases hc2 : c ∈ W.N 2
  · have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
    have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 4 ≠ 0) (by decide) hc4
    by_cases ht0 : t ∈ W.N 0
    · have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht0 ht1
      have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc0
          (mem_inter.mp h).2).elim) (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx0
          (mem_inter.mp h).2).elim) i)
    · have ht1 : t ∈ W.N 1 := Classical.byContradiction fun ht1 => by
        exact F.base D hFresh (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 1 hc1 ht1 he1 hx1)
      have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
      exact W.branchEnd D.hz D.hy D.hy' D.hs F.ab F.at' F.ac F.ae F.ax F.bt F.bc F.be F.bx F.ct.symm F.te F.tx F.ce F.cx F.ex
        (F.onlyA 0 ha0 hb0 hc0 ht0 he0 hx0) (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyAC 2 ha2 hb2 hc2 ht2 he2 hx2) (F.onlyB 3 ha3
            hb3 hc3 ht3 he3 hx3) (.inr ⟨(F.onlyCT 4 ha4 hb4 hc4 ht4 he4 hx4),(F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.onlyX 6 ha6
            hb6 hc6 ht6 he6 hx6) he7 hx8
  · have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
      have hr := (F.returnsE 5 7 ha5 hb5 hc5 ht5 he7 hx5)
      exact F.turn D hFresh (m:=2) (p:=5) (L:=2) (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 3 hc3 ht3 he3 hx3) (fun i => F.each (P:=fun j => j ∈ W.N 4 ∩ W.N 2 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2 (mem_inter.mp h).2).elim)
            (fun h => (ht2 (mem_inter.mp h).2).elim) (fun h => (he4 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
            h).2).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
    have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
    have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    have hc1 : c ∈ W.N 1 := Classical.byContradiction fun hc1 => by
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
          (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
          (mem_inter.mp h).1).elim) i)
    have hc0 : c ∉ W.N 0 := fun hc0 => W.near hc0 hc1
    exact W.branchEnd D.hz D.hy D.hy' D.hs F.ab F.ac F.at' F.ae F.ax F.bc F.bt F.be F.bx F.ct F.ce F.cx F.te F.tx F.ex
      (F.onlyA 0 ha0 hb0 hc0 ht0 he0 hx0) (F.onlyBC 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyAT 2 ha2 hb2 hc2 ht2 he2 hx2) (F.onlyB 3 ha3
          hb3 hc3 ht3 he3 hx3) (.inr ⟨(F.onlyTC 4 ha4 hb4 hc4 ht4 he4 hx4),(F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.onlyX 6 ha6
          hb6 hc6 ht6 he6 hx6) he7 hx8

lemma closeNYYN (ha0 : a ∈ W.N 0) (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5
    : a ∉ W.N 5) (ha6 : a ∉ W.N 6) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N 3)
    (hc4 : c ∈ W.N 4) (hc5 : c ∉ W.N 5) (ht3 : t ∉ W.N 3) (ht6 : t ∉ W.N 6) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N
    1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∉ W.N 4) (he5 : e ∈ W.N 5) (he6 : e ∉ W.N 6) (he7 : e ∈
    W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x
    ∉ W.N 5) (hx6 : x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
  have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb2 hb3
  have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
  have hb0 : b ∉ W.N 0 := fun hb0 => W.near hb0 hb1
  by_cases hc6 : c ∈ W.N 6
  · have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc4 (by decide) (by decide : 6 ≠ 0) (by decide) hc6
    have hc1 : c ∉ W.N 1 := fun hc1 => W.thirdBan hc1 hc4 (by decide) (by decide : 6 ≠ 1) (by decide) hc6
    have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc2 hc4 (by decide) (by decide : 6 ≠ 2) (by decide) hc6
    have hLate : W.lateSlot c := Classical.byContradiction fun hLate => hLate (.inl ⟨6,by decide,hc6⟩)
    have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
      have hd := F.twice (j:=x) (.inr ⟨4,6,by decide,by decide,hc4,hc6⟩) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inl rfl)
      have hE := (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr rfl))) hd) (m:=2) hE (F.onlyC 4 ha4 hb4 hc4
          ht4 he4 hx4) (q:=6) (by decide) (by decide) hc6
      exact (W.inN.mp hc6).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hc4)).le) hh.1.le)
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
      exact F.extra D hLate ht4 (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 3 hc3 ht3 he3 hx3)
    have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht0 ht1
    have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
        Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc0
        (mem_inter.mp h).2).elim) (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx0
        (mem_inter.mp h).2).elim) i)
  · by_cases ht4 : t ∈ W.N 4
    · exact F.closeNYYNNY D ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hc3 hc4 hc5 hc6 ht3 ht4 ht6 he0 he1 he2 he3 he4 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
    · have hc2 : c ∈ W.N 2 := Classical.byContradiction fun hc2 => by
        exact W.bridgeEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) (F.otherTwo ⟨5,7,by decide,by decide,he5,he7⟩
            ⟨6,8,by decide,by decide,hx6,hx8⟩) (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3)) (mem_insert_self _ _)
            (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4) (.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4)) (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)
      have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
      have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 4 ≠ 0) (by decide) hc4
      have ht1 : t ∈ W.N 1 := Classical.byContradiction fun ht1 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
        have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
        exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
            he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4)⟩) (F.returnsB 1
            3 ha1 hb3 hc1 ht1 he1 hx1)
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨5,7,by decide,by decide,he5,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
          (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inl (F.onlyC 4 ha4 hb4 hc4 ht4 he4
          hx4)⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3)
      exact hl.1 hc4

lemma closeNYN (ha0 : a ∈ W.N 0) (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5
    : a ∉ W.N 5) (ha6 : a ∉ W.N 6) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N 3)
    (hc4 : c ∈ W.N 4) (hc5 : c ∉ W.N 5) (ht6 : t ∉ W.N 6) (he5 : e ∉ W.N 5) (he6 : e ∉ W.N 6) (he7 : e ∈ W.N
    7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉
    W.N 5) (hx6 : x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have ht5 : t ∈ W.N 5 := Classical.byContradiction fun ht5 => F.nonempty 5 (by decide) ha5 hb5 hc5 ht5 he5 hx5
  have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht4 ht5
  have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
    exact hFresh (W.lateFresh (p:=5) (by decide) (by decide) ht5)
  have ht3 : t ∉ W.N 3 := fun ht3 => F.tBan D ⟨5,by decide,by decide,ht5⟩ (.inr ⟨3,5,by decide,by decide,ht3,ht5⟩)
  have hLate : ¬ W.lateSlot c := fun hLate => F.tFive D hLate ht5
  have hc6 : c ∉ W.N 6 := fun hc6 => hLate (.inl ⟨6,by decide,hc6⟩)
  have he4 : e ∈ W.N 4 := Classical.byContradiction fun he4 => by
    exact F.divide D F.ce F.cx F.te F.tx (F.onlyC 4 ha4 hb4 hc4 ht4 he4 hx4) ht5 ht3 (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)
  have he3 : e ∉ W.N 3 := fun he3 => W.near he3 he4
  have he0 : e ∉ W.N 0 := fun he0 => W.thirdBan he0 he4 (by decide) (by decide : 7 ≠ 0) (by decide) he7
  have he1 : e ∉ W.N 1 := fun he1 => W.thirdBan he1 he4 (by decide) (by decide : 7 ≠ 1) (by decide) he7
  have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he4 (by decide) (by decide : 7 ≠ 2) (by decide) he7
  have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
  have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb2 hb3
  have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
  have hb0 : b ∉ W.N 0 := fun hb0 => W.near hb0 hb1
  have hc2 : c ∈ W.N 2 := Classical.byContradiction fun hc2 => by
    exact W.forkEnd D.hz D.hy D.hy' D.hs F.ce F.ct F.cx F.te.symm F.ex F.tx (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3) (F.onlyCE 4 ha4
        hb4 hc4 ht4 he4 hx4) (F.onlyT 5 ha5 hb5 hc5 ht5 he5 hx5) (F.onlyX 6 ha6 hb6 hc6 ht6 he6 hx6) he7 hx8 (disjoint_left.mpr
        (fun {i} => F.each (P:=fun j => j ∈ W.N 4 → j ∉ W.N 2) (fun h => (ha4 h).elim) (fun h => (hb4 h).elim) (fun _ => hc2) (fun
        h => (ht4 h).elim) (fun _ => he2) (fun h => (hx4 h).elim) i)) ht3
  have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
  have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 4 ≠ 0) (by decide) hc4
  by_cases ht1 : t ∈ W.N 1
  · have ht0 : t ∉ W.N 0 := fun ht0 => W.near ht0 ht1
    have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
    exact W.branchEnd D.hz D.hy D.hy' D.hs F.ab F.at' F.ac F.ae F.ax F.bt F.bc F.be F.bx F.ct.symm F.te F.tx F.ce F.cx F.ex
      (F.onlyA 0 ha0 hb0 hc0 ht0 he0 hx0) (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyAC 2 ha2 hb2 hc2 ht2 he2 hx2) (F.onlyB 3 ha3
          hb3 hc3 ht3 he3 hx3) (.inl ⟨(F.onlyCE 4 ha4 hb4 hc4 ht4 he4 hx4),(F.onlyT 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.onlyX 6 ha6
          hb6 hc6 ht6 he6 hx6) he7 hx8
  · have ht0 : t ∈ W.N 0 := Classical.byContradiction fun ht0 => by
      exact F.base D hFresh (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 1 hc1 ht1 he1 hx1)
    have ht2 : t ∉ W.N 2 := fun ht2 => W.thirdBan ht0 ht2 (by decide) (by decide : 5 ≠ 0) (by decide) ht5
    exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
        Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc0
        (mem_inter.mp h).2).elim) (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx0
        (mem_inter.mp h).2).elim) i)

lemma closeNNYYY (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (hb4 : b ∉ W.N 4)
    (hc3 : c ∈ W.N 3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N
    2) (he3 : e ∉ W.N 3) (he4 : e ∈ W.N 4) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉
    W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx6 : x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have hc2 : c ∉ W.N 2 := fun hc2 => W.near hc2 hc3
  have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc3 (by decide) (by decide : 5 ≠ 0) (by decide) hc5
  have hc1 : c ∉ W.N 1 := fun hc1 => W.thirdBan hc1 hc3 (by decide) (by decide : 5 ≠ 1) (by decide) hc5
  have hLate : W.lateSlot c := Classical.byContradiction fun hLate => hLate (.inr ⟨3,5,by decide,by decide,hc3,hc5⟩)
  by_cases ht1 : t ∈ W.N 1
  · have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht1 ht2
    by_cases hb1 : b ∈ W.N 1
    · have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb1 hb2
      have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => by
        have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        exact (W.slideEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_self _ _) hd) (m:=1) (by decide) hE (F.onlyA 2 ha2 hb2 hc2 ht2 he2 hx2) (mem_insert_of_mem
            (mem_insert_self _ _)) (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4)).2 (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
      have ht3 : t ∉ W.N 3 := fun ht3 => W.near ht3 ht4
      have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
        exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
      have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => by
        have hd := F.twice (j:=e) (.inr ⟨3,5,by decide,by decide,hc3,hc5⟩) (.inl rfl) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=1) hE (F.onlyC 3 ha3 hb3 hc3 ht3 he3 hx3) (q:=5) (by
            decide) (by decide) hc5
        exact (W.inN.mp hc5).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
            (neg_pos.mpr (W.inN.mp hc3)).le) hh.1.le)
      have h0 := (F.avoids 0 hc0 he0 hx0)
      have h1 := (F.avoids 1 hc1 he1 hx1)
      have h2 := (F.avoids 2 hc2 he2 hx2)
      exact F.few D hFresh hLate ht1 hb3 (fun k hk => by interval_cases k <;> assumption)
    · have hb3 : b ∉ W.N 3 := fun hb3 => hb1 (F.noFresh (k:=1) (by decide) hb3)
      have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => by
        have hd := F.twice (j:=e) (.inr ⟨3,5,by decide,by decide,hc3,hc5⟩) (.inl rfl) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
        have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
        have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
            (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=1) hE (F.onlyC 3 ha3 hb3 hc3 ht3 he3 hx3) (q:=5) (by
            decide) (by decide) hc5
        exact (W.inN.mp hc5).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
            (neg_pos.mpr (W.inN.mp hc3)).le) hh.1.le)
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=0) hE (F.onlyT 1
          ha1 hb1 hc1 ht1 he1 hx1)
      exact hK.1 ht3
  · have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => F.nonempty 1 (by decide) ha1 hb1 hc1 ht1 he1 hx1
    have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb1 hb2
    have hb3 : b ∉ W.N 3 := fun hb3 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have hE := (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1 he1 hx1))
      have hK := W.shiftKeepEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (mem_insert_self _ _) hd (m:=0) hE (F.onlyB 1
          ha1 hb1 hc1 ht1 he1 hx1)
      exact hK.1 hb3
    have ht3 : t ∈ W.N 3 := Classical.byContradiction fun ht3 => by
      have hd := F.twice (j:=e) (.inr ⟨3,5,by decide,by decide,hc3,hc5⟩) (.inl rfl) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
      have hh := W.shiftRelay D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
          (F.eligible hLate) (mem_insert_of_mem (mem_insert_self _ _)) hd) (m:=1) hE (F.onlyC 3 ha3 hb3 hc3 ht3 he3 hx3) (q:=5) (by
          decide) (by decide) hc5
      exact (W.inN.mp hc5).not_ge (le_trans (mul_nonneg (by have := (W.duoAt D.hz D.hy D.hy').1.pos; have := W.hs; positivity)
          (neg_pos.mpr (W.inN.mp hc3)).le) hh.1.le)
    have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
    have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
    have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
    have hE := (between (F.avoids 1 hc1 he1 hx1) (F.avoids 2 hc2 he2 hx2))
    exact (W.slideEnd D.hz D.hy D.hy' D.hs F.tripleCard (F.eligible hLate) (W.shiftCubes D.hz D.hy D.hy' D.hs F.tripleCard
        (F.eligible hLate) (mem_insert_self _ _) hd) (m:=1) (by decide) hE (F.onlyA 2 ha2 hb2 hc2 ht2 he2 hx2) (mem_insert_of_mem
        (mem_insert_self _ _)) (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4)).2 (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)

lemma closeNNYYNY (ha1 : a ∉ W.N 1) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 : a ∉ W.N 5) (ha6 : a ∉ W.N 6)
    (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N 3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N
    5) (hc6 : c ∉ W.N 6) (ht3 : t ∈ W.N 3) (ht6 : t ∉ W.N 6) (he0 : e ∉ W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉
    W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∈ W.N 4) (he5 : e ∉ W.N 5) (he6 : e ∉ W.N 6) (he7 : e ∈ W.N 7) (hx0 : x
    ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 : x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 :
    x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have ht2 : t ∉ W.N 2 := fun ht2 => W.near ht2 ht3
  have ht4 : t ∉ W.N 4 := fun ht4 => W.near ht3 ht4
  have ht5 : t ∉ W.N 5 := fun ht5 => F.tBan D ⟨5,by decide,by decide,ht5⟩ (.inr ⟨3,5,by decide,by decide,ht3,ht5⟩)
  have hc2 : c ∈ W.N 2 := Classical.byContradiction fun hc2 => by
    exact W.bridgeEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) (F.otherTwo ⟨4,7,by decide,by decide,he4,he7⟩
        ⟨6,8,by decide,by decide,hx6,hx8⟩) (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3)) (mem_insert_of_mem
        (mem_insert_self _ _)) (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)) (F.returnsX 6 8 ha6
        hb6 hc6 ht6 he6 hx8)
  have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
  have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 5 ≠ 0) (by decide) hc5
  have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => by
    have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
    have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
    exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
        he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.returnsT 1
        3 ha1 hb1 hc1 ht3 he1 hx1)
  have hb3 : b ∉ W.N 3 := fun hb3 => by
    have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
    have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
    exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
        he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.returnsBT 1
        3 ha1 hb3 hc1 ht3 he1 hx1)
  have ht1 : t ∉ W.N 1 := fun ht1 => by
    have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
    have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
    have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
        (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5
        hx5)⟩) F.bt.symm (F.onlyTB 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyT 3 ha3 hb3 hc3 ht3 he3 hx3)
    have hr := hl.2 (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=7) (by decide) he7
    exact hr.2.2.1 (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)
  have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
    exact hFresh (fresh (W:=W) (i:=t) (k:=1) (by decide) ht3 ht1)
  have hr := (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
  exact F.turn D hFresh (m:=0) (p:=4) (L:=3) (r:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)
    (F.withinAB 1 hc1 ht1 he1 hx1) (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
        (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc0 (mem_inter.mp h).2).elim)
        (fun h => (ht2 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2 (mem_inter.mp
        h).1).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr

lemma closeNNYYNN (ha0 : a ∈ W.N 0) (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4)
    (ha5 : a ∉ W.N 5) (ha6 : a ∉ W.N 6) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hc3 : c ∉ W.N
    3) (hc4 : c ∉ W.N 4) (hc5 : c ∈ W.N 5) (hc6 : c ∉ W.N 6) (ht3 : t ∉ W.N 3) (ht6 : t ∉ W.N 6) (he0 : e ∉
    W.N 0) (he1 : e ∉ W.N 1) (he2 : e ∉ W.N 2) (he3 : e ∉ W.N 3) (he4 : e ∈ W.N 4) (he5 : e ∉ W.N 5) (he6 : e
    ∉ W.N 6) (he7 : e ∈ W.N 7) (hx0 : x ∉ W.N 0) (hx1 : x ∉ W.N 1) (hx2 : x ∉ W.N 2) (hx3 : x ∉ W.N 3) (hx4 :
    x ∉ W.N 4) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) (hx8 : x ∈ W.N 8) : False := by
  have hb3 : b ∈ W.N 3 := Classical.byContradiction fun hb3 => F.nonempty 3 (by decide) ha3 hb3 hc3 ht3 he3 hx3
  have hb2 : b ∉ W.N 2 := fun hb2 => W.near hb2 hb3
  have hb1 : b ∈ W.N 1 := Classical.byContradiction fun hb1 => hb1 (F.noFresh (k:=1) (by decide) hb3)
  have hb0 : b ∉ W.N 0 := fun hb0 => W.near hb0 hb1
  by_cases ht4 : t ∈ W.N 4
  · have ht5 : t ∉ W.N 5 := fun ht5 => W.near ht4 ht5
    have hFresh : t ∈ W.freshUnion := Classical.byContradiction fun hFresh => by
      exact hFresh (W.lateFresh (p:=4) (by decide) (by decide) ht4)
    have ht2 : t ∈ W.N 2 := Classical.byContradiction fun ht2 => by
      exact W.forkEnd D.hz D.hy D.hy' D.hs F.te F.ct.symm F.tx F.ce.symm F.ex F.cx (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3) (F.onlyTE 4
          ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (F.onlyX 6 ha6 hb6 hc6 ht6 he6 hx6) he7 hx8
          (disjoint_left.mpr (fun {i} => F.each (P:=fun j => j ∈ W.N 4 → j ∉ W.N 2) (fun h => (ha4 h).elim) (fun h => (hb4 h).elim)
          (fun h => (hc4 h).elim) (fun _ => ht2) (fun _ => he2) (fun h => (hx4 h).elim) i)) hc3
    have ht1 : t ∉ W.N 1 := fun ht1 => W.near ht1 ht2
    have ht0 : t ∉ W.N 0 := fun ht0 => W.thirdBan ht0 ht2 (by decide) (by decide : 4 ≠ 0) (by decide) ht4
    by_cases hc0 : c ∈ W.N 0
    · have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc0 hc1
      have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc0 hc2 (by decide) (by decide : 5 ≠ 0) (by decide) hc5
      exact F.back D hFresh (F.withinB 1 ha1 hc1 ht1 he1 hx1) hb3 (fun i => F.each (P:=fun j => j ∈ W.N 2 ∩ W.N 0 → j ∈ ({a,b} :
          Finset (Fin 6))) (fun _ => (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc2
          (mem_inter.mp h).1).elim) (fun h => (ht0 (mem_inter.mp h).2).elim) (fun h => (he2 (mem_inter.mp h).1).elim) (fun h => (hx2
          (mem_inter.mp h).1).elim) i)
    · have hc1 : c ∈ W.N 1 := Classical.byContradiction fun hc1 => by
        exact F.base D hFresh (F.withinAB 0 hc0 ht0 he0 hx0) (F.withinAB 1 hc1 ht1 he1 hx1)
      have hc2 : c ∉ W.N 2 := fun hc2 => W.near hc1 hc2
      exact W.branchEnd D.hz D.hy D.hy' D.hs F.ab F.ac F.at' F.ae F.ax F.bc F.bt F.be F.bx F.ct F.ce F.cx F.te F.tx F.ex
        (F.onlyA 0 ha0 hb0 hc0 ht0 he0 hx0) (F.onlyBC 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyAT 2 ha2 hb2 hc2 ht2 he2 hx2) (F.onlyB 3 ha3
            hb3 hc3 ht3 he3 hx3) (.inl ⟨(F.onlyTE 4 ha4 hb4 hc4 ht4 he4 hx4),(F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.onlyX 6 ha6
            hb6 hc6 ht6 he6 hx6) he7 hx8
  · have hFresh : t ∉ W.freshUnion := fun hFresh => by
      have hr := (F.returnsE 4 7 ha4 hb4 hc4 ht4 he7 hx4)
      exact F.turn D hFresh (m:=2) (p:=4) (L:=3) (r:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (F.withinAB 3 hc3 ht3 he3 hx3) (fun i => F.each (P:=fun j => j ∈ W.N 4 ∩ W.N 2 → j ∈ ({a,b} : Finset (Fin 6))) (fun _ =>
            (mem_insert_self _ _)) (fun _ => (mem_insert_of_mem (mem_singleton.mpr rfl))) (fun h => (hc4 (mem_inter.mp h).1).elim)
            (fun h => (ht4 (mem_inter.mp h).1).elim) (fun h => (he2 (mem_inter.mp h).2).elim) (fun h => (hx4 (mem_inter.mp
            h).1).elim) i) (fun _ hi => ⟨7,by decide,hr hi⟩) hr
    have ht5 : t ∉ W.N 5 := fun ht5 => hFresh (W.lateFresh (p:=5) (by decide) (by decide) ht5)
    have hc2 : c ∈ W.N 2 := Classical.byContradiction fun hc2 => by
      exact W.bridgeEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) (F.otherTwo ⟨4,7,by decide,by decide,he4,he7⟩
          ⟨6,8,by decide,by decide,hx6,hx8⟩) (between (F.avoids 2 hc2 he2 hx2) (F.avoids 3 hc3 he3 hx3)) (mem_insert_of_mem
          (mem_insert_self _ _)) (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)) (F.returnsX 6 8 ha6
          hb6 hc6 ht6 he6 hx8)
    have hc1 : c ∉ W.N 1 := fun hc1 => W.near hc1 hc2
    have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc2 (by decide) (by decide : 5 ≠ 0) (by decide) hc5
    have ht1 : t ∈ W.N 1 := Classical.byContradiction fun ht1 => by
      have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
      have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
      exact W.weighEnd D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0) (F.avoids 1 hc1
          he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5)⟩) (F.returnsB 1
          3 ha1 hb3 hc1 ht1 he1 hx1)
    have hd := F.twice (j:=c) (.inl rfl) (.inr ⟨4,7,by decide,by decide,he4,he7⟩) (.inr ⟨6,8,by decide,by decide,hx6,hx8⟩)
    have ha := F.apart (j:=c) (fun _ => rfl) (fun h => (he2 h).elim) (fun h => (hx2 h).elim)
    have hl := W.labelledLift D.hz D.hy D.hy' D.hs F.tripleCard (mem_insert_self _ _) hd (between (F.avoids 0 hc0 he0 hx0)
        (F.avoids 1 hc1 he1 hx1)) ha hc2 (.inr ⟨(F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8),.inr (F.onlyC 5 ha5 hb5 hc5 ht5 he5
        hx5)⟩) F.bt (F.onlyBT 1 ha1 hb1 hc1 ht1 he1 hx1) (F.onlyB 3 ha3 hb3 hc3 ht3 he3 hx3)
    have hr := hl.2 (F.onlyE 4 ha4 hb4 hc4 ht4 he4 hx4) (F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5) (q:=7) (by decide) he7
    exact hr.2.2.1 (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)

lemma closeN (ha0 : a ∈ W.N 0) (ha1 : a ∉ W.N 1) (ha2 : a ∈ W.N 2) (ha3 : a ∉ W.N 3) (ha4 : a ∉ W.N 4) (ha5 :
    a ∉ W.N 5) (ha6 : a ∉ W.N 6) (ha8 : a ∉ W.N 8) (hb4 : b ∉ W.N 4) (hb5 : b ∉ W.N 5) (hb6 : b ∉ W.N 6) (hb8
    : b ∉ W.N 8) (hc8 : c ∉ W.N 8) (ht6 : t ∉ W.N 6) (ht8 : t ∉ W.N 8) (he6 : e ∉ W.N 6) (he7 : e ∈ W.N 7)
    (he8 : e ∉ W.N 8) (hx5 : x ∉ W.N 5) (hx6 : x ∈ W.N 6) : False := by
  have hx8 : x ∈ W.N 8 := Classical.byContradiction fun hx8 => F.nonempty 8 (by decide) ha8 hb8 hc8 ht8 he8 hx8
  have hx0 : x ∉ W.N 0 := fun hx0 => W.thirdBan hx0 hx6 (by decide) (by decide : 8 ≠ 0) (by decide) hx8
  have hx1 : x ∉ W.N 1 := fun hx1 => W.thirdBan hx1 hx6 (by decide) (by decide : 8 ≠ 1) (by decide) hx8
  have hx2 : x ∉ W.N 2 := fun hx2 => W.thirdBan hx2 hx6 (by decide) (by decide : 8 ≠ 2) (by decide) hx8
  have hx3 : x ∉ W.N 3 := fun hx3 => W.thirdBan hx3 hx6 (by decide) (by decide : 8 ≠ 3) (by decide) hx8
  have hx4 : x ∉ W.N 4 := fun hx4 => W.thirdBan hx4 hx6 (by decide) (by decide : 8 ≠ 4) (by decide) hx8
  by_cases hc4 : c ∈ W.N 4
  · have hc3 : c ∉ W.N 3 := fun hc3 => W.near hc3 hc4
    have hc5 : c ∉ W.N 5 := fun hc5 => W.near hc4 hc5
    by_cases he5 : e ∈ W.N 5
    · have he4 : e ∉ W.N 4 := fun he4 => W.near he4 he5
      have he0 : e ∉ W.N 0 := fun he0 => W.thirdBan he0 he5 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have he1 : e ∉ W.N 1 := fun he1 => W.thirdBan he1 he5 (by decide) (by decide : 7 ≠ 1) (by decide) he7
      have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he5 (by decide) (by decide : 7 ≠ 2) (by decide) he7
      have he3 : e ∉ W.N 3 := fun he3 => W.thirdBan he3 he5 (by decide) (by decide : 7 ≠ 3) (by decide) he7
      by_cases ht3 : t ∈ W.N 3
      · exact F.closeNYYY D ha1 ha3 ha4 ha5 ha6 hb4 hb5 hb6 hc3 hc4 hc5 ht3 ht6 he0 he1 he2 he3 he4 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
      · exact F.closeNYYN D ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb4 hb5 hb6 hc3 hc4 hc5 ht3 ht6 he0 he1 he2 he3 he4 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
    · exact F.closeNYN D ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb4 hb5 hb6 hc3 hc4 hc5 ht6 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
  · by_cases he4 : e ∈ W.N 4
    · have he3 : e ∉ W.N 3 := fun he3 => W.near he3 he4
      have he5 : e ∉ W.N 5 := fun he5 => W.near he4 he5
      have he0 : e ∉ W.N 0 := fun he0 => W.thirdBan he0 he4 (by decide) (by decide : 7 ≠ 0) (by decide) he7
      have he1 : e ∉ W.N 1 := fun he1 => W.thirdBan he1 he4 (by decide) (by decide : 7 ≠ 1) (by decide) he7
      have he2 : e ∉ W.N 2 := fun he2 => W.thirdBan he2 he4 (by decide) (by decide : 7 ≠ 2) (by decide) he7
      by_cases hc5 : c ∈ W.N 5
      · have hc6 : c ∉ W.N 6 := fun hc6 => W.near hc5 hc6
        by_cases hc3 : c ∈ W.N 3
        · exact F.closeNNYYY D ha1 ha2 ha3 ha4 hb4 hc3 hc4 hc5 he0 he1 he2 he3 he4 he7 hx0 hx1 hx2 hx3 hx4 hx6 hx8
        · by_cases ht3 : t ∈ W.N 3
          · exact F.closeNNYYNY D ha1 ha3 ha4 ha5 ha6 hb4 hb5 hb6 hc3 hc4 hc5 hc6 ht3 ht6 he0 he1 he2 he3 he4 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
          · exact F.closeNNYYNN D ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb4 hb5 hb6 hc3 hc4 hc5 hc6 ht3 ht6 he0 he1 he2 he3 he4 he5 he6 he7 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8
      · have ht5 : t ∈ W.N 5 := Classical.byContradiction fun ht5 => F.nonempty 5 (by decide) ha5 hb5 hc5 ht5 he5 hx5
        have hLate : ¬ W.lateSlot c := fun hLate => F.tFive D hLate ht5
        exact (F.cEarly hLate).elim hc4 hc5
    · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => F.nonempty 4 (by decide) ha4 hb4 hc4 ht4 he4 hx4
      have ht5 : t ∉ W.N 5 := fun ht5 => W.near ht4 ht5
      by_cases hc5 : c ∈ W.N 5
      · have hc6 : c ∉ W.N 6 := fun hc6 => W.near hc5 hc6
        have hLate : ¬ W.lateSlot c := fun hLate => by
          exact W.afterEnd D.hz D.hy D.hy' D.hs (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) F.tripleCard (by simp [F.ct.symm,F.te,F.tx])
              (F.eligible hLate) (.inl (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8))
        have hc3 : c ∉ W.N 3 := fun hc3 => hLate (.inr ⟨3,5,by decide,by decide,hc3,hc5⟩)
        exact F.divide D F.te F.tx F.ce F.cx (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) hc5 hc3 (F.returnsX 6 8 ha6 hb6 hc6 ht6 he6 hx8)
      · have he5 : e ∈ W.N 5 := Classical.byContradiction fun he5 => F.nonempty 5 (by decide) ha5 hb5 hc5 ht5 he5 hx5
        have hLate : W.lateSlot c := Classical.byContradiction fun hLate => (F.cEarly hLate).elim hc4 hc5
        exact W.afterEnd D.hz D.hy D.hy' D.hs (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) F.tripleCard (by simp [F.ct.symm,F.te,F.tx])
            (F.eligible hLate) (.inr (.inl ⟨e,(F.onlyE 5 ha5 hb5 hc5 ht5 he5 hx5),.inl he7⟩))

lemma closeLayout : False := by
  have ha0 := F.h0
  have ha2 := F.h2
  have hx6 := F.h6
  have he7 := F.h7
  have ha1 : a ∉ W.N 1 := fun ha1 => W.near ha0 ha1
  have ha3 : a ∉ W.N 3 := fun ha3 => W.near ha2 ha3
  have ha4 : a ∉ W.N 4 := fun ha4 => W.thirdBan ha0 ha2 (by decide) (by decide : 4 ≠ 0) (by decide) ha4
  have ha5 : a ∉ W.N 5 := fun ha5 => W.thirdBan ha0 ha2 (by decide) (by decide : 5 ≠ 0) (by decide) ha5
  have ha6 : a ∉ W.N 6 := fun ha6 => W.thirdBan ha0 ha2 (by decide) (by decide : 6 ≠ 0) (by decide) ha6
  have ha8 : a ∉ W.N 8 := fun ha8 => W.thirdBan ha0 ha2 (by decide) (by decide : 8 ≠ 0) (by decide) ha8
  have he6 : e ∉ W.N 6 := fun he6 => W.near he6 he7
  have he8 : e ∉ W.N 8 := fun he8 => W.near he7 he8
  have hx5 : x ∉ W.N 5 := fun hx5 => W.near hx5 hx6
  have hb4 : b ∉ W.N 4 := fun hb4 => F.bLate (k:=4) (by decide) (by decide) hb4
  have hb5 : b ∉ W.N 5 := fun hb5 => F.bLate (k:=5) (by decide) (by decide) hb5
  have hb6 : b ∉ W.N 6 := fun hb6 => F.bLate (k:=6) (by decide) (by decide) hb6
  have hb8 : b ∉ W.N 8 := fun hb8 => F.bLate (k:=8) (by decide) (by decide) hb8
  have ht6 : t ∉ W.N 6 := fun ht6 => F.tBan D ⟨6,by decide,by decide,ht6⟩ (.inl ⟨6,by decide,ht6⟩)
  have ht8 : t ∉ W.N 8 := fun ht8 => F.tBan D ⟨8,by decide,by decide,ht8⟩ (.inl ⟨8,by decide,ht8⟩)
  by_cases hc8 : c ∈ W.N 8
  · have hLate : W.lateSlot c := Classical.byContradiction fun hLate => hLate (.inl ⟨8,by decide,hc8⟩)
    have ht5 : t ∉ W.N 5 := fun ht5 => F.tFive D hLate ht5
    by_cases hc5 : c ∈ W.N 5
    · have hc4 : c ∉ W.N 4 := fun hc4 => W.near hc4 hc5
      have hc0 : c ∉ W.N 0 := fun hc0 => W.thirdBan hc0 hc5 (by decide) (by decide : 8 ≠ 0) (by decide) hc8
      have hc1 : c ∉ W.N 1 := fun hc1 => W.thirdBan hc1 hc5 (by decide) (by decide : 8 ≠ 1) (by decide) hc8
      have hc2 : c ∉ W.N 2 := fun hc2 => W.thirdBan hc2 hc5 (by decide) (by decide : 8 ≠ 2) (by decide) hc8
      have hc3 : c ∉ W.N 3 := fun hc3 => W.thirdBan hc3 hc5 (by decide) (by decide : 8 ≠ 3) (by decide) hc8
      by_cases hx4 : x ∈ W.N 4
      · exact F.closeYYY D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he7 hx4 hx5 hx6 hLate
      · by_cases he4 : e ∈ W.N 4
        · exact F.closeYYNY D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc0 hc1 hc2 hc3 hc4 hc5 hc8 ht5 he4 he7 hx4 hx5 hx6 hLate
        · have ht4 : t ∈ W.N 4 := Classical.byContradiction fun ht4 => F.nonempty 4 (by decide) ha4 hb4 hc4 ht4 he4 hx4
          have he5 : e ∈ W.N 5 := Classical.byContradiction fun he5 => by
            exact W.afterEnd D.hz D.hy D.hy' D.hs (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) F.tripleCard (by simp [F.ct.symm,F.te,F.tx])
                (F.eligible hLate) (.inr (.inl ⟨c,(F.onlyC 5 ha5 hb5 hc5 ht5 he5 hx5),.inr hc8⟩))
          exact W.afterEnd D.hz D.hy D.hy' D.hs (F.onlyT 4 ha4 hb4 hc4 ht4 he4 hx4) F.tripleCard (by simp [F.ct.symm,F.te,F.tx])
              (F.eligible hLate) (.inr (.inr ⟨e,c,F.ce.symm,(F.onlyEC 5 ha5 hb5 hc5 ht5 he5 hx5),he7,hc8⟩))
    · exact F.closeYN D ha1 ha2 ha3 ha4 ha5 hb4 hb5 hc5 hc8 ht5 he7 hx5 hx6 hLate
  · exact F.closeN D ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha8 hb4 hb5 hb6 hb8 hc8 ht6 ht8 he6 he7 he8 hx5 hx6

end NLA.Statements.MF15.Eight.Layout

namespace NLA.Statements.MF15.Eight
open Finset

theorem Tiny.impossible {W : Eight} {z y : Fin 6} (D : W.Tiny z y) : False := by
  obtain ⟨a,b,c,t,e,x,F⟩ := D.layout
  exact F.closeLayout D

theorem aboveTiny (W : Eight) {z y : Fin 6}
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y) :
    6/100*(∑ i ∈ (univ.erase z).erase y, W.l i) < W.s := by
  by_contra! hs
  exact Tiny.impossible (W:=W) (z:=z) (y:=y) ⟨hz,hy,hy',hs⟩

end NLA.Statements.MF15.Eight
