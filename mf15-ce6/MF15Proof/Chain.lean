import MF15Proof.Tail

/-! Exclude a first return at five when three rows occur in the last four places. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma chainGain8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : 1-0.31*R ≤ W.A a a+W.A b b+W.A c c) (hc : W.A c c ≤ W.s)
    (ha : W.N 2 = {a}) (hb : W.N 3 = {b}) :
    ∃ P, W.s*R/6 ≤ P ∧ R^3/16 ≤ P*(W.A b b+W.A c c) ∧
      P*(-W.col8 3 b) ≤ W.col8 5 b := by
  let P := 0.94*ρ*R+0.28*R^2+0.94*R*(W.s-W.A c c)
  have hr : R/4 ≤ ρ := by linarith only [h.rho,h.small]
  have h1 : W.s*R/6 ≤ P := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right (h.diag c) h.pos.le,sq_nonneg R,mul_pos W.hs h.pos]
  have h2 : 0.5*R^2 ≤ P := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right hr h.pos.le,sq_nonneg R,mul_le_mul_of_nonneg_left hc h.pos.le]
  have h3 : 0.94*R ≤ W.A b b+W.A c c := by linarith only [hm,h.diag a,h.small]
  have h4 : 0.94*R ≤ W.A a a+W.A b b := by linarith only [hm,h.diag c,h.small]
  refine ⟨P,h1,?_,?_⟩
  · have := h.pos
    linarith only [mul_le_mul h2 h3 (by positivity) ((by positivity : 0 ≤ 0.5*R^2).trans h2),pow_pos h.pos 3]
  have hl : P ≤ W.s*(W.A a a+W.A b b)+W.A b b*(W.A a a+W.A b b)-(W.A^2) b b := by
    unfold P
    linarith only [W.twinTrace8 h hs hab hac hbc hm,mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hc)]
  have hpos : 0 < -W.col8 3 b := neg_pos.mpr (W.inN.mp (by simp [hb]))
  linarith only [W.skipStart8 ha hb,mul_le_mul_of_nonneg_right hl hpos.le]

lemma chainPad8 {b c : Fin 6} (hbc : b ≠ c) (hb : W.N 3 = {b}) (hc : W.N 4 = {c})
    (i : Fin 6) {L : ℕ} (hl : L=2 ∨ L=3) :
    (W.A b b+W.A c c)^(L-2)*(-W.col8 5 i) ≤ (W.A^L) i b*(-W.col8 3 b) := by
  rcases hl with rfl|rfl
  · rw [show 2-2=0 by decide,pow_zero,one_mul]
    exact W.freshOne (k:=2) hb i
  rw [show 3-2=1 by decide,pow_one]
  have hpos : 0 < -W.col8 3 b := neg_pos.mpr (W.inN.mp (by simp [hb]))
  have ht := W.freshOne (k:=1) hb c
  have hu := W.freshOne (k:=1) hc i
  rw [pow_one] at ht hu
  have h1 := pair_lower (fun r => W.A c r*W.A r b) b c hbc
    (fun r _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  rw [← Matrix.mul_apply,← sq W.A] at h1
  have h2 := single_le_sum (s:=univ) (f:=fun r => W.A i r*(W.A^2) r b)
    (fun r _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ c)
  rw [← Matrix.mul_apply,← pow_succ'] at h2
  have h3 := (mul_le_mul_of_nonneg_left h1 (W.ha i c)).trans h2
  have h4 := hu.trans (mul_le_mul_of_nonneg_left ht (W.ha i c))
  linarith only [mul_le_mul_of_nonneg_left h4 (add_nonneg (W.ha b b) (W.ha c c)),
    mul_le_mul_of_nonneg_right h3 hpos.le]

set_option maxHeartbeats 1200000 in
lemma chainMaximum8 {R ρ : ℝ} (h : W.Spectral R ρ) (hsq : W.SquareBound R ρ)
    {a u c : Fin 6} (hau : a ≠ u) (hac : a ≠ c) (huc : u ≠ c)
    (hm : 1-0.31*R ≤ W.A a a+W.A u u+W.A c c) (hc : W.A c c ≤ W.s)
    (ha : W.N 2 = {a}) (hu : W.N 3 = {u}) (hv : W.N 4 = {c})
    (hret : ∀ r ∈ W.N 5, ∃ q, 5 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  obtain ⟨P,hp2,hp3,hg⟩ := W.chainGain8 h hsq hau hac huc hm hc ha hu
  let D := W.A u u+W.A c c
  have hs := W.hs
  have hr := h.pos
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp2
  let p : ℕ := 5
  have hp : 3 ≤ p := by decide
  have hp8 : p ≤ 8 := by decide
  let g := fun x => -W.col8 p x / (W.A^(p-2)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN
  obtain ⟨q,hq,hq8,hqi⟩ := hret i hi
  have hn1 : q ≠ p+1 := by rintro rfl; exact W.near hi hqi
  let L := q-p
  have hL : 2 ≤ L := by unfold L; omega
  have hL5 : L ≤ 5 := by unfold L; omega
  let bnd := P*D^(L-2)
  let M := g i
  let Y := fun x => (W.A^(p-2)) x W.j
  have hY (x : Fin 6) (hx : x ∈ W.N p) : 0 < Y x := by
    obtain ⟨q,hq,hm,hx'⟩ := hret x hx
    exact (W.weightedEarly hp hq hx hx' h).1
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi)
  have eqi : W.col8 p i = - M * Y i := by
    dsimp [M,g,Y]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 p x + M*Y x := by
    by_cases hx : x ∈ W.N p
    · have hh := (div_le_iff₀ (hY x hx)).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _

  have he : (W.A^(q-2)) i W.j ≤ bnd*Y i := by
    obtain ⟨hy0,h2,h3⟩ := W.weightedEarly hp hq hi hqi h
    rcases (show q=7 ∨ q=8 by unfold p at *;omega) with rfl|rfl
    · have hh := (h2 rfl).trans (mul_le_mul_of_nonneg_right hp2 hy0.le)
      simpa [bnd,L,p,Y] using hh
    · have hh := (h3 rfl).trans (mul_le_mul_of_nonneg_right hp3 hy0.le)
      simpa [bnd,L,p,Y] using hh
  have hu1 := W.chainPad8 huc hu hv i (show L=2 ∨ L=3 by unfold L p; omega)
  have hn : P*(-W.col8 3 u) ≤ W.col8 p u+M*Y u :=
    hg.trans (le_add_of_nonneg_right (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
  have hlow : bnd*(-W.col8 p i) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    change D^(L-2)*(-W.col8 p i) ≤ _ at hu1
    unfold bnd
    linarith only [mul_le_mul_of_nonneg_left hu1 hp'.le,
      mul_le_mul_of_nonneg_left hn (powers_nn W.ha L i u)]
  have hh := single_le_sum (s:=univ) (f:=fun r => (W.A^L) i r*(W.col8 p r+M*Y r))
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (hnon r)) (mem_univ u)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hh
  have hsum : ∑ r, (W.A^L) i r*Y r = (W.A^(q-2)) i W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show L+(p-2)=q-2 by unfold L; omega]
  rw [W.mixSum,show p+L=q by unfold L; omega,hsum] at hh
  have hneg : W.col8 q i < 0 := W.inN.mp hqi
  have hm : M*(W.A^(q-2)) i W.j ≤ bnd*(-W.col8 p i) := by
    rw [eqi]
    exact (mul_le_mul_of_nonneg_left he hMpos.le).trans_eq (by unfold bnd L Y; ring)
  linarith only [hm,hlow,hh,hneg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.CommonPlace8
open Matrix Finset
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 5 j z y R)
include D

lemma lone : W.N 5 = {W.v 5} := by
  by_contra hn
  have h5 := W.v_in 5 (by decide)
  have hn' : W.N 5 = {W.v 7,W.v 8} := by
    have hsub : W.N 5 ⊆ {W.v 7,W.v 8} := by
      intro r hr
      rw [mem_insert,mem_singleton]
      exact D.fifthLater hr
    refine eq_of_subset_of_card_le hsub ?_
    by_contra! h
    have hh : (W.N 5).card ≤ 1 := by
      have := card_insert_le (W.v 7) ({W.v 8} : Finset _)
      rw [card_singleton] at this
      omega
    exact hn (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5)
      (by rw [card_singleton]; exact hh)).symm
  have h7 : W.v 7 ∈ W.N 5 := by simp [hn']
  have h8 : W.v 8 ∈ W.N 5 := by simp [hn']
  have h7' := W.v_in 7 (by decide)
  have h8' := W.v_in 8 (by decide)
  have h78 := (W.different 7 (by decide)).symm
  have h7t : W.TwiceFrom8 (W.v 7) := ⟨5,7,by decide,by decide,by decide,h7,h7'⟩
  have h8t : W.TwiceFrom8 (W.v 8) := ⟨5,8,by decide,by decide,by decide,h8,h8'⟩
  obtain ⟨t,ht,ht3,ht4,_⟩ := D.fullB (D.fifthIn h7) (D.fifthIn h8) h78 h7t h8t
  have h3 : W.N 3 = {W.v 3} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => e.symm ▸ W.v_in 3 (by decide)⟩
    by_cases hr : r ∈ W.suffix 5
    · rw [ht,mem_insert,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · have := twiceOnly8 (by decide : 5 < 7) h7 h7' h
        omega
      · have := twiceOnly8 (by decide : 5 < 8) h8 h8' h
        omega
      exact (ht3 h).elim
    rcases D.outside hr with rfl|rfl|rfl
    · exact (D.two 3 (by decide) (by decide) h).elim
    · rfl
    exact (W.near h (W.v_in 4 (by decide))).elim
  have h4 : W.N 4 = {W.v 4} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => e.symm ▸ W.v_in 4 (by decide)⟩
    by_cases hr : r ∈ W.suffix 5
    · rw [ht,mem_insert,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact (W.near h h7).elim
      · exact (W.near h h8).elim
      exact (ht4 h).elim
    rcases D.outside hr with rfl|rfl|rfl
    · exact (D.two 4 (by decide) (by decide) h).elim
    · exact (D.three 4 (by decide) (by decide) h).elim
    rfl
  have hf (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 4) : ∃ r ∈ W.N k, ∀ m < k, r ∉ W.N m :=
    W.backwardSplit8 (by decide : 4 ≤ 5) (by omega) (by omega) h78 hn' h7' h8'
  obtain ⟨r,hr,hb⟩ := hf 3 le_rfl (by decide)
  obtain ⟨l,hl,hc⟩ := hf 4 (by decide) le_rfl
  rw [h3,mem_singleton] at hr
  rw [h4,mem_singleton] at hl
  subst r l
  have hsmall {m : ℕ} (hm : m ≤ 2) {u : Fin 6} (hu : u ∈ W.N m) : u=W.v 2 ∨ u=t := by
    by_cases hh : u ∈ W.suffix 5
    · rw [ht,mem_insert,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|e
      · exact (twiceEarly8 h7t hm hu).elim
      · exact (twiceEarly8 h8t hm hu).elim
      exact .inr e
    rcases D.outside hh with e|rfl|rfl
    · exact .inl e
    · exact (hb m (by omega) hu).elim
    exact (hc m (by omega) hu).elim
  have h1 := (hsmall (by decide : 1 ≤ 2) (W.v_in 1 (by decide))).resolve_left
    (W.different 1 (by decide)).symm
  have h2 : W.N 2 = {W.v 2} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun h => (hsmall le_rfl h).resolve_right ?_,fun e => e.symm ▸ W.v_in 2 (by decide)⟩
    exact fun e => W.near (W.v_in 1 (by decide)) ((e.trans h1.symm) ▸ h)
  refine W.chainMaximum8 D.spec D.square (W.different 2 (by decide)).symm D.ne24
    (W.different 3 (by decide)).symm (D.trace D.out4 D.ne24 (W.different 3 (by decide)).symm)
    (W.fresh_lt (m:=2) (W.v_in 4 (by decide)) (hc 2 (by decide))).le h2 h3 h4 ?_
  intro r hr
  rcases D.fifthLater hr with rfl|rfl
  · exact ⟨7,by decide,by decide,h7'⟩
  exact ⟨8,by decide,by decide,h8'⟩

lemma noFive : False := by
  have hj := D.P.lt
  have hu := D.P.hi
  have h5 := W.v_in 5 (by decide)
  have hj6 : j ≠ 6 := by rintro rfl; exact W.near h5 D.returnAt
  have hret : W.v 5 ∈ W.N (5+2) ∨ W.v 5 ∈ W.N (5+3) := by
    rcases (show j=7 ∨ j=8 by omega) with rfl|rfl
    · exact .inl D.returnAt
    exact .inr D.returnAt
  have htx : W.TwiceFrom8 (W.v 5) := ⟨5,j,by decide,hj,hu,h5,D.returnAt⟩
  obtain ⟨b,hb,rb⟩ := W.towerPredecessor8 D.hz D.hy D.hR (by decide : 4 ≤ 5)
    (q:=3) le_rfl (m:=2) le_rfl rfl D.lone hret
  obtain ⟨c,hc,rc⟩ := W.towerPredecessor8 D.hz D.hy D.hR (by decide : 4 ≤ 5)
    (q:=4) (by decide) (m:=1) (by decide) rfl D.lone hret
  have hbc : b ≠ c := fun e => W.near hb (e.symm ▸ hc)
  have hcx : c ≠ W.v 5 := fun e => W.near hc (e.symm ▸ h5)
  have hn : W.v 5 ∉ W.N 3 := by
    intro h
    have := twiceOnly8 hj h5 D.returnAt h
    omega
  have hbx : b ≠ W.v 5 := fun e => hn (e ▸ hb)
  have ht := D.trace D.out4 D.ne24 (W.different 3 (by decide)).symm
  have hr := D.spec.pos
  have hcw : c ∈ W.suffix 5 := by
    by_contra ho
    have he : c = W.v 4 := by
      rcases D.outside ho with rfl|rfl|rfl
      · exact (D.two 4 (by decide) (by decide) hc).elim
      · exact (D.three 4 (by decide) (by decide) hc).elim
      rfl
    have hs := D.highTriple hbc hbx hcx (rb.omitEarly le_rfl)
      (rc.omitEarly (by decide)) (D.omitTwice htx) (W.v_in 3 (by decide))
    rw [← he] at ht
    linarith only [ht,hs,rc.2.2.1,hr]
  have htc : W.TwiceFrom8 c := by
    obtain ⟨k,hk,e⟩ := mem_image.mp hcw
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact ⟨4,k,by decide,hl,hu,hc,e ▸ W.v_in k hu⟩
  obtain ⟨t,he,ht3,_⟩ := D.fullB hcw (D.fifthIn h5) hcx htc htx
  have h3 : W.N 3 = {W.v 3} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => e.symm ▸ W.v_in 3 (by decide)⟩
    by_cases ho : r ∈ W.suffix 5
    · rw [he,mem_insert,mem_insert,mem_singleton] at ho
      rcases ho with rfl|rfl|rfl
      · exact (W.near h hc).elim
      · exact (hn h).elim
      exact (ht3 h).elim
    rcases D.outside ho with rfl|rfl|rfl
    · exact (D.two 3 (by decide) (by decide) h).elim
    · rfl
    exact (W.near h (W.v_in 4 (by decide))).elim
  rw [h3,mem_singleton] at hb
  subst b
  have hh := D.afterReady h3 rb le_rfl (W.v_in 4 (by decide))
  linarith only [ht,hh,rb.2.2.1,hr,D.spec.small,D.spec.diag (W.v 2)]
end NLA.Statements.MF15.Eight.CommonPlace8
