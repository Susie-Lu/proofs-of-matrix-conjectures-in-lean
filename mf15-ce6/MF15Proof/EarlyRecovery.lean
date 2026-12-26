import MF15Proof.SmallGains

/-! Retain the first omitted terms in a short return window. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma keepThird (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v} (hv : v ∈ W.N 1)
    {t} (ht : t ∈ W.suffix 2) (htn : t ∈ W.N 0) :
    89/100*R*W.s*(-W.col8 1 v) + W.A v t*W.col8 2 t ≤ W.col8 3 v := by
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have hout : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hx
      (singleton_subset_iff.mpr (mem_compl.mpr (hd v hv)))) ?_
    rw [hcard,card_pair hne]
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hvi : v ≠ i := fun e => hd _ hv (e.symm ▸ hi)
  have hxi : x ≠ i := fun e => mem_compl.mp hx (e.symm ▸ hi)
  have hsub : W.N 2 ⊆ {x,v,i} := by
    intro j hj
    by_cases hs : j ∈ W.suffix 2
    · simp [D.inside (by decide) hs hj,i]
    have hh := mem_compl.mpr hs
    rw [hout,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl <;> simp
  have htv : t ≠ v := fun e => hd _ hv (e ▸ ht)
  have htx : t ≠ x := fun e => mem_compl.mp hx (e ▸ ht)
  have hti : t ≠ i := by
    intro h
    have hq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
    have h0 : i ∈ W.N 0 := h ▸ htn
    exact (W.inN.mp h0).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
      (W.inN.mp hq) D.hq.ne 0 (by decide) (by have := D.hq; omega))
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A v r*W.col8 2 r)
    (subset_univ ({t,x,v,i} : Finset _)) (fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr (mem_insert.mpr (.inr (hsub (W.inN.mpr h'))))))
  rw [sum_insert (by simp [htx,htv,hti] : t ∉ ({x,v,i} : Finset _)),sum_insert (by simp [hne,hxi] : x ∉ ({v,i} : Finset _)),sum_pair hvi] at keep
  have hs : (∑ r, W.A v r*W.col8 2 r) = W.col8 3 v := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have hp : W.col8 2 v+W.s*W.col8 1 v = (W.A^2) v W.j := lev_pair W.hd W.hs 2 v W.j
  have hl : -(W.s*(W.A^2) v W.j) ≤ W.A v i*W.col8 2 i := D.iLoss v
  linarith only [keep,hs,hl,D.adjust hd hv (mem_compl.mp hx) hne,
    congrArg (fun y => W.A v v*y) hp,
    mul_le_mul_of_nonneg_right (D.under.trans (D.high (hd _ hv))) (powers_nn W.ha 2 v W.j)]

lemma keep (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v} (hv : v ∈ W.N 1)
    {L : ℕ} (hl : 2 ≤ L) (hm : 2+L ≤ 8) (hn : W.v (1+L) ∈ W.N 0) :
    (89/100*R)^(L-1)*(W.s*(-W.col8 1 v)) +
      W.A v (W.v (1+L))*W.col8 L (W.v (1+L)) ≤ W.col8 (1+L) v := by
  let t := W.v (1+L)
  have ht : t ∈ W.suffix 2 := mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩)
  by_cases he : L = 2
  · subst L
    rw [show 2-1=1 from rfl,pow_one,← mul_assoc]
    exact D.keepThird hd hv ht hn
  let d := 89/100*R
  have hv' : v ≠ t := fun e => hd v hv (e.symm ▸ ht)
  have hy : d*(W.A^L) v W.j + W.A v t*(W.A^L) t W.j ≤ (W.A^(1+L)) v W.j := by
    rw [add_comm 1 L,pow_succ',Matrix.mul_apply]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (D.high (hd _ hv))
      (powers_nn W.ha L v W.j)) _) ?_
    exact pair_lower (fun r => W.A v r*(W.A^L) r W.j) v t hv'
      (fun _ _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
  have ht' : W.col8 L t ≤ (W.A^L) t W.j := by
    have h' := no_third W.ha W.hd W.hl W.hs (W.inN.mp hn) (W.neg (1+L) (by omega))
      (by omega) (L-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at h'
    unfold col8
    linarith only [lev_pair W.hd W.hs L t W.j,mul_nonneg W.hs.le h']
  have hp : W.col8 L v + W.s*W.col8 (L-1) v = (W.A^L) v W.j := by
    unfold col8
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
    exact lev_pair W.hd W.hs L v W.j
  have hp' : W.col8 (1+L) v + W.s*W.col8 L v = (W.A^(1+L)) v W.j := by
    rw [add_comm 1 L]
    exact lev_pair W.hd W.hs (L+1) v W.j
  have h1 := D.steady hd hv (L-2)
  have h2 := D.steady hd hv (L-3)
  rw [show 2+(L-2)=L by omega] at h1
  rw [show 2+(L-3)=L-1 by omega] at h2
  change d^(L-1)*_ + W.A v t*W.col8 L t ≤ _
  rw [show L-1=L-2+1 by omega,pow_succ]
  change d^(L-2)*_ ≤ _ at h1
  change d^(L-3)*_ ≤ _ at h2
  rw [show L-2=L-3+1 by omega,pow_succ] at h1 ⊢
  linarith only [hy,hp',congrArg (fun x => d*x) hp,
    mul_le_mul_of_nonneg_left ht' (W.ha v t),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (show W.s ≤ d from D.under)),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (W.hs.le.trans (show W.s ≤ d from D.under)) W.hs.le)]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
def cover (W : Eight) (t : Fin 6) : Prop :=
  W.s*W.A (W.v 2) t ≤ ∑ v ∈ W.N 1, W.A (W.v 2) v*W.A v t

namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma covered (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ}
    (hl : 2 ≤ L) (hm : 2+L ≤ 8) (hn : W.v (1+L) ∈ W.N 0)
    (hcov : W.cover (W.v (1+L))) :
    (89/100:ℝ)^(L-1)*(W.s*R^(L-1))*W.X 2 ≤ W.col8 (2+L) (W.v 2) := by
  let t := W.v (1+L)
  let i := W.v 2
  let c := (89/100:ℝ)^(L-1)*(W.s*R^(L-1))
  have hh : (∑ r ∈ W.N 1, W.A i r * W.col8 1 r) ≤
      ∑ r, W.A i r * W.col8 1 r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hx => hn (W.inN.mpr hx))
  have hsum : (∑ r, W.A i r * W.col8 1 r) = -W.X 2 := by
    unfold col8 X
    rw [← Matrix.mul_apply,← lev_next W.hd W.s (1+1),neg_neg]
  rw [hsum] at hh
  have hr := D.h.pos
  have hs := W.hs
  have hh' : W.X 2 ≤ -(∑ r ∈ W.N 1, W.A i r * W.col8 1 r) := by linarith only [hh]
  have hkeep : c*W.X 2 + (∑ r ∈ W.N 1, W.A i r*W.A r t)*W.col8 L t ≤
      ∑ r ∈ W.N 1, W.A i r * W.col8 (1+L) r := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hh' (by unfold c; positivity)) le_rfl) ?_
    rw [← sum_neg_distrib,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun r h => ?_
    have h' := D.keep hd h hl hm hn
    rw [mul_pow] at h'
    unfold c t
    linarith only [mul_le_mul_of_nonneg_left h' (W.ha i r)]
  have hX : W.X (1+L) ≤ W.s*W.col8 L t := by
    have hp : W.col8 (1+L) t + W.s*W.col8 L t = (W.A^(1+L)) t W.j := by
      rw [add_comm 1 L]
      exact lev_pair W.hd W.hs (L+1) t W.j
    change -W.col8 (1+L) t ≤ _
    linarith only [hp,powers_nn W.ha (1+L) t W.j]
  have ht := pos_of_mul_pos_right ((W.xp (1+L) (by omega)).trans_le hX) W.hs.le
  have hno : W.v (2+L-1) ∉ W.N 1 := fun h => hd _ h
    (mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩))
  have hstep := W.relayStep hm hl (D.single hd (by omega)) _ hno
  rw [show 2+L-1=1+L by omega] at hstep
  change W.s*W.A i t ≤ ∑ r ∈ W.N 1, W.A i r*W.A r t at hcov
  refine le_trans ?_ hstep
  change c*W.X 2 ≤ (∑ r ∈ W.N 1, W.A i r * W.col8 (1+L) r) - W.A i t*W.X (1+L)
  linarith only [hkeep,mul_le_mul_of_nonneg_right hcov ht.le,
    mul_le_mul_of_nonneg_left hX (W.ha i t)]

lemma nextDifferent (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ}
    (hl : 2 ≤ L) (hm : 2+L ≤ 8) (hn : W.v (1+L) ∈ W.N 0)
    (hcov : W.cover (W.v (1+L))) : W.v (2+L) ≠ W.v 2 := by
  intro he
  have hh := W.neg (2+L) hm
  rw [he] at hh
  have hr := D.h.pos
  have hs := W.hs
  have hx := W.xp 2 (by decide)
  exact hh.not_ge (le_trans (by positivity) (D.covered hd hl hm hn hcov))

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable {W : Eight} {R ρ : ℝ} {q : ℕ}

lemma weakSource {t} (htn : t ∈ W.N 0) (hw : ¬W.cover t) :
    ∃ v ∈ W.N 1, W.A v t*W.col8 1 t < W.s*(-W.col8 1 v) := by
  let i := W.v 2
  by_contra! hh
  apply hw
  have ht : t ∉ W.N 1 := W.near htn
  have hp : 0 < W.col8 1 t := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 t W.j,powers_nn W.ha 1 t W.j,
      mul_neg_of_pos_of_neg W.hs (W.inN.mp htn)]
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A i r*W.col8 1 r)
    (subset_univ (insert t (W.N 1))) (fun r _ hr => mul_nonneg (W.ha _ _)
      (le_of_not_gt fun h => hr (mem_insert.mpr (.inr (W.inN.mpr h)))))
  rw [sum_insert ht] at h1
  have h2 : (∑ r, W.A i r*W.col8 1 r) < 0 := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
    exact W.neg 2 (by decide)
  have h3 : W.A i t*W.col8 1 t ≤ -(∑ r ∈ W.N 1, W.A i r*W.col8 1 r) := by
    linarith only [h1,h2]
  apply le_of_mul_le_mul_right _ hp
  change W.s*W.A i t*W.col8 1 t ≤ (∑ v ∈ W.N 1, W.A i v*W.A v t)*W.col8 1 t
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h3 W.hs.le) ?_
  rw [← sum_neg_distrib,mul_sum,sum_mul]
  refine sum_le_sum fun v hv => ?_
  linarith only [mul_le_mul_of_nonneg_left (hh v hv) (W.ha i v)]

namespace Small
variable (D : W.Small R ρ q)
include D
lemma excess {t v x} (ht : t ∈ W.suffix 2) (htn : t ∈ W.N 0)
    (hv : v ∈ W.N 1) (hv' : v ∉ W.suffix 2) (hx : x ∉ W.suffix 2) (hne : x ≠ v)
    (hw : W.A v t*W.col8 1 t < W.s*(-W.col8 1 v)) :
    W.A v v*(-W.col8 1 v) < W.A v x*W.col8 1 x := by
  have hout : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
      (singleton_subset_iff.mpr (mem_compl.mpr hv'))) ?_
    rw [card_compl,D.card,card_pair hne]; decide
  have hsub : W.N 0 ⊆ {x,v,t} := by
    intro r hr
    by_cases hh : r ∈ W.suffix 2
    · rcases (W.earlyFill D.card ht htn r hh).1 0 hr with ⟨h,_⟩|⟨_,e⟩
      · omega
      simp [e]
    have hm := mem_compl.mpr hh
    rw [hout,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simp
  have hxt : x ≠ t := fun e => hx (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv' (e.symm ▸ ht)
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A v r*W.col8 0 r)
    (subset_univ ({x,v,t} : Finset _)) (fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr (hsub (W.inN.mpr h'))))
  rw [sum_insert (by simp [hne,hxt] : x ∉ ({v,t} : Finset _)),sum_pair hvt] at keep
  have he : (∑ r, W.A v r*W.col8 0 r) = W.col8 1 v := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [he] at keep
  have pair (r) : -W.col8 1 r ≤ W.s*W.col8 0 r := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 r W.j,powers_nn W.ha 1 r W.j]
  linarith only [hw,mul_le_mul_of_nonneg_left keep W.hs.le,
    mul_le_mul_of_nonneg_left (pair v) (W.ha v v),
    mul_le_mul_of_nonneg_left (pair x) (W.ha v x),
    mul_le_mul_of_nonneg_left (pair t) (W.ha v t)]
end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D
lemma alternative (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {t} (ht : t ∈ W.suffix 2) (htn : t ∈ W.N 0) (hw : ¬W.cover t) :
    (W.N 1).card ≤ 1 ∧ (W.N 2).card ≤ 1 ∧
    (89/100*R)^2*W.X 1 ≤ W.col8 3 (W.v 1) := by
  obtain ⟨v,hv,hwv⟩ := weakSource htn hw
  have hv' := hd v hv
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have hout : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hx
      (singleton_subset_iff.mpr (mem_compl.mpr hv'))) ?_
    rw [hcard,card_pair hne]
  have outside (r) (hr : r ∉ W.suffix 2) : r = x ∨ r = v := by
    have hh := mem_compl.mpr hr
    rwa [hout,mem_insert,mem_singleton] at hh
  have hx' := mem_compl.mp hx
  have hh := D.excess ht htn hv hv' hx' hne hwv
  have hV : 0 < -W.col8 1 v := neg_pos.mpr (W.inN.mp hv)
  have hx1 := pos_of_mul_pos_right ((mul_nonneg (W.ha _ _) hV.le).trans_lt hh) (W.ha _ _)
  have eq (r) (hr : r ∈ W.N 1) : r = v :=
    (outside r (hd _ hr)).resolve_left fun e => (W.inN.mp (show x ∈ W.N 1 from e ▸ hr)).not_ge hx1.le
  have h1 : (W.N 1).card ≤ 1 := card_le_one.mpr fun r hr u hu => (eq r hr).trans (eq u hu).symm
  have hr := D.h.pos
  have ha := D.high hx'
  have hb := D.high hv'
  have hlow : W.A x x*W.col8 1 x + W.A x v*W.col8 1 v ≤ W.col8 2 x :=
    W.only_lower hv h1 hne
  have hx2 : (89/100*R)^2*(-W.col8 1 v) ≤ W.A v x*W.col8 2 x := by
    linarith only [mul_le_mul_of_nonneg_left hlow (W.ha v x),
      mul_le_mul_of_nonneg_left hh.le (W.ha x x),
      mul_le_mul_of_nonneg_right (D.highPair hx' hv' hne) hV.le,
      mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 89/100*R*(-W.col8 1 v))]
  have hx2' : 0 < W.col8 2 x := pos_of_mul_pos_right ((by positivity : 0 < (89/100*R)^2*(-W.col8 1 v)).trans_le hx2) (W.ha _ _)
  have uniq (r) (hn : r ∈ W.N 2) : r = W.v 2 := by
    by_cases hi : r ∈ W.suffix 2
    · exact D.inside le_rfl hi hn
    rcases outside r hi with e|e
    · exact ((W.inN.mp (show x ∈ W.N 2 from e ▸ hn)).not_ge hx2'.le).elim
    exact (W.near hv (e ▸ hn)).elim
  refine ⟨h1,card_le_one.mpr fun r hr u hu => (uniq r hr).trans (uniq u hu).symm,?_⟩
  change _*(-W.col8 1 (W.v 1)) ≤ _
  rw [eq _ (W.v_in 1 (by decide))]
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hvi : v ≠ i := fun e => hv' (e.symm ▸ hi)
  have hxi : x ≠ i := fun e => hx' (e.symm ▸ hi)
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A v r*W.col8 2 r)
    (subset_univ ({x,v,i} : Finset _)) (fun r _ hn =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn (by simp [uniq r (W.inN.mpr h'),i])))
  rw [sum_insert (by simp [hne,hxi] : x ∉ ({v,i} : Finset _)),sum_pair hvi] at keep
  have hs : (∑ r, W.A v r*W.col8 2 r) = W.col8 3 v := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have hp : W.col8 2 v+W.s*W.col8 1 v = (W.A^2) v W.j := lev_pair W.hd W.hs 2 v W.j
  have hl : -(W.s*(W.A^2) v W.j) ≤ W.A v i*W.col8 2 i := D.iLoss v
  linarith only [keep,hs,hl,hx2,congrArg (fun y => W.A v v*y) hp,
    mul_le_mul_of_nonneg_right (D.under.trans hb) (powers_nn W.ha 2 v W.j),
    mul_nonneg (mul_nonneg (W.ha v v) W.hs.le) hV.le]
end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma start (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ}
    (hl : 2 ≤ L) (hm : 2+L ≤ 8) (hinit : W.A (W.v 3) (W.v 2) *
        ((89/100:ℝ)^(L-1)*(W.s*R^(L-1))*W.X 2 - W.col8 (2+L) (W.v 2)) ≤
      1/6*(W.s*R^(L-1))*W.X 3) :
    let t := W.s*R^(L-1)
    ((89/100:ℝ)^(L-1) - 1/6)*t*W.X 3 ≤ ∑ r ∈ W.N 2, W.A (W.v 3) r*W.col8 (2+L) r := by
  intro t
  let c := (89/100:ℝ)^(L-1)*t
  let e := W.v 3
  let i := W.v 2
  have hr := D.h.pos
  have hs := W.hs
  have hc : 0 ≤ c := by unfold c t; positivity
  have h1 : c*(W.A e i*(-W.col8 2 i)) - 1/6*t*W.X 3 ≤ W.A e i*W.col8 (2+L) i := by
    change W.A e i * (c*W.X 2 - W.col8 (2+L) i) ≤ 1/6*t*W.X 3 at hinit
    change c*(W.A e i*W.X 2) - _ ≤ _
    linarith only [hinit]
  have h2 : c*(∑ r ∈ (W.N 2).erase i, W.A e r*(-W.col8 2 r)) ≤
      ∑ r ∈ (W.N 2).erase i, W.A e r*W.col8 (2+L) r := by
    rw [mul_sum]
    refine sum_le_sum fun r h => ?_
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    have ho : r ∉ W.suffix 2 := fun he => hne (D.inside (by decide) he hx)
    have hh := D.outsideGrowth hd ho hx (L-1)
    rw [mul_pow,show 3+(L-1)=2+L by omega] at hh
    unfold c t
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha e r)]
  have h3 : W.X 3 ≤ ∑ r ∈ W.N 2, W.A e r*(-W.col8 2 r) := by
    simp_rw [mul_neg,sum_neg_distrib]
    have hh : (∑ r ∈ W.N 2, W.A e r * W.col8 2 r) ≤ ∑ r, W.A e r * W.col8 2 r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun hx => hn (W.inN.mpr hx))
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd W.s (2+1)] at hh
    exact neg_le_neg hh
  have hi : i ∈ W.N 2 := W.v_in 2 (by decide)
  rw [← add_sum_erase _ _ hi] at h3 ⊢
  change _ ≤ W.A e i*W.col8 (2+L) i + ∑ r ∈ (W.N 2).erase i, W.A e r*W.col8 (2+L) r
  have hh := mul_le_mul_of_nonneg_left h3 hc
  unfold c at hh h1 h2
  linarith only [hh,h1,h2]

lemma following (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {p L : ℕ} (hp : 3 ≤ p) (hl : 2 ≤ L) (hpl : p+L ≤ 8) (heq : W.v (p+L) = W.v p)
    (hinit : W.A (W.v 3) (W.v 2) *
        ((89/100:ℝ)^(L-1)*(W.s*R^(L-1))*W.X 2 - W.col8 (2+L) (W.v 2)) ≤
      1/6*(W.s*R^(L-1))*W.X 3)
    (hj : ∀ i, 3 ≤ i → i ≤ p → W.lateIn i L) : False := by
  have hr := D.h.pos
  have hsp := W.hs
  let c := fun i : ℕ => (89/100:ℝ)^(L-1) - (i-1:ℝ)/6
  let t := W.s*R^(L-1)
  have ht : 0 ≤ t := by unfold t; positivity
  have gain (i : ℕ) (hi : 3 ≤ i) (him : i ≤ p) :
      c i*t*W.X i ≤ W.col8 (i+L) (W.v i) := by
    induction i,hi using Nat.le_induction with
    | base =>
      have hiL : 3+L ≤ 8 := by omega
      have hd' := W.laterDebit D.h (fun k hk _ => D.single hd hk) le_rfl hl hiL
        (hj _ (by decide) him)
      have ha := paySecond (W:=W) (m:=2+L) (by omega) (D.single hd (by omega)) (W.v 3)
      rw [show 2+L+1=3+L by omega] at ha
      rw [show 3+L-1=2+L by omega] at hd'
      have hf := D.start hd hl (by omega) hinit
      unfold c t
      push_cast
      linarith only [ha,hf,hd']
    | succ i hi ih =>
      have hiL : i+1+L ≤ 8 := by omega
      have hd' := W.laterDebit D.h (fun k hk _ => D.single hd hk) (by omega : 3 ≤ i+1) hl hiL (hj _ (by omega) him)
      have ih' := ih (by omega)
      have hcoef : 0 ≤ c i := relayCoeff (by omega : 2 ≤ i) hl (by omega)
      have hne : W.v (i+1+L-1) ∉ ({W.v i} : Finset (Fin 6)) := by
        rw [show i+1+L-1=i+L by omega,mem_singleton]
        intro hh
        have hx : 0 ≤ W.col8 (i+L) (W.v i) :=
          (mul_nonneg (mul_nonneg hcoef ht) (W.xp i (by omega)).le).trans ih'
        rw [← hh] at hx
        exact (W.neg (i+L) (by omega)).not_ge hx
      have ha := W.relayStep hiL hl (D.single hd (by omega)) _ hne
      rw [sum_singleton] at ha
      rw [show i+1+L-1=i+L by omega] at ha hd'
      have hmul := mul_le_mul_of_nonneg_left ih' (W.ha (W.v (i+1)) (W.v i))
      have hX := mul_le_mul_of_nonneg_left (W.simple_drop (by omega : i < 8) (D.single hd hi))
        (mul_nonneg hcoef ht)
      have hstep : c (i+1) = c i - 1/6 := by unfold c; push_cast; ring
      rw [hstep]
      change _ ≤ 1/6*t*W.X (i+1) at hd'
      linarith only [hX,hmul,ha,hd']
  have hh := gain p hp le_rfl
  rw [← heq] at hh
  exact (W.neg (p+L) (by omega)).not_ge
    ((mul_nonneg (mul_nonneg (show 0 ≤ c p from relayCoeff (by omega : 2 ≤ p) hl hpl) ht)
      (W.xp p (by omega)).le).trans hh)

lemma afterCover (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {p L : ℕ} (hp : 3 ≤ p) (hl : 2 ≤ L) (hpl : p+L ≤ 8) (heq : W.v (p+L) = W.v p)
    (hn : W.v (1+L) ∈ W.N 0) (hcov : W.cover (W.v (1+L)))
    (hj : ∀ i, 3 ≤ i → i ≤ p → W.lateIn i L) : False := by
  have hr := D.h.pos
  have hs := W.hs
  have hx := W.xp 3 (by decide)
  exact D.following hd hp hl hpl heq
    ((mul_nonpos_of_nonneg_of_nonpos (W.ha _ _)
      (sub_nonpos.mpr (D.covered hd hl (by omega) hn hcov))).trans (by positivity)) hj

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma forced (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {t} (ht' : t ∈ W.suffix 2) (ht : t ∈ W.N 0) (hw : ¬W.cover t) : W.v 3 = t := by
  obtain ⟨h1,_,hg'⟩ := D.alternative hd ht' ht hw
  have h3 := D.single hd (by decide : 3 ≤ 3)
  have hf := W.earlyFill D.card ht' ht
  have hg : 3/5*R^2*W.X 1 ≤ W.col8 3 (W.v 1) := by
    linarith only [hg',mul_nonneg (sq_nonneg R) (W.xp 1 (by decide)).le]

  by_contra ht3
  have hn : W.v 3 ∉ W.N 0 := fun hn0 => by
    rcases (hf (W.v 3) (mem_image_of_mem W.v (show 3 ∈ Icc 2 8 by decide))).1 0 hn0 with ⟨e,_⟩|⟨_,e⟩
    · omega
    exact ht3 e
  obtain ⟨-,p,r,hpr,hp,hr'⟩ := hf (W.v 3) (mem_image_of_mem W.v (show 3 ∈ Icc 2 8 by decide))
  have last (m) (hh : W.earlyHit t m (W.v 3)) : 3 ≤ m ∧ m ≤ 8 ∧ W.v m = W.v 3 := by
    rcases hh with ⟨ha,hb',e⟩|⟨_,e⟩
    · have : m ≠ 2 := by rintro rfl; exact W.different 2 (by decide) e.symm
      exact ⟨by omega,hb',e⟩
    exact False.elim (hn (e.symm ▸ ht))
  obtain ⟨hp',-⟩ := last _ hp
  obtain ⟨-,hr',er⟩ := last _ hr'
  exact h3.not_gt (W.repeatThird D.h hc (D.high (hd _ (W.v_in 1 (by decide)))) hg h1
    (q:=r) (by omega) hr' (er ▸ W.v_in _ hr'))

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma strong (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {x} (hx : x ∉ W.suffix 2)
    (hn : x ∈ W.N 2) :
    (89/100*R)^2*(-W.col8 2 x) ≤ W.col8 4 x := by
  let v := W.v 1
  have hv : v ∈ W.N 1 := W.v_in 1 (by decide)
  have hne : x ≠ v := fun e => W.near hv (e ▸ hn)
  have ht : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
      (singleton_subset_iff.mpr (mem_compl.mpr (hd v hv)))) ?_
    rw [card_compl,D.card,card_pair hne]; decide
  have h (y) (hy : y ∈ W.N 1) : y = v := by
    have hh := mem_compl.mpr (hd _ hy)
    rw [ht,mem_insert,mem_singleton] at hh
    exact hh.resolve_left fun e => W.near hy (e.symm ▸ hn)
  have hu : (W.N 1).card ≤ 1 := card_le_one.mpr fun i hi j hj => (h i hi).trans (h j hj).symm
  have hlow := W.only_lower hv hu hne
  change W.A x x*W.col8 1 x+W.A x v*W.col8 1 v ≤ W.col8 2 x at hlow
  have hZ : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hn)
  have hV : 0 < -W.col8 1 v := neg_pos.mpr (W.inN.mp hv)
  have hp : (W.A x x+W.s)*(-W.col8 2 x) ≤ W.s*W.A x v*(-W.col8 1 v) := by
    linarith only [mul_le_mul_of_nonneg_left hlow W.hs.le,
      mul_le_mul_of_nonneg_left (D.second x) (W.ha x x)]
  have hsum : W.A x x*(W.A^3) x W.j+W.A x v*(W.A^3) v W.j ≤ (W.A^4) x W.j := by
    rw [pow_succ' W.A 3,Matrix.mul_apply]
    exact pair_lower (fun r => W.A x r*(W.A^3) r W.j) x v hne
      (fun _ _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
  have pair (k j) : W.col8 (k+1) j+W.s*W.col8 k j = (W.A^(k+1)) j W.j :=
    lev_pair W.hd W.hs (k+1) j W.j
  have h3 : W.s*(-W.col8 2 x) ≤ W.col8 3 x := by
    linarith only [pair 2 x,powers_nn W.ha 3 x W.j]
  let d := 89/100*R
  have hr := D.h.pos
  have hs := W.hs
  have hd' : 0 < d := by unfold d; positivity
  have h3v : (d+W.s)*(W.s*(-W.col8 1 v)) ≤ (W.A^3) v W.j := by
    unfold d
    linarith only [D.gain hd hv,pair 2 v,mul_le_mul_of_nonneg_left (D.second v) W.hs.le]
  have ha : d ≤ W.A x x := D.high hx
  change d^2*(-W.col8 2 x) ≤ _
  linarith only [hsum,pair 3 x,congrArg (fun y => W.A x x*y) (pair 2 x),
    mul_le_mul_of_nonneg_left hp (add_pos hd' hs).le,mul_le_mul_of_nonneg_left h3v (W.ha x v),
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (D.under.trans (D.high hx))),
    mul_le_mul_of_nonneg_right ha (mul_pos hd' hZ).le,
    mul_nonneg (mul_nonneg (W.ha x x) W.hs.le) hZ.le,
    mul_nonneg (mul_pos hd' hs).le hZ.le]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma escape (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    (hl : 2*W.A (W.v 3) (W.v 2)*W.X 2 < W.X 3) :
    ∃ x ∉ W.suffix 2, x ∈ W.N 2 ∧ W.X 4 ≤ 2*(W.A^2) (W.v 4) x*(-W.col8 2 x) := by
  let v := W.v 1
  let i := W.v 2
  let u := W.v 3
  have hv := W.v_in 1 (by decide)
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have hout : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hx
      (singleton_subset_iff.mpr (mem_compl.mpr (hd _ hv)))) ?_
    rw [hcard,card_pair hne]
  have hx' := mem_compl.mp hx
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hxi : x ≠ i := fun e => hx' (e.symm ▸ hi)
  have hsub : W.N 2 ⊆ {x,i} := by
    intro r hr
    rw [mem_insert,mem_singleton]
    by_cases hh : r ∈ W.suffix 2
    · exact .inr (D.inside le_rfl hh hr)
    have hm := mem_compl.mpr hh
    rw [hout,mem_insert,mem_singleton] at hm
    exact .inl (hm.resolve_right fun e => W.near hv (by rw [e] at hr; exact hr))
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
    (subset_univ ({x,i} : Finset _)) (fun r _ hn =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn (hsub (W.inN.mpr h'))))
  rw [sum_pair hxi] at keep
  have hs : (∑ r, W.A u r*W.col8 2 r) = -W.X 3 := by
    unfold col8 X
    rw [← Matrix.mul_apply,← lev_next W.hd,neg_neg]
  have hh : W.X 3 ≤ 2*W.A u x*(-W.col8 2 x) := by
    change 2*W.A u i*(-W.col8 2 i) < _ at hl
    linarith only [hs,keep,hl]
  have hp := pos_of_mul_pos_right ((W.xp 3 (by decide)).trans_le hh)
    (mul_nonneg (by norm_num) (W.ha _ _))
  refine ⟨x,hx',W.inN.mpr (neg_pos.mp hp),?_⟩
  have h3 : W.X 4 ≤ W.A (W.v 4) u*W.X 3 :=
    W.simple_drop (by decide : 3 < 8) (D.single hd le_rfl)
  linarith only [h3,mul_le_mul_of_nonneg_left hh (W.ha (W.v 4) u),
    mul_le_mul_of_nonneg_right (square_edge W.ha (W.v 4) u x) hp.le]

lemma doubleBound (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {r : ℕ} (hr : 4 < r) (hm : r ≤ 8) (he : W.v r = W.v 4) :
    W.X 3 ≤ 2*W.A (W.v 3) (W.v 2)*W.X 2 := by
  by_contra! hh
  obtain ⟨x,hx,hn,ha⟩ := D.escape hd hh
  let d := 89/100*R
  let z := W.v 4
  let L := r-4
  have hr' : r ≠ 5 := by rintro rfl; exact W.different 4 (by decide) he
  have hl : 2 ≤ L := by unfold L; omega
  have hl' : L ≤ 4 := by unfold L; omega
  have hR := D.h.pos
  have hd' : 0 < d := by unfold d; positivity
  have hx' : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hn)
  have hpay : d^2*(-W.col8 2 x) ≤ W.col8 4 x := D.strong hd hx hn
  have hcost : 2*(W.A^L) z z ≤ d^L := by
    have hpow : R^L ≤ 2*d^L := by
      unfold d
      rw [mul_pow,← mul_assoc]
      have hh : (1:ℝ) ≤ 2*(89/100:ℝ)^L := by
        interval_cases L <;> norm_num
      exact le_mul_of_one_le_left (pow_nonneg hR.le _) hh
    have hb : 4*(W.A^L) z z ≤ R^L := hc _ 4 r (by decide) hr hm (W.v_in 4 (by decide))
      (show W.v 4 ∈ W.N r from he ▸ W.v_in r hm)
    linarith only [hpow,hb]
  have hxz : x ≠ z := fun e => hx (e.symm ▸
    (show z ∈ W.suffix 2 from mem_image_of_mem W.v (by decide : 4 ∈ Icc 2 8)))
  have hbad : (W.A^L) z x*W.col8 4 x + (W.A^L) z z * (-W.X 4) < 0 := by
    rw [show -W.X 4 = W.col8 4 z from neg_neg _]
    have hb := pair_lower (fun j => (W.A^L) z j * W.col8 4 j) x z hxz (fun j _ hj =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => hj
        (card_le_one.mp (D.unique le_rfl) j (W.inN.mpr h) z (W.v_in 4 (by decide)))))
    refine hb.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 4+1+L=r+1 by unfold L; omega]
    exact W.inN.mp (show W.v 4 ∈ W.N r from he ▸ W.v_in r hm)
  have hpush (k : ℕ) : d^k*(W.A^2) z x ≤ (W.A^(2+k)) z x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (2+k),Matrix.mul_apply]
      refine le_trans ?_ (single_le_sum (f:=fun j => (W.A^(2+k)) z j*W.A j x)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
      rw [mul_comm _ (W.A x x)]
      exact mul_le_mul (D.high hx) ih (mul_nonneg (pow_nonneg hd'.le _) (powers_nn W.ha _ _ _)) (W.ha x x)
  have he' := hpush (L-2)
  rw [show 2+(L-2)=L by omega] at he'
  have hfinal : d^L*W.X 4 ≤ 2*((W.A^L) z x*W.col8 4 x) := by
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hd'.le _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul he' hpay (mul_nonneg (sq_nonneg d) hx'.le) (powers_nn W.ha _ _ _)) (by norm_num))
    rw [show d^L = d^(L-2)*d^2 by rw [← pow_add,Nat.sub_add_cancel hl]]
    unfold z
    exact le_of_eq (by ring)
  linarith only [hfinal,hbad,mul_le_mul_of_nonneg_right hcost (W.xp 4 (by decide)).le]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma remainder (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ} (hl : 2 ≤ L) (hm : 2+L ≤ 8) :
    (89/100:ℝ)^(L-1)*(W.s*R^(L-1))*W.X 2 - W.col8 (2+L) (W.v 2) ≤
    W.A (W.v 2) (W.v (1+L))*W.X (1+L) := by
  have hn : W.v (2+L-1) ∉ W.N 1 := fun hh => hd _ hh
    (mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩))
  have ha := W.relayStep hm hl (D.single hd (by omega)) _ hn
  rw [show 2+L-1=1+L by omega] at ha
  linarith only [ha,D.feed hd hl]

lemma cut (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {r : ℕ} (hr : 4 < r) (hm : r ≤ 8) (he : W.v r = W.v 4)
    {L : ℕ} (hl : 2 ≤ L) (hm' : 2+L ≤ 8) (hj : W.lateIn 2 L) :
    W.v (2+L) ≠ W.v 2 := by
  intro h
  let e := W.A (W.v 3) (W.v 2)
  let c := W.s*R^(L-1)
  have hr' := D.h.pos
  have hs := W.hs
  have hp : 0 < c := by unfold c; positivity
  have he' : 0 < e := W.edge 2 (by decide)
  have ht : (1:ℝ)/3 ≤ (89/100:ℝ)^(L-1) := by
    have : L ≤ 6 := by omega
    interval_cases L <;> norm_num
  have hrem := D.remainder hd hl hm'
  have hneg : W.col8 (2+L) (W.v 2) < 0 := by rw [← h]; exact W.neg _ hm'
  have hbound := D.doubleBound hd hc hr hm he
  have ha := D.debit hd hl hm' hj
  unfold c at hp
  unfold e at he'
  linarith only [mul_le_mul_of_nonneg_left hrem he'.le,ha,
    mul_le_mul_of_nonneg_left hbound hp.le,
    mul_le_mul_of_nonneg_right ht (mul_pos he' (mul_pos hp (W.xp 2 (by decide)))).le,
    mul_neg_of_pos_of_neg he' hneg]

lemma short (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {p L : ℕ} (hp : 3 ≤ p) (hl : 3 ≤ L) (hpl : p+L ≤ 8) (heq : W.v (p+L) = W.v p)
    (he : W.v (1+L) = W.v 2) (h2 : W.lateIn 2 (L-1))
    (hj : ∀ i, 3 ≤ i → i ≤ p → W.lateIn i L) : False := by
  refine D.following hd hp (by omega) hpl heq ?_ hj
  refine (mul_le_mul_of_nonneg_left (D.remainder hd (by omega : 2 ≤ L) (by omega))
    (W.ha (W.v 3) (W.v 2))).trans ?_
  have ha := D.debit hd (by omega : 2 ≤ L-1) (by omega) h2
  rw [show 1+(L-1)=L by omega] at ha
  have hb := W.simple_drop (by omega : L < 8) (D.single hd hl)
  rw [add_comm L 1,he] at hb
  have hr := D.h.pos
  have hs := W.hs
  have hdiag : W.A (W.v 2) (W.v 2) ≤ R := by
    have hx := D.h.thin 2 q le_rfl D.hq D.hm D.he
    have hy : W.D 2 ≤ ∑ m ∈ Icc 2 8, W.D m :=
      single_le_sum (fun m _ => W.d_nn m) (by decide : 2 ∈ Icc 2 8)
    change W.D 2 ≤ R
    by_contra! h'
    linarith only [hx,pow_le_pow_left₀ hr.le (h'.le.trans hy) 2,sq_nonneg R]
  have hmul : W.A (W.v 3) (W.v 2)*W.X (1+L) ≤
      1/6*(W.s*R^(L-1-1))*W.X 3 := by
    linarith only [ha,mul_le_mul_of_nonneg_left hb (W.ha (W.v 3) (W.v 2))]
  have hsize := mul_le_mul hdiag hmul
    (mul_nonneg (W.ha _ _) (W.xp (1+L) (by omega)).le) hr.le
  rw [he]
  rw [show L-1=L-1-1+1 by omega,pow_succ]
  linarith only [hsize]

end Small
end NLA.Statements.MF15.Eight
