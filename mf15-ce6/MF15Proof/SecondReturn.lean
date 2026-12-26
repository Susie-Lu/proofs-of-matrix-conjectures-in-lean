import MF15Proof.BackTransfer

/-! Exclude every selected return from level two. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma third (r : Fin 6) :
    W.col8 3 r = (W.A^3) r W.j-W.s*(W.A^2) r W.j+W.s^2*W.col8 1 r := by
  unfold col8
  linarith only [lev_pair W.hd W.hs 3 r W.j,congrArg (fun x => W.s*x) (lev_pair W.hd W.hs 2 r W.j)]

lemma ystep (r : Fin 6) : W.A r r*(W.A^2) r W.j ≤ (W.A^3) r W.j := by
  rw [show 3=2+1 from rfl,pow_succ' W.A 2,Matrix.mul_apply]
  exact single_le_sum (f:=fun x => W.A r x*(W.A^2) x W.j)
    (fun x _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ r)

lemma highThird :
    (W.A^3) u W.j/2+W.s^2*W.col8 1 u ≤ W.col8 3 u := by
  have h : 2*W.s ≤ W.A u u := by linarith only [D.hs,D.small.high D.hu,D.spec.pos]
  linarith only [D.third u,D.ystep u,mul_le_mul_of_nonneg_right h (powers_nn W.ha 2 u W.j)]

lemma cover (hv : v ∈ W.N 2) :
    -(W.A v v-89/100*R)*W.col8 1 v ≤ W.A v u*W.col8 1 u := by
  have h0 := (W.innerStep D.card D.ht D.hn u).1
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h0
  have h1 : 0 ≤ W.col8 1 v := le_of_not_gt fun hh => W.near (W.inN.mpr hh) hv
  have hh : 0 ≤ W.A u u*W.col8 1 u+W.A u v*W.col8 1 v := by
    rcases le_total (W.col8 1 u) 0 with h|h
    · linarith only [h0,mul_nonpos_of_nonneg_of_nonpos W.hs.le h,
        mul_nonneg (W.ha u t) D.vp.le]
    exact add_nonneg (mul_nonneg (W.ha _ _) h) (mul_nonneg (W.ha _ _) h1)
  apply le_of_mul_le_mul_left _ (D.dpos.trans_le (D.small.high D.hu))
  linarith only [mul_le_mul_of_nonneg_right (D.small.highPair D.hu D.hv D.huv) h1,
    mul_nonneg (W.ha v u) hh]

lemma fourthGain (hne : W.v 3 ≠ t) (hv : v ∈ W.N 2) :
    2/5*R*(W.s*(-W.col8 2 v)) ≤ W.col8 4 v := by
  let F := fun r => W.A v r*(W.col8 3 r+W.s*(W.A^2) r W.j)
  have hf (r) (hu : r ≠ u) (hv : r ≠ v) : 0 ≤ F r := by
    refine mul_nonneg (W.ha _ _) ?_
    by_cases h3 : r ∈ W.N 3
    · have h1 : 0 ≤ W.col8 1 r := by
        by_contra! hn
        have hh := W.innerEarly D.card D.ht D.hn le_rfl (W.inN.mpr hn)
        rw [D.inner,mem_insert,mem_insert,mem_singleton] at hh
        have he := hh.resolve_left hu |>.resolve_left hv
        subst r
        exact hne (D.small.inside (by decide) D.ht h3).symm
      linarith only [D.third r,mul_nonneg (sq_nonneg W.s) h1,powers_nn W.ha 3 r W.j]
    exact add_nonneg (le_of_not_gt fun hh => h3 (W.inN.mpr hh))
      (mul_nonneg W.hs.le (powers_nn W.ha _ _ _))
  have h := pair_lower F u v D.huv hf
  have he : ∑ r, F r = W.col8 4 v+W.s*(W.A^3) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) W.s,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at h
  unfold F at h
  have hp := D.small.high D.hv
  have hr := D.spec.pos
  have hs : W.s ≤ W.A v v := D.small.under.trans hp
  have h2 : W.col8 2 v+W.s*W.col8 1 v = (W.A^2) v W.j := lev_pair W.hd W.hs 2 _ _
  have h3 : W.col8 3 v+W.s*W.col8 2 v = (W.A^3) v W.j := lev_pair W.hd W.hs 3 _ _
  have hv' : 0 < -W.col8 2 v := neg_pos.mpr (W.inN.mp hv)
  linarith only [h,congrArg (fun x => W.A v v*x) h3,
    mul_le_mul_of_nonneg_left (D.cover hv) (sq_nonneg W.s),
    congrArg (fun x => (W.A v v-89/100*R)*W.s*x) h2,
    mul_le_mul_of_nonneg_left (D.highThird) (W.ha v u),
    mul_nonneg (sub_nonneg.mpr hs) (powers_nn W.ha 3 v W.j),
    mul_nonneg (W.ha v u) (powers_nn W.ha 3 u W.j),
    mul_nonneg (W.ha v u) (mul_nonneg W.hs.le (powers_nn W.ha 2 u W.j)),
    mul_nonneg (mul_pos hr W.hs).le (powers_nn W.ha 2 v W.j),mul_pos (mul_pos hr W.hs) hv']

lemma spinGain (hne : W.v 3 ≠ t) {k : ℕ} (hk : 4 ≤ k) (hm : k ≤ 8) :
    (2/5*R)^(k-3)*(W.s*max 0 (-W.col8 2 v)) ≤ W.col8 k v := by
  by_cases hv : v ∈ W.N 2
  · have hh := W.rotatePair D.spec (m:=1) hv
      (by linarith only [D.small.high D.hv,D.spec.pos]) (by linarith only [D.hs,D.spec.pos])
      (D.fourthGain hne hv) (k-3)
    rw [max_eq_right (show 0 ≤ -W.col8 2 v from (neg_pos.mpr (W.inN.mp hv)).le)]
    rwa [show 1+2+(k-3)=k by omega] at hh
  rw [max_eq_left (neg_nonpos.mpr (show 0 ≤ W.col8 2 v from
    le_of_not_gt fun hh => hv (W.inN.mpr hh))),mul_zero,mul_zero]
  apply le_of_not_gt
  intro hh
  have e := card_le_one.mp (D.small.unique hk) _ (W.inN.mpr hh) _ (W.v_in k hm)
  exact D.hv (e.symm ▸ (show W.v k ∈ W.suffix 2 from
    mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,hm⟩ : k ∈ Icc 2 8)))

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma fourEq : W.v 4 = W.v 2 := D.four ▸ D.he

lemma later (hne : W.v 3 ≠ t) :
    ∃ L, 2 ≤ L ∧ L ≤ 5 ∧ W.v (3+L) = W.v 3 := by
  have h3 : W.v 3 ∈ W.innerSet t := mem_erase.mpr
    ⟨hne,mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)⟩
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn h3
  have h2 : W.v 3 ≠ W.v 2 := fun e => W.near (W.v_in 2 (by decide)) (e ▸ W.v_in 3 (by decide))
  have ha' : a ≠ 2 := by rintro rfl; exact h2 ea.symm
  have hb' : b ≠ 4 := by rintro rfl; exact h2 (eb.symm.trans D.fourEq)
  exact ⟨b-3,by omega,by omega,by rwa [show 3+(b-3)=b by omega]⟩

lemma other :
    ∃ a b, 5 ≤ a ∧ a+2 ≤ b ∧ b ≤ 8 ∧ W.v a ≠ W.v 3 ∧ W.v b = W.v a := by
  obtain ⟨y,z,hyz,hp⟩ := W.fivePair D.card D.ht D.hn
  have hx : ∃ x ∈ (W.innerSet t).erase (W.v 2), x ≠ W.v 3 := by
    rw [hp]
    by_cases h : y = W.v 3
    · exact ⟨z,by simp,by rw [← h]; exact hyz.symm⟩
    exact ⟨y,by simp,h⟩
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨hi,hm⟩ := mem_erase.mp hx
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn hm
  have ha2 : a ≠ 2 := by rintro rfl; exact hi ea.symm
  have ha3 : a ≠ 3 := by rintro rfl; exact hx' ea.symm
  have ha4 : a ≠ 4 := by rintro rfl; exact hi (ea.symm.trans D.fourEq)
  have hab' : b ≠ a+1 := by
    rintro rfl
    exact W.near (W.v_in a (by omega)) ((eb.trans ea.symm) ▸ W.v_in (a+1) hb)
  exact ⟨a,b,by omega,by omega,hb,by rwa [ea],eb.trans ea.symm⟩

lemma cost {a b L : ℕ} (hl : 2 ≤ L) (ha : L < a) (hab : a < b) (hb : b ≤ 8)
    (he : W.v b = W.v a) :
    (W.A^L) (W.v a) (W.v a) ≤ W.s*(R*(R/2)^(L-2)/6) := by
  obtain ⟨hy,hh⟩ := W.shortEntryAny D.spec hl ha (W.v_in a (by omega)) hab (he ▸ W.v_in b hb)
  apply le_of_mul_le_mul_right _ hy
  refine le_trans ?_ hh
  have hp : (W.A^L*W.A^(a-L)) = W.A^a := by rw [← pow_add,Nat.add_sub_of_le ha.le]
  conv_rhs => rw [← hp,Matrix.mul_apply]
  exact single_le_sum (f:=fun r => (W.A^L) (W.v a) r*(W.A^(a-L)) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ (W.v a))

lemma pathDebit {b : ℕ} (hb : 4 ≤ b) (hm : b ≤ 7) :
    W.X b ≤ pathW W.A W.v 4 b * W.X 4 := by
  induction b,hb using Nat.le_induction with
  | base => simp [pathW]
  | succ b hb ih =>
    have hg := W.simple_drop (by omega : b < 8) (D.small.unique hb)
    rw [pathW_succ W.A W.v hb]
    linarith only [hg,mul_le_mul_of_nonneg_left (ih (by omega)) (W.ha (W.v (b+1)) (W.v b))]

lemma edgeCost {a b L : ℕ} (hl : 2 ≤ L) (hlm : L ≤ 5) (ha : L < a) (hab : a < b) (hb : b ≤ 8)
    (he : W.v b = W.v a) (h3 : 3 ≤ a) (hm : a ≤ 2+L) :
    W.A (W.v 2) (W.v 3)*(W.A (W.v 3) (W.v (2+L))*W.X (2+L)) ≤
      W.s*(R*(R/2)^(L-2)/6)*W.X 4 := by
  have rot := W.relayRotate h3 hm
  rw [show 2+L+1-3=L by omega] at rot
  have h := rot.trans (D.cost hl ha hab hb he)
  rw [pathW_split W.A W.v (by decide : 3 ≤ 4) (by omega : 4 ≤ 2+L),
    pathW_succ W.A W.v (le_refl 3)] at h
  simp only [pathW, Ico_self, prod_empty, one_mul,show 3+1=4 from rfl,D.fourEq] at h
  have hp := mul_le_mul_of_nonneg_right h (W.xp 4 (by decide)).le
  have hh := mul_le_mul_of_nonneg_left (D.pathDebit (by omega : 4 ≤ 2+L) (by omega))
    (mul_nonneg (W.ha (W.v 2) (W.v 3)) (W.ha (W.v 3) (W.v (2+L))))
  unfold pathW at hh
  linarith only [hp,hh]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma costFive (he : W.v 7 = W.v 5) :
    W.A (W.v 2) (W.v 3)*(W.A (W.v 3) (W.v 7)*W.X 7) ≤
      (2/5*R)^4*W.s*W.X 4 := by
  have h5 := W.simple_drop (by decide : 4 < 8) (D.small.unique le_rfl)
  rw [D.fourEq] at h5
  have h6 := W.simple_drop (by decide : 5 < 8) (D.small.unique (by decide))
  have h7 := W.simple_drop (by decide : 6 < 8) (D.small.unique (by decide))
  have h2 := D.cost (by decide : 2 ≤ 2) (by decide) (by decide) (by decide) he
  have h3 := D.cost (by decide : 2 ≤ 3) (by decide) (by decide) (by decide) he
  norm_num at h2 h3
  have hh : W.X 7 ≤ W.s*(R/6)*W.X 5 := by
    have hc : W.A (W.v 7) (W.v 6)*W.A (W.v 6) (W.v 5) ≤ W.s*(R/6) := by
      rw [he]
      exact (square_edge W.ha _ _ _).trans (by linarith only [h2])
    linarith only [h7,mul_le_mul_of_nonneg_left h6 (W.ha (W.v 7) (W.v 6)),
      mul_le_mul_of_nonneg_right hc (W.xp 5 (by decide)).le]
  have ht : W.A (W.v 2) (W.v 3)*W.A (W.v 3) (W.v 7)*W.A (W.v 5) (W.v 2) ≤
      W.s*(R^2/12) := by
    rw [he,mul_comm _ (W.A (W.v 5) (W.v 2))]
    refine le_trans (mul_le_mul_of_nonneg_left (square_edge W.ha _ _ _) (W.ha _ _)) ?_
    have h : W.A (W.v 5) (W.v 2)*(W.A^2) (W.v 2) (W.v 5) ≤ (W.A^3) (W.v 5) (W.v 5) := by
      rw [show 3=2+1 from rfl,pow_succ' W.A 2,Matrix.mul_apply]
      exact single_le_sum (f:=fun r => W.A (W.v 5) r*(W.A^2) r (W.v 5))
        (fun r _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ (W.v 2))
    linarith only [h,h3]
  have hr := D.spec.pos
  have hs := W.hs
  have hx := W.xp 4 (by decide)
  have ha := mul_nonneg (W.ha (W.v 2) (W.v 3)) (W.ha (W.v 3) (W.v 7))
  linarith only [mul_le_mul_of_nonneg_left hh ha,
    mul_le_mul_of_nonneg_left h5 (mul_nonneg ha (show 0 ≤ W.s*(R/6) by positivity)),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ W.s*(R/6)*W.X 4 by positivity),
    mul_le_mul_of_nonneg_right D.hs (show 0 ≤ R^3*W.s*W.X 4 by positivity),
    show 0 < R^4*W.s*W.X 4 by positivity]

lemma debit {L : ℕ} (hl : 2 ≤ L) (hm : L ≤ 5) (he : W.v (3+L) = W.v 3) :
    W.A (W.v 2) (W.v 3)*(W.A (W.v 3) (W.v (2+L))*W.X (2+L)) ≤
      (2/5*R)^(L-1)*W.s*W.X 4 := by
  obtain ⟨a,b,ha,hab,hb,hne,hea⟩ := D.other
  have ha' : a ≠ 3+L := by intro h; exact hne (by rwa [h])
  have hb' : b ≠ 3+L := by intro h; exact hne (hea.symm.trans (by rwa [h]))
  by_cases h : L = 5
  · subst L
    exact D.costFive (by rwa [show a = 5 by omega,show b = 7 by omega] at hea)
  have hz : W.A (W.v 2) (W.v 3)*(W.A (W.v 3) (W.v (2+L))*W.X (2+L)) ≤
      W.s*(R*(R/2)^(L-2)/6)*W.X 4 := by
    by_cases h2 : L = 2
    · exact D.edgeCost hl hm (by omega) (by omega) (by omega) he le_rfl (by omega)
    exact D.edgeCost hl hm (by omega) (by omega) hb hea (by omega) (by omega)
  refine hz.trans (mul_le_mul_of_nonneg_right ?_ (W.xp 4 (by decide)).le)
  rw [mul_comm W.s]
  apply mul_le_mul_of_nonneg_right _ W.hs.le
  have hr := D.spec.pos
  have hl' : L ≤ 4 := by omega
  interval_cases L <;> norm_num <;> linarith only [hr,sq_nonneg R,pow_pos hr 3]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma spinPay (hne : W.v 3 ≠ t) :
    let e := W.v 3
    W.A (W.v 2) e*(W.A e u*max 0 (-W.col8 2 u)+W.A e v*max 0 (-W.col8 2 v)) ≤ W.X 4 := by
  intro e
  obtain ⟨L,hl,hm,he⟩ := D.later hne
  have hi : W.v (3+L-1) ∈ W.suffix 2 :=
    mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩ : 3+L-1 ∈ Icc 2 8)
  have hn : W.v (3+L-1) ∉ ({u,v} : Finset _) := by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun f => D.hu (f ▸ hi)) (fun f => D.hv (f ▸ hi))
  have hh := W.relayStep (by omega : 3+L ≤ 8) hl (D.small.unique (by omega)) _ hn
  rw [sum_pair D.huv,show 3+L-1=2+L by omega] at hh
  have hneg : W.col8 (3+L) (W.v 3) < 0 := W.inN.mp (he ▸ W.v_in (3+L) (by omega))
  have hu := D.swap.spinGain hne (by omega : 4 ≤ 2+L) (by omega)
  have hv := D.spinGain hne (by omega : 4 ≤ 2+L) (by omega)
  rw [show 2+L-3=L-1 by omega] at hu hv
  have hr := D.spec.pos
  have hs := W.hs
  apply le_of_mul_le_mul_left _ (show 0 < (2/5*R)^(L-1)*W.s by positivity)
  unfold e
  linarith only [D.debit hl hm he,
    mul_le_mul_of_nonneg_left (hh.trans hneg.le) (W.ha (W.v 2) (W.v 3)),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (W.ha (W.v 2) (W.v 3)) (W.ha (W.v 3) u)),
    mul_le_mul_of_nonneg_left hv (mul_nonneg (W.ha (W.v 2) (W.v 3)) (W.ha (W.v 3) v))]

lemma keepLow (r : Fin 6) :
    W.A r u*W.col8 2 u+W.A r v*W.col8 2 v-W.A r (W.v 2)*W.X 2 ≤ W.col8 3 r := by
  have hh := D.keep r (fun j => W.A r j*W.col8 2 j) (fun _ => rfl)
  change _ - W.A r (W.v 2)*(-W.col8 2 (W.v 2)) ≤ _
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

lemma spinLoss (hne : W.v 3 ≠ t) :
    let i := W.v 2
    W.A i u*W.col8 3 u+W.A i v*W.col8 3 v+W.A i t*W.col8 3 t ≤ W.s*(R/6)*W.X 2 := by
  intro i
  let e := W.v 3
  have he : e ∈ W.innerSet t := mem_erase.mpr
    ⟨hne,mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)⟩
  have nn (r) (hr : r ∈ (W.innerSet t).erase e) : 0 ≤ W.A i r*W.col8 3 r :=
    mul_nonneg (W.ha _ _) (le_of_not_gt fun hh => (mem_erase.mp hr).1
      (D.small.inside (by decide) (mem_erase.mp (mem_erase.mp hr).2).2 (W.inN.mpr hh)))
  obtain ⟨L,hl,hm,hL⟩ := D.later hne
  have hs : W.A i e*W.A e i ≤ W.s*(R/6) := by
    rw [mul_comm]
    refine (square_edge W.ha _ _ _).trans ?_
    simpa using D.cost (by decide : 2 ≤ 2) (by decide) (by omega) (by omega) hL
  have h4 : (∑ r, W.A i r*W.col8 3 r) = -W.X 4 := by
    change _ = -(-W.col8 4 (W.v 4))
    rw [D.fourEq,neg_neg]
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [← sum_add_sum_compl (W.innerSet t),D.inner,
    sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),sum_pair D.hvt,
    ← add_sum_erase _ _ he] at h4
  have hh : -W.X 4-W.s*(R/6)*W.X 2 ≤ W.A i e*W.col8 3 e := by
    have hk := mul_le_mul_of_nonneg_left (D.keepLow e) (W.ha i e)
    have hu := mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 2 u))
      (mul_nonneg (W.ha i e) (W.ha e u))
    have hv := mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 2 v))
      (mul_nonneg (W.ha i e) (W.ha e v))
    have hc := mul_le_mul_of_nonneg_right hs (W.xp 2 (by decide)).le
    unfold e i at *
    linarith only [hk,hu,hv,hc,D.spinPay hne]
  linarith only [hh,h4,sum_nonneg nn]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma spinElim :
    (W.A u u*W.A v v-W.A u v*W.A v u)*W.col8 1 v ≤ ρ*(W.col8 2 v+W.A v t*(-W.col8 1 t)) := by
  have hp := (mul_pos D.rho D.dpos).le.trans D.delta
  rcases le_or_gt (W.col8 1 v) 0 with h|h
  · have hx : 0 ≤ W.col8 2 v := (mul_nonneg W.hs.le (neg_nonneg.mpr h)).trans (D.small.second v)
    exact (mul_nonpos_of_nonneg_of_nonpos hp h).trans (mul_nonneg D.rho.le
      (add_nonneg hx (mul_nonneg (W.ha _ _) D.vp.le)))
  have h0 := (W.innerStep D.card D.ht D.hn u).1
  have h1 := (W.innerStep D.card D.ht D.hn v).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h0 h1
  have hh : 0 ≤ W.A u u*W.col8 1 u+W.A u v*W.col8 1 v := by
    rcases le_total (W.col8 1 u) 0 with hu|hu
    · linarith only [h0,mul_nonpos_of_nonneg_of_nonpos W.hs.le hu,
        mul_nonneg (W.ha u t) D.vp.le]
    exact add_nonneg (mul_nonneg (W.ha _ _) hu) (mul_nonneg (W.ha _ _) h.le)
  have hy : (W.A u u*W.A v v-W.A u v*W.A v u)*W.col8 1 v ≤
      W.A u u*(W.col8 2 v+W.A v t*(-W.col8 1 t)) := by
    linarith only [mul_nonneg (W.ha v u) hh,mul_le_mul_of_nonneg_left h1 (W.ha u u)]
  exact hy.trans (mul_le_mul_of_nonneg_right (D.spec.diag u)
    (nonneg_of_mul_nonneg_right ((mul_nonneg hp h.le).trans hy) (D.dpos.trans_le (D.small.high D.hu))))

lemma spinG :
    let i := W.v 2
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    let Z := W.A i t*max 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
    89/100*R*(G*W.col8 1 i) ≤ 89/100*R*Z+W.s*(Z+89/100*R*ρ*(W.A i t*(-W.col8 1 t))) := by
  intro i G Z
  have hm := le_max_right 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
  have h := fourWeighZ D.dpos D.rho D.delta (le_max_left 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v))
    D.vp.le (M:=W.A t u*W.A u t+W.A t v*W.A v t)
    (by linarith only [D.pair,mul_pos D.rho (D.dpos.trans_le D.diag)])
    (Z:=W.A t u*W.col8 1 u+W.A t v*W.col8 1 v)
    (by linarith only [mul_le_mul_of_nonneg_left D.spinElim (W.ha t v),
      mul_le_mul_of_nonneg_left D.swap.spinElim (W.ha t u),mul_le_mul_of_nonneg_left hm D.rho.le])
  unfold G Z i
  have hp := D.dpos
  have ha := W.ha (W.v 2) t
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha W.hs.le),
    mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le ha),
    mul_le_mul_of_nonneg_left (D.restoreI u) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t u)),
    mul_le_mul_of_nonneg_left (D.restoreI v) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t v))]

lemma highPath (r : Fin 6) :
    let i := W.v 2
    (W.A r u*W.A u i+W.A r v*W.A v i+W.A r t*W.A t i)*W.col8 1 i ≤ (W.A^3) r W.j := by
  intro i
  have hj : W.col8 1 i ≤ W.A i W.j := by
    have hh := lev_pair W.hd W.hs 1 i W.j
    rw [pow_one] at hh
    change W.col8 1 i+W.s*W.col8 0 i = _ at hh
    have h0 : 0 ≤ W.col8 0 i := D.earlyI 0 (by decide)
    linarith only [hh,mul_nonneg W.hs.le h0]
  have h : W.A r u*W.A u i+W.A r v*W.A v i+W.A r t*W.A t i ≤ (W.A^2) r i := by
    rw [pow_two,Matrix.mul_apply,add_assoc,← sum_pair D.hvt (f:=fun x => W.A r x*W.A x i),
      ← sum_insert (f:=fun x => W.A r x*W.A x i) (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut])]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  refine (mul_le_mul h hj D.jp.le (powers_nn W.ha _ _ _)).trans ?_
  rw [show 3=2+1 from rfl,pow_succ W.A 2,Matrix.mul_apply]
  exact single_le_sum (f:=fun x => (W.A^2) r x*W.A x W.j)
    (fun x _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ i)

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
lemma spinScalar {R s E B A J V M I : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40)
    (he : 0 ≤ E) (hb : 0 ≤ B) (hj : 0 < J) (hv : 0 ≤ V) (hm : 0 ≤ M)
    (hi : I ≤ s*J) (ha : 89/100*R*B ≤ A)
    (hh : A*J/2+s^2*V+M ≤ s^2*(R/6+s)*J) :
    let T := E+R^2/4
    B ≤ T/30 ∧ A*J+(M+E*I) ≤ R*T*J/32 ∧ s*V ≤ T*J/30 := by
  intro T
  have h0 := (mul_nonneg (show 0 ≤ 89/100*R by positivity) hb).trans ha
  have hu : s^2*(R/6+s)*J ≤ R^3*J/8000 := by
    have hx : R/6+s ≤ R/5 := by linarith only [hr,hs']
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hs.le hs' 2) hx
      (by positivity) (by positivity)) hj.le]
  have h1 := mul_le_mul_of_nonneg_right ha hj.le
  have h2 : 0 ≤ s^2*V := by positivity
  unfold T
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hr hj)
    linarith only [hh,hu,h2,hm,h1,mul_nonneg he (mul_pos hr hj).le,mul_pos (pow_pos hr 3) hj]
  · linarith only [hh,hu,h2,hm,mul_le_mul_of_nonneg_left hi he,
      mul_le_mul_of_nonneg_right hs' (mul_nonneg he hj.le),mul_nonneg he (mul_pos hr hj).le,
      mul_pos (pow_pos hr 3) hj]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh,mul_nonneg h0 hj.le,hm,
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ s*R*J by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) (show 0 ≤ s*J by positivity),
    mul_nonneg he (mul_pos hs hj).le,show 0 < s*R^2*J by positivity]

namespace BackFour

variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

set_option maxHeartbeats 1300000 in
lemma spinCharge (hne : W.v 3 ≠ t) :
    let i := W.v 2
    let T := W.A i t*W.A t i+R^2/4
    let J := W.col8 1 i
    let V := W.A i t*(-W.col8 1 t)
    let C := W.highTri i u v t
    W.s*V ≤ T*J/30 ∧ C*J ≤ R*T*J/25+ρ*W.s*V ∧
      (0 < W.detOut u v t → C*J ≤ R*T*J/25) := by
  intro i T J V C
  let B := W.A i u*W.A u i+W.A i v*W.A v i
  let A := (W.A i u*W.A u u+W.A i v*W.A v u)*W.A u i+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.A v i+
      (W.A i u*W.A u t+W.A i v*W.A v t)*W.A t i
  let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
  let Z := W.A i t*max 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
  let M := W.A i t*W.col8 3 t
  let E := W.A i t*W.A t i
  have hM : 0 ≤ M := mul_nonneg (W.ha _ _) (le_of_not_gt fun h =>
    hne (D.small.inside (by decide) D.ht (W.inN.mpr h)).symm)
  have he : 0 ≤ E := mul_nonneg (W.ha _ _) (W.ha _ _)
  have hv : 0 ≤ V := mul_nonneg (W.ha _ _) D.vp.le
  have hz : 0 ≤ Z := mul_nonneg (W.ha _ _) (le_max_left _ _)
  have hZ : Z ≤ M+E*W.X 2 := by
    unfold Z M E
    rcases le_total (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) 0 with hl|hl
    · rw [max_eq_left hl,mul_zero]
      exact add_nonneg hM (mul_nonneg he (W.xp 2 (by decide)).le)
    rw [max_eq_right hl]
    unfold i
    linarith only [mul_le_mul_of_nonneg_left (D.keepLow t) (W.ha (W.v 2) t)]
  have hf := add_nonneg (mul_nonneg (W.ha i u) (W.ha u t)) (mul_nonneg (W.ha i v) (W.ha v t))
  have hr := D.spec.pos
  have hj : 0 < J := D.jp
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h1 : 89/100*R*B ≤ A := by
    unfold B A
    linarith only [mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_nonneg (W.ha i u) (W.ha u i)),
      mul_le_mul_of_nonneg_right (D.small.high D.hv) (mul_nonneg (W.ha i v) (W.ha v i)),
      mul_nonneg (mul_nonneg (W.ha i u) (W.ha u v)) (W.ha v i),
      mul_nonneg (mul_nonneg (W.ha i v) (W.ha v u)) (W.ha u i),mul_nonneg hf (W.ha t i)]
  have h2 : A*J/2+W.s^2*V+M ≤ W.s^2*(R/6+W.s)*J := by
    unfold A J V M i
    linarith only [D.spinLoss hne,mul_le_mul_of_nonneg_left D.K2low (sq_nonneg W.s),
      mul_le_mul_of_nonneg_left D.highThird (W.ha (W.v 2) u),
      mul_le_mul_of_nonneg_left D.swap.highThird (W.ha (W.v 2) v),
      mul_le_mul_of_nonneg_left (D.highPath u) (W.ha (W.v 2) u),
      mul_le_mul_of_nonneg_left (D.highPath v) (W.ha (W.v 2) v),
      mul_le_mul_of_nonneg_left D.iCap (show 0 ≤ W.s*(R/6) from mul_nonneg W.hs.le (by positivity))]
  have hT : R^2/4 ≤ T := le_add_of_nonneg_left he
  have ha := (mul_nonneg D.dpos.le hb).trans h1
  obtain ⟨hb',hh',hv'⟩ := spinScalar hr W.hs D.hs he hb hj hv hM D.iCap h1 h2
  change B ≤ T/30 at hb'
  have ha' : A*J+Z ≤ R*T*J/32 := (add_le_add_right hZ _).trans hh'
  have htri : C ≤ A+G+2*W.s*B := D.triangle
  refine ⟨hv',fourCharge hr W.hs D.hs D.rho ((by positivity : 0 < R^2/4).trans_le hT)
    hj hb hz ha hb' ha' D.spinG htri,?_⟩
  intro hd
  have h0 : G*J ≤ Z := by
    have hΔ := ((mul_pos D.rho D.dpos).le.trans D.delta)
    have hp := add_pos D.rho W.hs
    apply le_of_mul_le_mul_left _ hp
    have hm := mul_le_mul_of_nonneg_left (le_max_right 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v))
      (mul_nonneg hp.le (W.ha (W.v 2) t))
    unfold G J Z i
    linarith only [hm,mul_le_mul_of_nonneg_left (D.restored hd) (W.ha (W.v 2) t),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg (add_nonneg hd.le
        (mul_nonneg hp.le (mul_nonneg W.hs.le (D.dpos.le.trans D.diag)))) D.vp.le),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg hΔ (mul_nonneg
        (mul_nonneg W.hs.le (W.ha t (W.v 2))) (D.earlyI 0 (by decide))))]
  linarith only [h0,ha',mul_le_mul_of_nonneg_right htri hj.le,
    mul_le_mul_of_nonneg_right D.hs (mul_nonneg hb hj.le),
    mul_le_mul_of_nonneg_right hb' (mul_pos hr hj).le,
    mul_pos (mul_pos hr ((by positivity : 0 < R^2/4).trans_le hT)) hj]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma spinBound (hne : W.v 3 ≠ t) {z x : Fin 6} (hz : ∀ j, W.l j ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ j ∈ univ.erase z, W.l j ≤ W.l x)
    (hR : ∑ j ∈ (univ.erase z).erase x, W.l j = R) (heq : W.l z = ρ) :
    (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t := by
  obtain ⟨h1,h2,h3⟩ := (D.spinCharge hne)
  exact fourFee D.spec.pos W.hs D.hs D.rhod (mul_nonneg (W.ha _ _) (W.ha _ _)) D.jp
    (mul_nonneg (W.ha _ _) D.vp.le) h1 h2 (D.trace hz hx hx' hR heq) h3

lemma spinImpossible (hne : W.v 3 ≠ t) (hd : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t) :
    False := by
  let i := W.v 2
  let U := max 0 (-W.col8 1 u)
  let H := max 0 (-W.col8 1 v)
  let P := 172/1000*R^2+W.A i t*W.A t i
  have hP : 0 ≤ P := add_nonneg (by positivity) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h2 := (W.innerStep D.card D.ht D.hn i).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h2
  have hI : W.X 2 ≤ W.A i u*U+W.A i v*H+W.A i t*(-W.col8 1 t) := by
    change -W.col8 2 i ≤ _
    unfold U H
    linarith only [h2,mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 u)) (W.ha i u),
      mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 v)) (W.ha i v)]
  have hd' : (ρ+W.s)*(W.A i t*W.A t i)+monoFee R ρ W.s < W.detOut v u t := by
    rw [show W.detOut v u t = W.detOut u v t by unfold detOut; ring]
    exact hd
  have hh := mul_le_mul_of_nonneg_left hI hP
  unfold P U H i at hh

  linarith only [hh,D.spinLoss hne,
    mul_le_mul_of_nonneg_right D.hs (mul_pos D.spec.pos (W.xp 2 (by decide))).le,
    mul_le_mul_of_nonneg_left (D.highMax hd) (W.ha (W.v 2) u),
    mul_le_mul_of_nonneg_left (D.swap.highMax hd') (W.ha (W.v 2) v),
    mul_le_mul_of_nonneg_left (D.gainT hd) (W.ha (W.v 2) t),
    mul_pos (pow_pos D.spec.pos 2) (W.xp 2 (by decide))]
end BackFour

theorem returnFourThird (W : Eight) (he : W.v 4 = W.v 2)
    {t : Fin 6} (ht : t ∈ W.N 1) (hs' : t ∈ W.suffix 2) : W.v 3 = t := by
  by_contra hn
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ _)
  obtain ⟨x,hx,hx'⟩ := exists_max_image (univ.erase z) W.l (by rw [← card_pos]; simp)
  let R := ∑ j ∈ (univ.erase z).erase x, W.l j
  obtain ⟨h,-,hj,hsq,-⟩ := W.duoAt hz hx hx'
  have hs : W.s ≤ R/40 := by unfold R; linarith only [W.fourBelow hz hx hx' he]
  have D : W.Small R (W.l z) 4 := ⟨h,by decide,by decide,he,by linarith only [hs,h.pos]⟩
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have B : W.BackFour R (W.l z) 4 t u v :=
    ⟨h,hj,D,hs,rfl,hsq,by decide,by decide,he,hs',ht,huv,mem_compl.mp hu,mem_compl.mp hv⟩
  exact B.spinImpossible hn (B.spinBound hn hz hx hx' rfl rfl)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

lemma turnScalar {R s E J V H K B Y a : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40)
    (he : 0 ≤ E) (hj : 0 < J) (hv : 0 ≤ V) (ha : 89/100*R ≤ a)
    (h1 : V ≤ s*J+H+K) (h2 : 89/100*R*K ≤ 4*s*V)
    (h3 : a*H-4*s*V ≤ B) (h4 : 0 < H → a*B ≤ Y)
    (h5 : 0 < H → 0 < B → Y/2 ≤ s^3*J+E*(s*J)+s*a*V) :
    s*V ≤ (E+R^2/4)*J/30 := by
  by_contra! h
  have hR : 0 < R^2/4 := by positivity
  have hV : 0 < V := pos_of_mul_pos_right (lt_trans (by positivity) h) hs.le
  have hJ : s*J ≤ V/10 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) hj.le,
      mul_nonneg he hj.le,mul_pos (pow_pos hr 2) hj]
  have hK : K ≤ V/8 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h2,mul_le_mul_of_nonneg_right hs' hv,mul_pos hr hV]
  have hH : 3/4*V ≤ H := by linarith only [h1,hJ,hK,hV]
  have ha' : 0 < a := by linarith only [ha,hr]
  have hsa : 32*s ≤ a := by linarith only [ha,hs',hr]
  have hB : a*V/2 ≤ B := by
    linarith only [h3,mul_le_mul_of_nonneg_left hH ha'.le,mul_le_mul_of_nonneg_right hsa hv,
      mul_pos ha' hV]
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hY := h5 hH' (lt_of_lt_of_le (by positivity) hB)
  have hT : s^3*J+E*(s*J) ≤ 30*s^2*V := by
    linarith only [mul_le_mul_of_nonneg_left h.le hs.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) (mul_pos hs hj).le,
      mul_pos (pow_pos hr 2) (mul_pos hs hj)]
  linarith only [hY,h4 hH',hT,mul_le_mul_of_nonneg_left hB ha'.le,
    mul_le_mul_of_nonneg_right hsa (mul_pos ha' hV).le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsa 2) hv,
    mul_pos (pow_pos ha' 2) hV]

end NLA.Statements.MF15.Eight
namespace NLA.Statements.MF15.Eight
lemma turnFee {R ρ s E J C D : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40) (hρ : 89/100*R ≤ ρ)
    (he : 0 ≤ E) (hj : 0 < J)
    (hc : C*J ≤ (6*s+ρ/10)*(E+R^2/4)*J)
    (hd : (ρ+4/5*R)*E+(336/1000*ρ-335/10000*R)*R^2 < D+C)
    (restore : 0 < D → C*J ≤ 3*s*(E+R^2/4)*J) :
    (ρ+s)*E+monoFee R ρ s < D := by
  have hp := (by positivity : 0 < 89/100*R).trans_le hρ
  have h0 : C ≤ (6*s+ρ/10)*(E+R^2/4) := le_of_mul_le_mul_right hc hj
  have h1 : 0 < D := by
    linarith only [h0,hd,mul_le_mul_of_nonneg_right hs' he,
      mul_le_mul_of_nonneg_right hs' (sq_nonneg R),mul_le_mul_of_nonneg_right hρ (sq_nonneg R),
      mul_nonneg hp.le he,mul_nonneg hr.le he,pow_pos hr 3]
  have h5 : C ≤ 3*s*(E+R^2/4) := le_of_mul_le_mul_right (restore h1) hj
  unfold monoFee
  linarith only [h5,hd,mul_le_mul_of_nonneg_right hs' he,mul_le_mul_of_nonneg_right hs' (sq_nonneg R),
    mul_nonneg hr.le he,pow_pos hr 3,mul_pos hs (pow_pos hr 2)]

lemma turnCharge {R ρ s E J V C D Y G Z : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/40) (hρ : 89/100*R ≤ ρ)
    (he : 0 ≤ E) (hj : 0 < J) (hg : 0 ≤ G) (hy : 0 ≤ Y)
    (hc : C*J ≤ 5/4*Y+G*J)
    (hd : (ρ+4/5*R)*E+(336/1000*ρ-335/10000*R)*R^2 < D+C)
    (h : Y/4+G*J ≤ s^3*J ∨
      s*V ≤ (E+R^2/4)*J/30 ∧ Y/2+Z ≤ s^3*J+E*(s*J) ∧
      89/100*R*(G*J) ≤ 89/100*R*Z+s*(max 0 Z+89/100*R*ρ*V) ∧
      (0 < D → G*J ≤ Z)) :
    (ρ+s)*E+monoFee R ρ s < D := by
  have hp := (by positivity : 0 < 89/100*R).trans_le hρ
  have hT : 0 < E+R^2/4 := by positivity
  have h0 : s^3*J ≤ s*(R^2/4)*J/2 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) (mul_pos hs hj).le,
      show 0 < s*R^2*J by positivity]
  have hG := mul_nonneg hg hj.le
  rcases h with h|⟨hV,hY,hZ,hD⟩
  · have h' : C*J ≤ 3*s*(E+R^2/4)*J := by
      linarith only [h,hc,h0,hG,mul_nonneg he (mul_pos hs hj).le,show 0 < s*R^2*J by positivity]
    exact turnFee hr hs hs' hρ he hj (by linarith only [h',mul_pos hp (mul_pos hT hj), mul_pos hs (mul_pos hT hj)]) hd (fun _ => h')
  have h1 : Y/2+Z ≤ s*(E+R^2/4)*J := by linarith only [hY,h0,show 0 < s*R^2*J by positivity]
  have h2 : max 0 Z ≤ s*(E+R^2/4)*J :=
    max_le (by positivity) (by linarith only [h1,hy])
  have h3 : G*J ≤ Z+s*(E+R^2/4)*J+ρ*(E+R^2/4)*J/30 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hZ,mul_le_mul_of_nonneg_left hV (mul_pos hr hp).le,
      mul_le_mul_of_nonneg_left h2 hs.le,
      mul_le_mul_of_nonneg_right hs' (mul_pos hs (mul_pos hT hj)).le,
      mul_pos hr (mul_pos hs (mul_pos hT hj))]
  apply turnFee hr hs hs' hρ he hj _ hd
  · intro h4
    linarith only [hc,h1,hD h4,hG,hy]
  linarith only [hc,h1,h3,hG,hy]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma turnLoss (hne : W.v 3 = t) :
    let i := W.v 2
    W.A i u*W.col8 3 u+W.A i v*W.col8 3 v+W.A i t*W.col8 3 t ≤ 0 := by
  intro i
  have nn (r) (hr : r ∈ W.innerSet t) : 0 ≤ W.A i r*W.col8 3 r :=
    mul_nonneg (W.ha _ _) (le_of_not_gt fun hh => (mem_erase.mp hr).1
      ((D.small.inside (by decide) (mem_erase.mp hr).2 (W.inN.mpr hh)).trans hne))
  have h4 : (∑ r, W.A i r*W.col8 3 r) = -W.X 4 := by
    change _ = -(-W.col8 4 (W.v 4))
    rw [D.fourEq,neg_neg]
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [← sum_add_sum_compl (W.innerSet t),D.inner,
    sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),sum_pair D.hvt] at h4
  linarith only [h4,sum_nonneg nn,W.xp 4 (by decide)]

lemma turnGain (hne : W.v 3 = t) :
    let i := W.v 2
    let Y := W.A i u*(W.A^3) u W.j+W.A i v*(W.A^3) v W.j
    Y/2+W.s^2*(W.A i t*(-W.col8 1 t))+W.A i t*W.col8 3 t ≤ W.s^3*W.col8 1 i := by
  intro i Y
  unfold Y i
  linarith only [D.turnLoss hne,mul_le_mul_of_nonneg_left D.K2low (sq_nonneg W.s),
    mul_le_mul_of_nonneg_left D.highThird (W.ha (W.v 2) u),
    mul_le_mul_of_nonneg_left D.swap.highThird (W.ha (W.v 2) v)]

lemma turnRich (hne : W.v 3 = t)
    (hf : 4*W.s*W.A (W.v 2) t ≤ W.A (W.v 2) u*W.A u t+W.A (W.v 2) v*W.A v t) :
    let i := W.v 2
    let Y := W.A i u*(W.A^3) u W.j+W.A i v*(W.A^3) v W.j
    Y/4+W.A i t*(W.A^3) t W.j ≤ W.s^3*W.col8 1 i := by
  intro i Y
  have path (r) : W.A r t*(W.A^2) t W.j ≤ (W.A^3) r W.j := by
    rw [show 3=2+1 from rfl,pow_succ' W.A 2,Matrix.mul_apply]
    exact single_le_sum (f:=fun x => W.A r x*(W.A^2) x W.j)
      (fun x _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ t)
  unfold Y i
  linarith only [D.turnGain hne,mul_le_mul_of_nonneg_right hf (powers_nn W.ha 2 t W.j),
    mul_le_mul_of_nonneg_left (path u) (W.ha (W.v 2) u),
    mul_le_mul_of_nonneg_left (path v) (W.ha (W.v 2) v),
    congrArg (fun x => W.A (W.v 2) t*x) (D.third t)]

lemma turnV (hv : v ∈ W.N 2) :
    89/100*R*W.col8 1 v ≤ W.A v t*(-W.col8 1 t) := by
  have hh := (W.innerStep D.card D.ht D.hn v).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at hh
  linarith only [hh,D.cover hv,(show W.col8 2 v < 0 from W.inN.mp hv)]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma turnTerm (hv : v ∈ W.N 2) (hu : 0 < W.col8 1 u) (hx : 0 < W.col8 2 u) :
    -(W.s*W.A u u*(-W.col8 1 t))-W.A t (W.v 2)*W.X 2 ≤ W.col8 3 t := by
  have hh := (W.innerStep D.card D.ht D.hn v).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at hh
  have h1 : W.A v v*W.col8 1 v ≤ W.A v t*(-W.col8 1 t) := by
    linarith only [hh,(show W.col8 2 v < 0 from W.inN.mp hv),mul_nonneg (W.ha v u) hu.le]
  have h2 : W.A t v*W.A v t ≤ W.A u u*W.A v v := by
    linarith only [D.pair,mul_pos D.rho (D.dpos.trans_le D.diag),
      mul_nonneg (W.ha u v) (W.ha v u),mul_nonneg (W.ha t u) (W.ha u t)]
  have h3 : W.A t v*W.col8 1 v ≤ W.A u u*(-W.col8 1 t) := by
    apply le_of_mul_le_mul_left _ (D.dpos.trans_le (D.small.high D.hv))
    linarith only [mul_le_mul_of_nonneg_left h1 (W.ha t v),mul_le_mul_of_nonneg_right h2 D.vp.le]
  linarith only [D.keepLow t,mul_nonneg (W.ha t u) hx.le,
    mul_le_mul_of_nonneg_left (D.small.second v) (W.ha t v),mul_le_mul_of_nonneg_left h3 W.hs.le]

lemma turnSmall (hne : W.v 3 = t) (hv : v ∈ W.N 2)
    (hf : W.A (W.v 2) u*W.A u t+W.A (W.v 2) v*W.A v t ≤ 4*W.s*W.A (W.v 2) t) :
    let i := W.v 2
    W.s*(W.A i t*(-W.col8 1 t)) ≤ (W.A i t*W.A t i+R^2/4)*W.col8 1 i/30 := by
  intro i
  have hH : 0 ≤ W.col8 1 v := le_of_not_gt fun h => W.near (W.inN.mpr h) hv
  have hV := mul_nonneg (W.ha i t) D.vp.le
  have hE := mul_nonneg (W.ha i t) (W.ha t i)
  have hk := mul_le_mul_of_nonneg_right hf D.vp.le
  have hu := (W.innerStep D.card D.ht D.hn u).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at hu
  refine turnScalar (H:=W.A i u*W.col8 1 u) (K:=W.A i v*W.col8 1 v) (B:=W.A i u*W.col8 2 u)
    (Y:=W.A i u*(W.A^3) u W.j+W.A i v*(W.A^3) v W.j)
    D.spec.pos W.hs D.hs hE D.jp hV (D.small.high D.hu) D.K2low ?_ ?_ ?_ ?_
  · unfold i
    linarith only [hk,mul_le_mul_of_nonneg_left (D.turnV hv) (W.ha (W.v 2) v),
      mul_nonneg (mul_nonneg (W.ha (W.v 2) u) (W.ha u t)) D.vp.le]
  · unfold i
    linarith only [hk,mul_le_mul_of_nonneg_left hu (W.ha (W.v 2) u),
      mul_nonneg (mul_nonneg (W.ha (W.v 2) v) (W.ha v t)) D.vp.le,
      mul_nonneg (mul_nonneg (W.ha (W.v 2) u) (W.ha u v)) hH]
  · intro hH'
    have h := pos_of_mul_pos_right hH' (W.ha i u)
    have he : W.col8 2 u+W.s*W.col8 1 u = (W.A^2) u W.j := lev_pair W.hd W.hs 2 _ _
    have hx : W.col8 2 u ≤ (W.A^2) u W.j := by linarith only [he,mul_nonneg W.hs.le h.le]
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (W.ha i u) (W.ha u u)),
      mul_le_mul_of_nonneg_left (D.ystep u) (W.ha i u),mul_nonneg (W.ha i v) (powers_nn W.ha 3 v W.j)]
  intro hH' hB
  have h' := D.turnTerm hv (pos_of_mul_pos_right hH' (W.ha i u))
    (pos_of_mul_pos_right hB (W.ha i u))
  unfold i at *
  linarith only [D.turnGain hne,mul_le_mul_of_nonneg_left h' (W.ha (W.v 2) t),
    mul_le_mul_of_nonneg_left D.iCap hE,mul_nonneg (sq_nonneg W.s) hV]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma turnG :
    let i := W.v 2
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    let Z := W.A i t* (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
    89/100*R*(G*W.col8 1 i) ≤ 89/100*R*Z+W.s*(max 0 Z+89/100*R*ρ*(W.A i t*(-W.col8 1 t))) := by
  intro i G Z
  have hm := le_max_right 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
  have h := fourWeighZ D.dpos D.rho D.delta (le_max_left 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v))
    D.vp.le (M:=W.A t u*W.A u t+W.A t v*W.A v t)
    (by linarith only [D.pair,mul_pos D.rho (D.dpos.trans_le D.diag)])
    (Z:=W.A t u*W.col8 1 u+W.A t v*W.col8 1 v)
    (by linarith only [mul_le_mul_of_nonneg_left D.spinElim (W.ha t v),
      mul_le_mul_of_nonneg_left D.swap.spinElim (W.ha t u),mul_le_mul_of_nonneg_left hm D.rho.le])
  unfold G Z i
  have hp := D.dpos
  have ha := W.ha (W.v 2) t
  have hmax : W.A (W.v 2) t*max 0 (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) ≤
      max 0 (W.A (W.v 2) t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)) := by
    rcases le_total (W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) 0 with h'|h'
    · rw [max_eq_left h',mul_zero]
      exact le_max_left _ _
    rw [max_eq_right h']
    exact le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha W.hs.le),
    mul_le_mul_of_nonneg_left hmax W.hs.le,
    mul_le_mul_of_nonneg_left (D.restoreI u) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t u)),
    mul_le_mul_of_nonneg_left (D.restoreI v) (mul_nonneg (mul_nonneg hp.le ha) (W.ha t v))]

lemma turnTriangle :
    let i := W.v 2
    let Y := W.A i u*(W.A^3) u W.j+W.A i v*(W.A^3) v W.j
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    W.highTri i u v t*W.col8 1 i ≤ 5/4*Y+G*W.col8 1 i := by
  intro i Y G
  let B := W.A i u*W.A u i+W.A i v*W.A v i
  let A := (W.A i u*W.A u u+W.A i v*W.A v u)*W.A u i+
      (W.A i u*W.A u v+W.A i v*W.A v v)*W.A v i+
      (W.A i u*W.A u t+W.A i v*W.A v t)*W.A t i
  have hf := add_nonneg (mul_nonneg (W.ha i u) (W.ha u t)) (mul_nonneg (W.ha i v) (W.ha v t))
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h1 : 89/100*R*B ≤ A := by
    unfold B A
    linarith only [mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_nonneg (W.ha i u) (W.ha u i)),
      mul_le_mul_of_nonneg_right (D.small.high D.hv) (mul_nonneg (W.ha i v) (W.ha v i)),
      mul_nonneg (mul_nonneg (W.ha i u) (W.ha u v)) (W.ha v i),
      mul_nonneg (mul_nonneg (W.ha i v) (W.ha v u)) (W.ha u i),mul_nonneg hf (W.ha t i)]
  have h2 : A*W.col8 1 i ≤ Y := by
    unfold A Y i
    linarith only [mul_le_mul_of_nonneg_left (D.highPath u) (W.ha (W.v 2) u),
      mul_le_mul_of_nonneg_left (D.highPath v) (W.ha (W.v 2) v)]
  have h3 : W.highTri i u v t ≤ A+G+2*W.s*B := D.triangle
  have h4 : 8*W.s*B ≤ A := (mul_le_mul_of_nonneg_right
    (by linarith only [D.hs,D.spec.pos] : 8*W.s ≤ 89/100*R) hb).trans h1
  have hj : 0 < W.col8 1 i := D.jp
  linarith only [h2,mul_le_mul_of_nonneg_right h3 hj.le,mul_le_mul_of_nonneg_right h4 hj.le]

lemma turnRestore (hd : 0 < W.detOut u v t) :
    let i := W.v 2
    let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
    let J := W.col8 1 i
    let Z := W.A i t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
    G*J ≤ Z := by
    intro i G J Z
    have hΔ := ((mul_pos D.rho D.dpos).le.trans D.delta)
    have hp := add_pos D.rho W.hs
    apply le_of_mul_le_mul_left _ hp
    unfold G J Z i
    linarith only [mul_le_mul_of_nonneg_left (D.restored hd) (W.ha (W.v 2) t),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg (add_nonneg hd.le
        (mul_nonneg hp.le (mul_nonneg W.hs.le (D.dpos.le.trans D.diag)))) D.vp.le),
      mul_nonneg (W.ha (W.v 2) t) (mul_nonneg hΔ (mul_nonneg
        (mul_nonneg W.hs.le (W.ha t (W.v 2))) (D.earlyI 0 (by decide))))]

set_option maxHeartbeats 900000 in
lemma turnBound (hne : W.v 3 = t) (hv : v ∈ W.N 2) {z x : Fin 6} (hz : ∀ j, W.l j ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ j ∈ univ.erase z, W.l j ≤ W.l x)
    (hR : ∑ j ∈ (univ.erase z).erase x, W.l j = R) (heq : W.l z = ρ) :
    (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t := by
  let i := W.v 2
  let Y := W.A i u*(W.A^3) u W.j+W.A i v*(W.A^3) v W.j
  let G := W.A i t*(W.A t u*W.A u i+W.A t v*W.A v i)
  let Z := W.A i t*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v)
  have hY : 0 ≤ Y := add_nonneg (mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
    (mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
  have hG : 0 ≤ G := mul_nonneg (W.ha _ _) (add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _))
    (mul_nonneg (W.ha _ _) (W.ha _ _)))
  have he := mul_nonneg (W.ha i t) (W.ha t i)
  refine turnCharge (V:=W.A i t*(-W.col8 1 t)) (Z:=Z) D.spec.pos W.hs D.hs D.rhod he
    D.jp hG hY D.turnTriangle (D.trace hz hx hx' hR heq) ?_
  rcases le_total (4*W.s*W.A i t) (W.A i u*W.A u t+W.A i v*W.A v t) with hf|hf
  · left
    unfold Y G i
    linarith only [D.turnRich hne hf,mul_le_mul_of_nonneg_left (D.highPath t) (W.ha (W.v 2) t),
      mul_nonneg (mul_nonneg (mul_nonneg (W.ha (W.v 2) t) (W.ha t t)) (W.ha t (W.v 2))) D.jp.le]
  right
  refine ⟨D.turnSmall hne hv hf,?_,D.turnG,D.turnRestore⟩
  have hp := mul_nonneg (sq_nonneg W.s) (mul_nonneg (W.ha i t) D.vp.le)
  unfold Y Z i at *
  linarith only [D.turnGain hne,mul_le_mul_of_nonneg_left (D.keepLow t) (W.ha (W.v 2) t),
    mul_le_mul_of_nonneg_left D.iCap he,hp]

end BackFour
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

lemma turnImpossible (hne : W.v 3 = t) (hd : (ρ+W.s)*(W.A (W.v 2) t*W.A t (W.v 2))+monoFee R ρ W.s < W.detOut u v t) :
    False := by
  let i := W.v 2
  let U := max 0 (-W.col8 1 u)
  let H := max 0 (-W.col8 1 v)
  let P := 172/1000*R^2+W.A i t*W.A t i
  have hP : 0 ≤ P := add_nonneg (by positivity) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h2 := (W.innerStep D.card D.ht D.hn i).2
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at h2
  have hI : W.X 2 ≤ W.A i u*U+W.A i v*H+W.A i t*(-W.col8 1 t) := by
    change -W.col8 2 i ≤ _
    unfold U H
    linarith only [h2,mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 u)) (W.ha i u),
      mul_le_mul_of_nonneg_left (le_max_right 0 (-W.col8 1 v)) (W.ha i v)]
  have hd' : (ρ+W.s)*(W.A i t*W.A t i)+monoFee R ρ W.s < W.detOut v u t := by
    rw [show W.detOut v u t = W.detOut u v t by unfold detOut; ring]
    exact hd
  have hh := mul_le_mul_of_nonneg_left hI hP
  unfold P U H i at hh

  linarith only [hh,D.turnLoss hne,
    mul_le_mul_of_nonneg_left (D.highMax hd) (W.ha (W.v 2) u),
    mul_le_mul_of_nonneg_left (D.swap.highMax hd') (W.ha (W.v 2) v),
    mul_le_mul_of_nonneg_left (D.gainT hd) (W.ha (W.v 2) t),
    mul_pos (pow_pos D.spec.pos 2) (W.xp 2 (by decide))]
end BackFour

theorem returnBelowFour (W : Eight) (he : W.v 4 = W.v 2) : False := by
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ _)
  obtain ⟨x,hx,hx'⟩ := exists_max_image (univ.erase z) W.l (by rw [← card_pos]; simp)
  let R := ∑ j ∈ (univ.erase z).erase x, W.l j
  obtain ⟨h,-,hj,hsq,-⟩ := W.duoAt hz hx hx'
  have hs : W.s ≤ R/40 := by unfold R; linarith only [W.fourBelow hz hx hx' he]
  have D : W.Small R (W.l z) 4 := ⟨h,by decide,by decide,he,by linarith only [hs,h.pos]⟩
  obtain ⟨t,ht,hs'⟩ := W.mustMeet (by decide : 2 < 4) (by decide) he
  have hn := W.returnFourThird he ht hs'
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have B : W.BackFour R (W.l z) 4 t u v :=
    ⟨h,hj,D,hs,rfl,hsq,by decide,by decide,he,hs',ht,huv,mem_compl.mp hu,mem_compl.mp hv⟩
  have h : u ∈ W.N 2 ∨ v ∈ W.N 2 := by
    by_contra! h
    apply (W.returnFourExtra he).not_ge
    apply card_le_one.mpr
    have hh (r) (hr : r ∈ W.N 2) : r = W.v 2 := by
      apply D.inside le_rfl _ hr
      by_contra hx
      have ha := mem_compl.mpr hx
      rw [B.outside,mem_insert,mem_singleton] at ha
      exact ha.elim (fun e => h.1 (e ▸ hr)) (fun e => h.2 (e ▸ hr))
    exact fun a ha b hb => (hh a ha).trans (hh b hb).symm
  rcases h with h|h
  · exact B.swap.turnImpossible hn (B.swap.turnBound hn h hz hx hx' rfl rfl)
  exact B.turnImpossible hn (B.turnBound hn h hz hx hx' rfl rfl)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
namespace BackFour
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.BackFour R ρ q t u v)
include D

end BackFour

theorem noReturnTwo (W : Eight) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) : W.v q ≠ W.v 2 := by
  intro he
  have h := W.returnBelowFive hm he
  rcases (show q = 3 ∨ q = 4 by omega) with rfl|rfl
  · exact W.near (W.v_in 2 (by decide)) (he ▸ W.v_in 3 (by decide))
  exact W.returnBelowFour he
end NLA.Statements.MF15.Eight
