import MF15Proof.Matching

/-! Apply the window comparisons to the first and last possible matches. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma endShape (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hc : W.AllCost R)
    {t} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 0) :
    ¬W.cover t ∧ W.v 3 = t ∧ W.ends q := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hm⟩ := mem_Icc.mp ha
  obtain ⟨ha',haq,hpair⟩ := D.mateData ha hm hn
  have hmode : W.cover (W.v a) ∨ (a = 3 ∧ (W.N 2).card ≤ 1) := by
    by_cases hcov : W.cover (W.v a)
    · exact .inl hcov
    have ht' : W.v a ∈ W.suffix 2 := mem_image_of_mem W.v (mem_Icc.mpr ⟨ha,hm⟩)
    have he := D.forced hd hc ht' hn hcov
    refine .inr ⟨?_,(D.alternative hd ht' hn hcov).2.1⟩
    by_contra h
    have h3 := W.neg 3 (by decide)
    rw [he] at h3
    exact h3.not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hn) (W.neg a hm)
      (by omega) 3 (by decide) h)
  have hh : ¬W.cover (W.v a) ∧ W.ends q := by
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact W.different 2 (by decide) D.he
    have hq := D.hq
    have hq' := D.hm
    rcases (show q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact D.match4 hd hc ha' hm haq hn hpair hmode
    · exact D.match5 hd hc ha' hm haq hn hpair hmode
    · exact D.match6 hd hc ha' hm haq hn hpair hmode
    · exact D.match7 hd hc ha' hm haq hn hpair hmode
    · exact D.match8 hd hc ha' hm haq hn hpair hmode
  exact ⟨hh.1,D.forced hd hc (mem_image_of_mem W.v (mem_Icc.mpr ⟨ha,hm⟩)) hn hh.1,hh.2⟩

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma tracePair (hj : W.SquareBound R ρ)
    {x v i t} (hx : x ∉ W.suffix 2) (hv : v ∉ W.suffix 2) (hne : x ≠ v)
    (hi : i ∈ W.suffix 2) (ht : t ∈ W.suffix 2) (hit : i ≠ t) :
    W.A i t*W.A t i + 75/100*R^2 ≤ W.A x x*W.A v v - W.A v x*W.A x v := by
  have hout : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,D.card,card_pair hne]; decide
  have hs := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
  rw [hout,sum_pair hne,W.tr] at hs
  have hr := D.h.pos
  have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
    by_contra! hh
    linarith only [D.h.thin 2 q le_rfl D.hq D.hm D.he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
  have hab : 1-36/100*R ≤ W.A x x+W.A v v := by
    linarith only [hs,(W.suffix_cost 2).trans hl.le]
  have hxρ := (D.high hx).trans (D.h.diag x)
  have hmass : ρ^2+(1-ρ-R)*(1-ρ)+15/10*R^2 ≤ (W.A x x+W.A v v)^2 := by
    have hz : 0 ≤ 1-ρ-R := by linarith only [D.h.small,hr]
    have hp : 0 ≤ ρ := by linarith only [D.h.rho]
    have h0 : 0 ≤ 1-36/100*R := by linarith only [hz,hp,hr]
    linarith only [pow_le_pow_left₀ h0 hab 2,mul_nonneg hp hz,mul_nonneg hz hr.le,
      mul_le_mul_of_nonneg_right hxρ hr.le,sq_nonneg R]
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have hxi : x ≠ i := fun e => hx (e.symm ▸ hi)
  have hxt : x ≠ t := fun e => hx (e.symm ▸ ht)
  have hc : (∑ j ∈ ({x,v,i,t} : Finset _), (W.A^2) j j) ≤ (W.A^2).trace :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => powers_nn W.ha _ _ _)
  rw [sum_insert (by simp [hne,hxi,hxt] : x ∉ ({v,i,t} : Finset _)),
    sum_insert (by simp [hvi,hvt] : v ∉ ({i,t} : Finset _)),sum_pair hit] at hc
  have step (y z) (hyz : y ≠ z) :
      W.A y y*W.A y y+W.A y z*W.A z y ≤ (W.A^2) y y := by
    rw [sq,Matrix.mul_apply]
    exact pair_lower (fun r => W.A y r * W.A r y) y z hyz
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  unfold SquareBound at hj
  linarith only [hmass,hj,hc,step x v hne,step v x hne.symm,
    square_edge W.ha i t i,square_edge W.ha t i t]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D
lemma strongWeak (hj : W.SquareBound R ρ) (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {t} (ht : t ∈ W.suffix 2) (htn : t ∈ W.N 0) (hw : ¬W.cover t) :
    (W.A (W.v 2) t*W.A t (W.v 2) + 75/100*R^2)*W.X 1 ≤ W.col8 3 (W.v 1) := by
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
  have hi' : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hit : W.v 2 ≠ t := by
    intro e
    have hq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
    exact (W.inN.mp (show W.v 2 ∈ W.N 0 from e.symm ▸ htn)).not_ge
      (no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
        (W.inN.mp hq) D.hq.ne 0 (by decide) (by have := D.hq; omega))
  have hx2 : (W.A (W.v 2) t*W.A t (W.v 2) + 75/100*R^2)*(-W.col8 1 v) ≤ W.A v x*W.col8 2 x := by
    linarith only [mul_le_mul_of_nonneg_left hlow (W.ha v x),
      mul_le_mul_of_nonneg_left hh.le (W.ha x x),
      mul_le_mul_of_nonneg_right (D.tracePair hj hx' hv' hne hi' ht hit) hV.le]
  have uniq (r) (hn : r ∈ W.N 2) : r = W.v 2 :=
    card_le_one.mp (D.alternative hd ht htn hw).2.1 r hn _ (W.v_in 2 (by decide))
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

lemma weakGain (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (hj : W.SquareBound R ρ)
    (ht : W.v 3 ∈ W.N 0) (hw : ¬W.cover (W.v 3)) :
    (89/100:ℝ)^(2-1)*(W.s*R^(2-1))*W.X 2 ≤ W.col8 (2+2) (W.v 2) := by
  have ht' : W.v 3 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)
  obtain ⟨h1,h2,-⟩ := D.alternative hd ht' ht hw
  have hg := D.strongWeak hj hd ht' ht hw
  have hx := W.simple_drop (by decide : 1 < 8) h1
  have hy := W.simple_drop (by decide : 2 < 8) h2
  have hn : W.v 3 ∉ ({W.v 1} : Finset _) := by
    rw [mem_singleton]
    intro h
    exact hd _ (W.v_in 1 (by decide)) (h ▸ ht')
  have ha := W.relayStep (by decide : 2+2 ≤ 8) (by decide : 2 ≤ 2)
    (D.single hd (by decide)) _ hn
  rw [sum_singleton,show 2+2-1=3 by decide] at ha
  have hr := D.h.pos
  have hb : 89/100*(W.s*R) ≤ 75/100*R^2 := by
    linarith only [mul_le_mul_of_nonneg_right D.hs.le hr.le,sq_nonneg R]
  have hc : 0 ≤ W.A (W.v 2) (W.v 3)*W.A (W.v 3) (W.v 2) + 75/100*R^2 :=
    add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (by positivity)
  rw [show 2-1=1 from rfl,pow_one,pow_one]
  linarith only [ha,mul_le_mul_of_nonneg_right hb (W.xp 2 (by decide)).le,
    mul_le_mul_of_nonneg_left hx hc,mul_le_mul_of_nonneg_left hg (W.ha (W.v 2) (W.v 1)),
    mul_le_mul_of_nonneg_left hy (W.ha (W.v 2) (W.v 3))]

lemma meet (hc : W.AllCost R) (hj : W.SquareBound R ρ) :
    ∃ t ∈ W.N 1, t ∈ W.suffix 2 := by
  by_contra! hd
  obtain ⟨t,ht,ht'⟩ := W.earlyMeet D.hq D.hm D.he hd
  obtain ⟨hw,rfl,hend⟩ := D.endShape hd hc ht' ht
  have hg := D.weakGain hd hj ht hw
  have hr := D.h.pos
  have hs := W.hs
  rcases hend with ⟨e,-⟩|⟨_,h46,_⟩
  · have hh : W.v (2+2) = W.v 2 := by rw [← show q=2+2 from e,D.he]
    have hn := W.neg (2+2) (by decide)
    rw [hh] at hn
    have hx := W.xp 2 (by decide)
    exact hn.not_ge (le_trans (by positivity) hg)
  have hx := W.xp 3 (by decide)
  apply D.following hd (p:=4) (L:=2) (by decide) (by decide) (by decide) h46.symm
  · exact (mul_nonpos_of_nonneg_of_nonpos (W.ha _ _) (sub_nonpos.mpr hg)).trans (by positivity)
  intro i hi hi'
  exact W.earlyMark h46.symm (by decide) (by decide) (by decide) (Or.inl ⟨hi',by omega⟩)
end Small

lemma mustMeet (W : Eight) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    ∃ t ∈ W.N 1, t ∈ W.suffix 2 := by
  obtain ⟨R,ρ,h,ha,hj,-,hw,hf,h4,hc,hd⟩ := W.duoWitness
  have D : W.Small R ρ q := ⟨h,hq,hm,he,lt_of_not_ge fun hs =>
    W.noLargeRepeat h hj hc hd hw ha hf h4 hs hq hm he⟩
  exact D.meet ha hj

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma column : W.j ∈ W.suffix 2 ∧ W.A W.j W.j < W.s := by
  let i := W.v 2
  have hiq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
  have h0 : 0 ≤ W.col8 0 i := no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
    (W.inN.mp hiq) D.hq.ne 0 (by decide) (by have := D.hq; omega)
  have h1 : W.col8 1 i ≤ W.A i W.j := by
    have hh : W.col8 1 i+W.s*W.col8 0 i = (W.A^1) i W.j := lev_pair W.hd W.hs 1 i W.j
    rw [pow_one] at hh
    linarith only [hh,mul_nonneg W.hs.le h0]
  have h2 : W.col8 2 i+W.s*W.col8 1 i = (W.A^2) i W.j := lev_pair W.hd W.hs 2 i W.j
  have hn : W.col8 2 i < 0 := W.neg 2 (by decide)
  have hh : W.A W.j W.j < W.s := by
    apply lt_of_mul_lt_mul_left _ (W.ha i W.j)
    linarith only [square_edge W.ha i W.j W.j,h2,hn,mul_le_mul_of_nonneg_left h1 W.hs.le]
  exact ⟨Classical.byContradiction fun h => hh.not_ge (D.under.trans (D.high h)),hh⟩

lemma loneGain (h2 : (W.N 2).card ≤ 1) {v} (hv : v ∉ W.suffix 2) (_hn : v ∈ W.N 1) :
    W.A v v*W.s*(-W.col8 1 v) ≤ W.col8 3 v := by
  have hi : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hne : v ≠ W.v 2 := fun e => hv (e.symm ▸ hi)
  have hlow : W.A v v*W.col8 2 v+W.A v (W.v 2)*W.col8 2 (W.v 2) ≤ W.col8 3 v :=
    W.only_lower (W.v_in 2 (by decide)) h2 hne
  have hp : W.col8 2 v+W.s*W.col8 1 v = (W.A^2) v W.j := lev_pair W.hd W.hs 2 v W.j
  linarith only [hlow,D.iLoss v,congrArg (fun y => W.A v v*y) hp,
    mul_le_mul_of_nonneg_right (D.under.trans (D.high hv)) (powers_nn W.ha 2 v W.j)]

end Small
end NLA.Statements.MF15.Eight
