import MF15Proof.BlockCharges

/-! Exclude a four-row suffix starting with a return from level four. -/

namespace NLA.Statements.MF15
open Finset Matrix

lemma wingDrop8 (G : ℕ → ℝ) {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ m, 0 < dropTerm d (dropTerm c (dropTerm b G)) m →
      0 < dropTerm d (dropTerm c (dropTerm b G)) (m+1))
    {q : ℕ} (h : 2 ≤ q) (hq : G q < 0) (hq' : 0 < G (q+1))
    (hn : G (q+2) < 0 ∨ G (q+3) < 0) :
    dropTerm c (dropTerm b G) (q-1) ≤ 0 ∨
    dropTerm d (dropTerm c (dropTerm b G)) (q-2) ≤ 0 := by
  rcases hn with hn|hn
  · exact backwardDrop8 G hb hc hd hu h hq hq' hn
  let H := dropTerm b G
  let J := dropTerm c H
  have h1 : 0 < H q := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hq).trans hq')
  by_contra! he
  have h4 : 0 < dropTerm d J (q-1) := by
    simpa only [show q-2+1=q-1 by omega] using hu (q-2) he.2
  have h5 := hu (q-1) h4
  rw [show q-1+1=q by omega] at h5
  change 0 < J (q-1+1) - d * J (q-1) at h4
  rw [show q-1+1=q by omega] at h4
  have j0 : 0 < J q := (mul_pos hd he.1).trans (sub_pos.mp h4)
  have j1 : 0 < J (q+1) := (mul_pos hd j0).trans (sub_pos.mp h5)
  have h2 : 0 < H (q+1) := (mul_pos hc h1).trans (sub_pos.mp j0)
  have h3 : 0 < H (q+2) := (mul_pos hc h2).trans (sub_pos.mp j1)
  have g2 : 0 < G (q+2) := (mul_pos hb hq').trans (sub_pos.mp h2)
  exact hn.not_ge ((mul_pos hb g2).trans (sub_pos.mp h3)).le

namespace Eight
variable (W : Eight)
set_option maxHeartbeats 700000 in
lemma wingLocal8 {z a b c d : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (he : R = W.l a+W.l b+W.l c+W.l d)
    {r : Fin 6} {q : ℕ} (hq : r ∈ W.N q)
    (hev : W.col8 (q+3) r < W.s*W.l a^2*(-W.col8 q r)) :
    (∀ k < q, r ∉ W.N k) ∧ (3 ≤ q →
      let f := fun k => lev W.S W.l W.s k r W.j
      6*f q ≤ R*f (q-1) ∧ 16*f (q+2)+6*R^2*f q ≤ R^3*f (q-1)) := by
  have hx : 0 < -W.col8 q r := neg_pos.mpr (W.inN.mp hq)
  have fresh := W.backwardFresh8 hz hza.symm (L:=2) hq hev
  refine ⟨fresh,fun h => ?_⟩
  let f := fun k => lev W.S W.l W.s k r W.j
  let G := dropTerm (W.l a) f
  obtain ⟨hp,h1,h2⟩ := backwardFlags8 W.ha W.hd W.hl W.hs (W.inN.mp hq) a
  have hy' : W.s*(-W.col8 q r) ≤ f (q+2) := by
    unfold col8 f
    linarith! only [lev_pair W.hd W.hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h3 : G (q+2) < 0 ∨ G (q+3) < 0 := by
    by_cases hn : G (q+2) < 0
    · exact .inl hn
    have ht : W.l a*f (q+2) ≤ f (q+3) := sub_nonneg.mp (le_of_not_gt hn)
    right
    apply sub_neg.mpr
    change W.col8 (q+3) r < W.l a*f (q+3)
    linarith only [hev,mul_le_mul_of_nonneg_left ht (W.hl a).le,
      mul_le_mul_of_nonneg_left hy' (sq_nonneg (W.l a))]
  have hu := diff4_step W.ha W.hd W.hl W.hs r W.j a b c d z hab hac had hbc hbd hcd
    hza hzb hzc hzd hz
  have hz' := wingDrop8 G (W.hl b) (W.hl c) (W.hl d) hu (by omega : 2 ≤ q) h1 h2 h3
  have hnn (m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ q) : 0 ≤ f m := by
    have ht : 0 ≤ f (m-1+1) := le_of_not_gt fun hneg => fresh (m-1) (by omega) (W.inN.mpr hneg)
    rwa [Nat.sub_add_cancel hm] at ht
  rw [he]
  refine charge_drop _ _ _ _ _ _ _ _ (W.hl a) (W.hl b) (W.hl c) (W.hl d)
    (hnn (q-1) (by omega) (by omega)) hp.le hx.le ((mul_pos W.hs hx).le.trans hy') ?_
  unfold G dropTerm at hz'
  simp only [show q-2+1=q-1 by omega,show q-1+1=q by omega] at hz'
  rcases hz' with hh|hh
  · left
    linarith! only [hh]
  · right
    unfold cubicSum pairSum
    linarith! only [hh,mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (W.hl a).le (W.hl b).le)
      (W.hl c).le) (W.hl d).le) (hnn (q-2) (by omega) (by omega))]
end Eight
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma wingCube8 {z a b c d : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (he : R = W.l a+W.l b+W.l c+W.l d)
    {r : Fin 6} {q : ℕ} (hq : r ∈ W.N q) (h : 3 ≤ q)
    (hev : W.col8 (q+3) r < W.s*W.l a^2*(-W.col8 q r)) :
    16*(W.A^3) r r ≤ R^3 := by
  obtain ⟨h1,h2⟩ := W.wingLocal8 hz hab hac had hbc hbd hcd hza hzb hzc hzd he hq hev
  have hr : 0 < R := by
    rw [he]
    exact add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _)
  have ht : 0 ≤ lev W.S W.l W.s (q-3+1) r W.j :=
    le_of_not_gt fun hneg => h1 (q-3) (by omega) (W.inN.mpr hneg)
  rw [show q-3+1=q-2 by omega] at ht
  have hs := backwardLoops8 W.ha W.hd W.hs r W.j h (W.inN.mp hq) ht hr (h2 h).1 (h2 h).2
  linarith only [hs.2.2.1,mul_nonneg (sq_nonneg R) (W.ha r r)]

set_option maxHeartbeats 800000 in
lemma wingPredecessor8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {p q m : ℕ} (hp : 4 ≤ p) (hq : 3 ≤ q) (hm : m ≤ 3) (he : q+m=p)
    {i : Fin 6} (hi : W.N p = {i}) (hit : i ∈ W.N (p+3)) :
    ∃ r ∈ W.N q, W.col8 (q+3) r < (W.A^3) i i*(-W.col8 q r) ∧ 16*(W.A^3) r r ≤ R^3 := by
  have hni : i ∈ W.N p := by rw [hi]; simp
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,ha,ham⟩ := exists_max_image T W.l (card_pos.mp (by omega))
  obtain ⟨b,c,d,hbc,hbd,hcd,ht⟩ := card_eq_three.mp
    (show (T.erase a).card = 3 by rw [card_erase_of_mem ha,hc])
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hb := mem_erase.mp (show b ∈ T.erase a by rw [ht]; simp)
  have hc' := mem_erase.mp (show c ∈ T.erase a by rw [ht]; simp)
  have hd := mem_erase.mp (show d ∈ T.erase a by rw [ht]; simp)
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    change R = ∑ i ∈ T, W.l i at hR
    rw [hR,← insert_erase ha,ht]
    simp [hb.1.symm,hc'.1.symm,hd.1.symm,hbc,hbd,hcd,add_assoc]
  have hcube := backwardCube8 W.ha W.hd W.hl W.hs i W.j hp (by omega : p < p+3)
    (W.inN.mp hni) (W.inN.mp hit) a b c d hb.1.symm hc'.1.symm hd.1.symm hbc hbd hcd hz
    (hn _ ha) (hn _ hb.2) (hn _ hc'.2) (hn _ hd.2) (le_refl _) (ham _ hb.2) (ham _ hc'.2) (ham _ hd.2)
  subst p
  obtain ⟨r,hr,_,hl⟩ := W.backwardWeight8 hm hi (e:=0) le_rfl (L:=3)
    (by rw [zero_mul]; exact W.inN.mp hit)
  rw [add_zero] at hl
  exact ⟨r,hr,hl,W.wingCube8 hz hb.1.symm hc'.1.symm hd.1.symm hbc hbd hcd
    (hn _ ha) (hn _ hb.2) (hn _ hc'.2) (hn _ hd.2) heq hr hq
    (hl.trans_le (mul_le_mul_of_nonneg_right hcube.le (neg_nonneg.mpr (W.inN.mp hr).le)))⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset
lemma towerLoss8 {a b c d x t f g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : g+(a+b+c)*x+(a*b+a*c+b*c)*t ≤ a*b*c*f ∨
      g+(a+b+c+d)*x+pairSum a b c d*t ≤ cubicSum a b c d*f) :
    16*x ≤ (a+b+c+d)^2*f := by
  have hh : (a+b+c+d)*x ≤ cubicSum a b c d*f := by
    rcases h with h|h
    · have ht' : 0 ≤ (a*b+a*c+b*c)*t := by positivity
      have h1 : x ≤ a*b*f := by
        apply le_of_mul_le_mul_left _ hc
        linarith only [h,hg,ht',show 0 ≤ (a+b)*x by positivity]
      unfold cubicSum
      linarith only [h,hg,ht',mul_le_mul_of_nonneg_left h1 hd.le,
        show 0 ≤ (a*c*d+b*c*d)*f by positivity]
    linarith only [h,hg,show 0 ≤ pairSum a b c d*t by unfold pairSum; positivity]
  apply le_of_mul_le_mul_left _ (show 0 < a+b+c+d by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right (sym_bounds a b c d ha hb hc hd).1 hf]

namespace Eight
variable (W : Eight)
def Ready8 (R : ℝ) (q : ℕ) (r : Fin 6) : Prop :=
  (∀ k < q, r ∉ W.N k) ∧ W.Low8 R r ∧ W.A r r < 16/100*R ∧
    16*W.s*(-W.col8 q r) ≤ R^2*(W.A^(q-1)) r W.j

end Eight
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 700000 in
lemma towerLocal8 {z a b c d : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (he : R = W.l a+W.l b+W.l c+W.l d)
    {r : Fin 6} {q : ℕ} (hq : r ∈ W.N q)
    (h : 3 ≤ q)
    (hev : W.col8 (q+2) r < W.s*W.l a*(-W.col8 q r) ∨ W.col8 (q+3) r < W.s*W.l a^2*(-W.col8 q r)) :
    W.Ready8 R q r := by
  have hx : 0 < -W.col8 q r := neg_pos.mpr (W.inN.mp hq)
  have fresh : ∀ k < q, r ∉ W.N k := by
    rcases hev with hn|hn
    · exact W.backwardFresh8 hz hza.symm (L:=1) hq (by rw [pow_one]; exact hn)
    exact W.backwardFresh8 hz hza.symm (L:=2) hq hn
  let f := fun k => lev W.S W.l W.s k r W.j
  let G := dropTerm (W.l a) f
  obtain ⟨hp,h1,h2⟩ := backwardFlags8 W.ha W.hd W.hl W.hs (W.inN.mp hq) a
  have hy' : W.s*(-W.col8 q r) ≤ f (q+2) := by
    unfold col8 f
    linarith! only [lev_pair W.hd W.hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h3 : G (q+2) < 0 ∨ G (q+3) < 0 := by
    rcases hev with hev|hev
    · left
      apply sub_neg.mpr
      change W.col8 (q+2) r < W.l a*f (q+2)
      linarith only [hev,mul_le_mul_of_nonneg_left hy' (W.hl a).le]
    by_cases hn : G (q+2) < 0
    · exact .inl hn
    have ht : W.l a*f (q+2) ≤ f (q+3) := sub_nonneg.mp (le_of_not_gt hn)
    right
    apply sub_neg.mpr
    change W.col8 (q+3) r < W.l a*f (q+3)
    linarith only [hev,mul_le_mul_of_nonneg_left ht (W.hl a).le,
      mul_le_mul_of_nonneg_left hy' (sq_nonneg (W.l a))]
  have hu := diff4_step W.ha W.hd W.hl W.hs r W.j a b c d z hab hac had hbc hbd hcd
    hza hzb hzc hzd hz
  have hz' := wingDrop8 G (W.hl b) (W.hl c) (W.hl d) hu (by omega : 2 ≤ q) h1 h2 h3
  have hnn (m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ q) : 0 ≤ f m := by
    have ht : 0 ≤ f (m-1+1) := le_of_not_gt fun hneg => fresh (m-1) (by omega) (W.inN.mpr hneg)
    rwa [Nat.sub_add_cancel hm] at ht
  let a' := W.l a
  let b' := W.l b
  let c' := W.l c
  let d' := W.l d
  let X := -W.col8 q r
  have hh : f (q+2)+(a'+b'+c')*X+(a'*b'+a'*c'+b'*c')*f q ≤ a'*b'*c'*f (q-1) ∨
      f (q+2)+(a'+b'+c'+d')*X+pairSum a' b' c' d'*f q ≤ cubicSum a' b' c' d'*f (q-1) := by
    unfold a' b' c' d' X col8 f
    unfold G dropTerm at hz'
    simp only [show q-2+1=q-1 by omega,show q-1+1=q by omega] at hz'
    rcases hz' with hh|hh
    · left
      linarith! only [hh]
    · right
      unfold cubicSum pairSum
      linarith! only [hh,mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (W.hl a).le (W.hl b).le)
        (W.hl c).le) (W.hl d).le) (hnn (q-2) (by omega) (by omega))]
  have hv := hnn (q-1) (by omega) (by omega)
  have hg := (mul_pos W.hs hx).le.trans hy'
  have hL := towerLoss8 (W.hl a) (W.hl b) (W.hl c) (W.hl d) hx.le hp.le hv hg hh
  have hc := charge_drop _ _ _ _ _ _ _ _ (W.hl a) (W.hl b) (W.hl c) (W.hl d) hv hp.le hx.le hg hh
  rw [← he] at hL hc
  have hr : 0 < R := he.symm ▸ add_pos (add_pos (add_pos (W.hl a) (W.hl b)) (W.hl c)) (W.hl d)
  obtain ⟨h2,h3,h4,h5⟩ := backwardLoops8 W.ha W.hd W.hs r W.j h (W.inN.mp hq)
    (hnn (q-2) (by omega) (by omega)) hr hc.1 hc.2
  refine ⟨fresh,⟨?_,h4⟩,h5,?_⟩
  · rcases le_total (3*W.s) (2*R) with hs|hs
    · linarith only [h2,mul_le_mul_of_nonneg_right hs hr.le]
    have hn := powers_nn W.ha 2 r r
    apply le_of_mul_le_mul_left _ hr
    linarith only [h3,mul_le_mul_of_nonneg_right hs hn,pow_pos hr 3]
  have hp' := lev_pair W.hd W.hs (q-1) r W.j
  rw [show q-1+1=q by omega] at hp'
  unfold f at hL
  linarith only [mul_le_mul_of_nonneg_left hL W.hs.le,
    mul_le_mul_of_nonneg_left (show W.s*lev W.S W.l W.s (q-1) r W.j ≤ (W.A^(q-1)) r W.j by
      linarith only [hp',hp]) (sq_nonneg R)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma towerPredecessor8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {p q m : ℕ} (hp : 4 ≤ p) (hq : 3 ≤ q) (hm : m ≤ 2) (he : q+m=p)
    {i : Fin 6} (hi : W.N p = {i}) (hit : i ∈ W.N (p+2) ∨ i ∈ W.N (p+3)) :
    ∃ r ∈ W.N q, W.Ready8 R q r := by
  have hni : i ∈ W.N p := by rw [hi]; simp
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,ha,ham⟩ := exists_max_image T W.l (card_pos.mp (by omega))
  obtain ⟨b,c,d,hbc,hbd,hcd,ht⟩ := card_eq_three.mp
    (show (T.erase a).card = 3 by rw [card_erase_of_mem ha,hc])
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hb := mem_erase.mp (show b ∈ T.erase a by rw [ht]; simp)
  have hc' := mem_erase.mp (show c ∈ T.erase a by rw [ht]; simp)
  have hd := mem_erase.mp (show d ∈ T.erase a by rw [ht]; simp)
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    change R = ∑ i ∈ T, W.l i at hR
    rw [hR,← insert_erase ha,ht]
    simp [hb.1.symm,hc'.1.symm,hd.1.symm,hbc,hbd,hcd,add_assoc]
  rcases hit with hit|hit
  · obtain ⟨hcost,r,hr,_,hbound,_⟩ := W.backwardReturn8 hz hy hR (by omega) hm he hi hit
    refine ⟨r,hr,W.towerLocal8 hz hb.1.symm hc'.1.symm hd.1.symm hbc hbd hcd
      (hn _ ha) (hn _ hb.2) (hn _ hc'.2) (hn _ hd.2) heq hr hq (.inl ?_)⟩
    apply hbound.trans_le
    apply mul_le_mul_of_nonneg_right _ (neg_nonneg.mpr (W.inN.mp hr).le)
    have hmax : R ≤ 4*W.l a := by linarith only [heq,ham _ hb.2,ham _ hc'.2,ham _ hd.2]
    linarith only [hcost,mul_le_mul_of_nonneg_left hmax W.hs.le,mul_pos W.hs (W.hl a)]
  have hcube := backwardCube8 W.ha W.hd W.hl W.hs i W.j hp (by omega : p < p+3)
    (W.inN.mp hni) (W.inN.mp hit) a b c d hb.1.symm hc'.1.symm hd.1.symm hbc hbd hcd hz
    (hn _ ha) (hn _ hb.2) (hn _ hc'.2) (hn _ hd.2) (le_refl _) (ham _ hb.2) (ham _ hc'.2) (ham _ hd.2)
  subst p
  obtain ⟨r,hr,_,hl⟩ := W.backwardWeight8 (by omega : m ≤ 3) hi (e:=0) le_rfl (L:=3)
    (by rw [zero_mul]; exact W.inN.mp hit)
  rw [add_zero] at hl
  exact ⟨r,hr,W.towerLocal8 hz hb.1.symm hc'.1.symm hd.1.symm hbc hbd hcd
    (hn _ ha) (hn _ hb.2) (hn _ hc'.2) (hn _ hd.2) heq hr hq
    (.inr (hl.trans_le (mul_le_mul_of_nonneg_right hcube.le (neg_nonneg.mpr (W.inN.mp hr).le))))⟩
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix

lemma twiceOnly8 {W : Eight} {i : Fin 6} {m n : ℕ}
    (hmn : m < n) (hm : i ∈ W.N m) (hn : i ∈ W.N n)
    {k : ℕ} (hk : i ∈ W.N k) : k=m ∨ k=n := by
  by_contra! h
  exact (W.inN.mp hk).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hm) (W.inN.mp hn)
    hmn.ne k h.1.symm h.2.symm)

lemma onlyOne8 {W : Eight} {i : Fin 6} (h : ¬ W.TwiceFrom8 i)
    {m n : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 8) (hn : 3 ≤ n) (hn' : n ≤ 8)
    (h1 : i ∈ W.N m) (h2 : i ∈ W.N n) : m=n := by
  rcases lt_trichotomy m n with hl|he|hl
  · exact (h ⟨m,n,hm,hl,hn',h1,h2⟩).elim
  · exact he
  exact (h ⟨n,m,hn,hl,hm',h2,h1⟩).elim

namespace WingPlace8
variable {W : Eight} {w a : Fin 6} {j : ℕ} {z y : Fin 6} {R : ℝ}
  (P : W.WingPlace8 w a j z y R)
include P

lemma suffixFour {k L : ℕ} (hk : 5 ≤ k) (hu : k+L ≤ 8) (hl : L=2 ∨ L=3)
    (he : W.v (k+L) = W.v k)
    {x : Fin 6} (hx : x ∈ W.suffix 3) (hxa : x ≠ a) (ho : ¬ W.TwiceFrom8 x) :
    W.suffix 3 = {W.v 3,W.v k,a,x} := by
  have hc := W.v_in 3 (by decide)
  have ht := W.v_in k (by omega)
  have hc' : W.v 3 ∈ W.N j := P.F.he ▸ W.v_in j P.F.hm
  have ht' : W.v k ∈ W.N (k+L) := he ▸ W.v_in (k+L) hu
  have hj := P.F.hj
  have hkl : k < k+L := by omega
  have hct : W.v 3 ≠ W.v k := by
    intro e
    have h := twiceOnly8 hkl ht ht' (show W.v k ∈ W.N 3 from e ▸ hc)
    omega
  have hca : W.v 3 ≠ a := by
    intro e
    have h := twiceOnly8 hj hc hc' (show W.v 3 ∈ W.N 1 from e.symm ▸ P.ha)
    omega
  have hta : W.v k ≠ a := by
    intro e
    have h := twiceOnly8 hkl ht ht' (show W.v k ∈ W.N 1 from e.symm ▸ P.ha)
    omega
  have hcx : W.v 3 ≠ x := by rintro rfl; exact ho ⟨_,_,le_rfl,hj,P.F.hm,hc,hc'⟩
  have htx : W.v k ≠ x := by rintro rfl; exact ho ⟨_,_,by omega,hkl,hu,ht,ht'⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset (P.late hj P.F.hm hc')
    (insert_subset (P.late (by omega) (by omega) ht)
      (insert_subset P.ha' (singleton_subset_iff.mpr hx)))) ?_
  rw [P.F.hb]
  simp [hct,hca,hcx,hta,htx,hxa.symm]

lemma single {x : Fin 6} (hx : x ∈ W.suffix 3) (hxa : x ≠ a) (ho : ¬ W.TwiceFrom8 x)
    {m : ℕ} (hm : 4 ≤ m) (hm' : m ≤ 8) : W.N m = {W.v m} := by
  obtain ⟨k,L,hk,hu,hl,he⟩ := P.double
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ W.v_in m hm'⟩
  have hb := P.late hm hm' hr
  rw [P.suffixFour hk hu hl he hx hxa ho,mem_insert,mem_insert,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · have h := twiceOnly8 P.F.hj (W.v_in 3 (by decide))
      (show W.v 3 ∈ W.N j from P.F.he ▸ W.v_in j P.F.hm) hr
    rw [show m=j by omega,P.F.he]
  · rcases twiceOnly8 (by omega : k < k+L) (W.v_in k (by omega))
      (show W.v k ∈ W.N (k+L) from he ▸ W.v_in (k+L) hu) hr with e|e
    · rw [e]
    rw [e,he]
  · obtain ⟨q,hq,hq',heq⟩ := P.future P.ha'
    have h := twiceOnly8 (by omega : 1 < q) P.ha
      (show r ∈ W.N q from heq ▸ W.v_in q hq') hr
    rw [show m=q by omega,heq]
  obtain ⟨q,hq,hq',heq⟩ := P.future hx
  rw [onlyOne8 ho (by omega) hm' (by omega) hq' hr (show r ∈ W.N q from heq ▸ W.v_in q hq'),heq]

lemma alone {x : Fin 6} (hx : x ∈ W.suffix 3) (hxa : x ≠ a) (ho : ¬ W.TwiceFrom8 x) :
    W.N 4 = {x} ∧ ∀ p < 4, x ∉ W.N p := by
  obtain ⟨k,L,hk,hu,hl,he⟩ := P.double
  have ht' : W.v k ∈ W.N (k+L) := he ▸ W.v_in (k+L) hu
  obtain ⟨r,hr,_,hf⟩ := W.backwardAny8 hl (by omega) (by omega : 4 ≤ k) (by omega)
    (P.single hx hxa ho (by omega) (by omega)) ht'
  have hb := P.late (by decide : 3 < 4) (by decide) hr
  rw [P.suffixFour hk hu hl he hx hxa ho,mem_insert,mem_insert,mem_insert,mem_singleton] at hb
  have eq : r=x := by
    rcases hb with rfl|rfl|rfl|e
    · exact (hf 3 (by decide) (W.v_in _ (by decide))).elim
    · have h := twiceOnly8 (by omega : k < k+L) (W.v_in k (by omega)) ht' hr
      omega
    · exact (hf 1 (by decide) P.ha).elim
    exact e
  subst r
  have hn := P.single hx hxa ho (by decide : 4 ≤ 4) (by decide)
  exact ⟨by rw [hn,← mem_singleton.mp (hn ▸ hr : x ∈ ({W.v 4} : Finset (Fin 6)))],hf⟩
end WingPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma unchosen8 {p q : ℕ} (hp : 3 ≤ p) (hu : p ≤ 8) (hq : p < q) (hn : W.v p ∈ W.N q)
    {R ρ : ℝ} (h : W.Spectral R ρ) :
    let b := W.D p
    let T := futureD W.A W.v p 8
    let H := futureH W.A W.v p 8
    T^2+H+2*b*T < R^2/8 ∧ b+T ≤ 1.75*W.s ∧ b < 0.16*R ∧ (W.suffix p).card ≤ 4 := by
  intro b T H
  obtain ⟨a,c,d,e,hac,had,hae,hcd,hce,hde,he⟩ := h.quart
  have ht : 0 ≤ T := future_nn W.ha W.v p 8
  have hh : 0 ≤ H := future_sq W.A W.v p 8
  have hb : 0 ≤ b := W.d_nn p
  have hr := h.pos
  have hneg := W.neg p hu
  have hlim : b < 0.16*R := by
    have hm := (chargedCube W.ha W.hd W.hl W.hs (W.v p) W.j hp hq hneg (W.inN.mp hn)
      a c d e hac had hae hcd hce hde).2
    rw [← he] at hm
    unfold b D
    linarith only [hm]
  have hl : T^2+H+2*b*T < R^2/8 := by
    have hs := small_loss W.ha W.hd W.hl W.hs (W.v p) W.j (by omega : 2 ≤ p) hq
      hneg (W.inN.mp hn) a c d e hac had hae hcd hce hde
    rw [← he] at hs
    have hm : b*(W.A^(p-1)) (W.v p) W.j ≤ (W.A^p) (W.v p) W.j := by
      have h1 := single_le_sum (f:=fun i => W.A (W.v p) i*(W.A^(p-1)) i W.j)
        (fun i _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ (W.v p))
      rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at h1
      exact h1
    have hw : HeavyDip W.A W.S W.l W.s W.j p T H (W.v p) := W.heavy p (by omega) hu
    unfold HeavyDip at hw
    by_contra! hu'
    linarith only [hw,hs,mul_le_mul_of_nonneg_left hm ht,
      mul_le_mul_of_nonneg_right hu' (powers_nn W.ha (p-1) (W.v p) W.j)]
  refine ⟨hl,?_,hlim,?_⟩
  · have hf : W.v p ∉ W.N (p-2) := fun hx => by
      have he' := twiceOnly8 hq (W.v_in p hu) hn hx
      omega
    have hf' : b < W.s := W.fresh_lt (m:=p-2)
      (by rw [Nat.sub_add_cancel (by omega : 2 ≤ p)];exact W.v_in p hu) hf
    have hprev : 0 ≤ lev W.S W.l W.s (p-2+1) (W.v p) W.j :=
      le_of_not_gt fun hx => hf (W.inN.mpr hx)
    have hw := heavy_fresh W.ha W.hd W.hs (m:=p-2) ht hh
      (show HeavyDip W.A W.S W.l W.s W.j (p-2+2) T H (W.v p) by
        rw [Nat.sub_add_cancel (by omega : 2 ≤ p)]; exact W.heavy p (by omega) hu) hprev
    change T^2+H+2*T*b < 2*W.s^2 at hw
    by_contra! hv
    linarith only [hw,hh,pow_le_pow_left₀ hb hf'.le 2,sq_nonneg W.s,
      pow_le_pow_left₀ (mul_nonneg (by norm_num) W.hs.le) hv.le 2]
  have hv : b+T < 0.4*R := by
    by_contra! hh'
    linarith only [hl,hh,sq_nonneg R,pow_le_pow_left₀ hb hlim.le 2,
      pow_le_pow_left₀ (by positivity) hh' 2]
  have hm := W.suffix_cost p
  rw [← Ioc_insert_left hu,sum_insert (by simp)] at hm
  change _ ≤ b+T at hm
  by_contra! hh'
  have hc : (W.suffix p)ᶜ.card ≤ 1 := by rw [card_compl];simp; omega
  have hg := sum_le_sum (s:=(W.suffix p)ᶜ) (fun i _ => h.diag i)
  rw [sum_const,nsmul_eq_mul] at hg
  have hg' := hg.trans (mul_le_of_le_one_left (by linarith only [h.rho] : 0 ≤ ρ)
    (by exact_mod_cast hc))
  linarith only [hm,hv,hg',h.small,hr,sum_add_sum_compl (W.suffix p) (fun i => W.A i i),W.tr]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix

structure FourPlace8 (W : Eight) (j : ℕ) (z y : Fin 6) (R : ℝ) : Prop where
  F : W.ReturnFrame8 4 j
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i
  hs : 0.06*R ≤ W.s
  two : ∀ k, 2 < k → k ≤ 8 → W.v 2 ∉ W.N k
  out3 : W.v 3 ∉ W.suffix 4

namespace FourPlace8
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.FourPlace8 j z y R)
include P
lemma spectral : W.Spectral R (W.l z) := P.hR.symm ▸ (W.duoAt P.hz P.hy P.hy').1

lemma future {r : Fin 6} (hr : r ∈ W.suffix 4) :
    ∃ k, 4 < k ∧ k ≤ 8 ∧ r ∈ W.N k := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hl,hh⟩ := mem_Icc.mp hq
  rcases hl.eq_or_lt with e|e
  · subst q
    exact ⟨j,P.F.hj,P.F.hm,P.F.he ▸ W.v_in j P.F.hm⟩
  exact ⟨q,e,hh,W.v_in q hh⟩

lemma out2 : W.v 2 ∉ W.suffix 4 := by
  intro h
  obtain ⟨k,hk,hu,hr⟩ := P.future h
  exact P.two k (by omega) hu hr

lemma outside {r : Fin 6} (hr : r ∉ W.suffix 4) : r=W.v 2 ∨ r=W.v 3 := by
  have hc : (W.suffix 4)ᶜ = {W.v 2,W.v 3} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr P.out2)
      (singleton_subset_iff.mpr (mem_compl.mpr P.out3))) ?_
    rw [card_compl,P.F.hb,card_pair (W.different 2 (by decide)).symm]; decide
  have he := mem_compl.mpr hr
  rwa [hc,mem_insert,mem_singleton] at he

lemma within4 : W.N 4 ⊆ W.suffix 4 := by
  intro r hr
  by_contra h
  rcases P.outside h with rfl|rfl
  · exact P.two 4 (by decide) (by decide) hr
  exact W.near (W.v_in 3 (by decide)) hr

lemma late {q : ℕ} (hq : 4 ≤ q) : W.N q ⊆ W.suffix 4 := by
  rcases hq.eq_or_lt with e|e
  · subst q; exact P.within4
  intro r hr
  by_contra hn
  have h := P.spectral
  have hl := W.afterAll h (by decide : 2 ≤ 4) (by
    intro x hx
    obtain ⟨k,hk,_,hm⟩ := P.future (P.within4 hx)
    exact ⟨k,hk,hm⟩) e hr
  linarith only [hl,(P.F.outsideMass h hn).2,h.pos]

lemma firstHit : ∃ r ∈ W.N 1, r ∈ W.suffix 4 := by
  by_contra! h
  have h1 : W.N 1 = {W.v 3} := by
    apply eq_of_subset_of_card_le
    · intro r hr
      exact mem_singleton.mpr ((P.outside (h r hr)).resolve_left
        (fun e => W.near hr (e.symm ▸ W.v_in 2 (by decide))))
    rw [card_singleton]
    exact card_pos.mpr ⟨_,W.v_in _ (by decide)⟩
  have hne : W.v 2 ≠ W.v 3 := (W.different 2 (by decide)).symm
  have hsp := P.spectral
  have h13 : W.v 3 ∈ W.N 1 := by simp [h1]
  have hg := W.coupledGain hsp (m:=0) (x:=W.v 2) (D:=0.89*R) h13
    (by simp [h1]) hne (by linarith only [P.F.pairMass hsp hne P.out2 P.out3,hsp.small])
    (by linarith only [hsp.pos]) (by
      intro r hr hn
      have hb : r ∈ W.suffix 4 := by
        by_contra ho
        have he := (P.outside ho).resolve_left hn
        exact W.near hr (he.symm ▸ W.v_in 3 (by decide))
      obtain ⟨k,hk,_,hrk⟩ := P.future hb
      exact ⟨k,by omega,hrk⟩)
  have hp : 0 < -W.col8 1 (W.v 3) := neg_pos.mpr (W.inN.mp h13)
  have hr := hsp.pos
  have hs := W.hs
  exact (W.neg 3 (by decide)).not_ge ((by positivity : 0 ≤ 0.89*R*(W.s*(-W.col8 1 (W.v 3)))).trans hg)

lemma secondHit : ∃ r ∈ W.N 2, r ∈ W.suffix 4 :=
  ReturnFrame8.insideEarlier (m:=1) P.F P.hz P.hy P.hy' P.hR P.hs P.out3

lemma thirdHit : ∃ r ∈ W.N 3, r ∈ W.suffix 4 := by
  by_contra! hall
  have h3 : W.N 3 = {W.v 3} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (P.outside (hall r hr)).resolve_left
      (fun e => P.two 3 (by decide) (by decide) (e ▸ hr)),fun e => e.symm ▸ W.v_in 3 (by decide)⟩
  have hne : W.v 2 ≠ W.v 3 := (W.different 2 (by decide)).symm
  have hf : W.v 4 ∉ W.N 2 := by
    intro h
    have hj := P.F.hj
    have hn : W.v 4 ∈ W.N j := P.F.he ▸ W.v_in j P.F.hm
    exact (W.inN.mp h).not_ge (no_third W.ha W.hd W.hl W.hs (W.neg 4 (by decide))
      (W.inN.mp hn) hj.ne 2 (by decide) (by omega))
  have h := P.spectral
  have he := ReturnFrame8.freshSuffixMass (m:=1) P.F hne P.out2 P.out3 hf
  exact W.earlyMaximum8 P.hz P.hy P.hy' P.hR P.hs (P.F.outsideMass h P.out3).2
    (by linarith only [he,h.small,h.diag (W.v 2)]) h3 le_rfl
    (fun _ hr => P.future (P.within4 hr))
end FourPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.FourPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (P : W.FourPlace8 j z y R)
include P

lemma earlyEq {i : Fin 6} {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (hi : i ∈ W.suffix 4)
    (ha : i ∈ W.N m) (hb : i ∈ W.N n) : m = n := by
  obtain ⟨k,hk,_,hki⟩ := P.future hi
  by_contra h
  exact (W.inN.mp hki).not_ge (no_third W.ha W.hd W.hl W.hs
    (W.inN.mp ha) (W.inN.mp hb) h k (by omega) (by omega))

lemma layers : ∃ f : ℕ → Fin 6, (∀ m ∈ Icc 1 4, W.N m ∩ W.suffix 4 = {f m}) ∧
    (∀ x ∈ W.suffix 4, ∃ m ∈ Icc 1 4, f m = x) := by
  have ex (m : ℕ) : ∃ x : Fin 6, m ∈ Icc 1 4 → x ∈ W.N m ∧ x ∈ W.suffix 4 := by
    by_cases h : m ∈ Icc 1 4
    · have hl := mem_Icc.mp h
      obtain ⟨x,hx,hb⟩ : ∃ x ∈ W.N m, x ∈ W.suffix 4 := by
        rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl|rfl
        · exact P.firstHit
        · exact P.secondHit
        · exact P.thirdHit
        exact ⟨_,W.v_in 4 (by decide),P.within4 (W.v_in 4 (by decide))⟩
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose f hf using ex
  have hinj : Set.InjOn f ↑(Icc 1 4) := by
    intro m hm n hn he
    exact P.earlyEq (mem_Icc.mp hm).2 (mem_Icc.mp hn).2 (hf m hm).2 (hf m hm).1
      (he.symm ▸ (hf n hn).1)
  have he : (Icc 1 4).image f = W.suffix 4 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun m hm => (hf m hm).2) ?_
    rw [card_image_of_injOn hinj,P.F.hb,Nat.card_Icc]
  have hsur (x) (hx : x ∈ W.suffix 4) : ∃ m ∈ Icc 1 4, f m = x :=
    mem_image.mp (he.symm ▸ hx)
  refine ⟨f,?_,hsur⟩
  intro m hm
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hn,hb⟩
    obtain ⟨k,hk,rfl⟩ := hsur x hb
    rw [P.earlyEq (mem_Icc.mp hk).2 (mem_Icc.mp hm).2 hb (hf k hk).1 hn]
  rintro rfl
  exact hf m hm

lemma zeroOut {x : Fin 6} (hx : x ∈ W.N 0) : x ∉ W.suffix 4 := by
  intro hb
  obtain ⟨f,hf,hs⟩ := P.layers
  obtain ⟨m,hm,rfl⟩ := hs x hb
  have ha : f m ∈ W.N m := (mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 4 by simp [hf m hm])).1
  have he := P.earlyEq (by decide : 0 ≤ 4) (mem_Icc.mp hm).2 hb hx ha
  have := (mem_Icc.mp hm).1
  omega

lemma zeroRet (x) (hx : x ∈ W.N 0) : x ∉ W.suffix 4 ∧ (x ∈ W.N 2 ∨ x ∈ W.N 3) := by
  have hb := P.zeroOut hx
  exact ⟨hb,(P.outside hb).imp (fun (e : x=W.v 2) => e.symm ▸ W.v_in 2 (by decide))
    (fun (e : x=W.v 3) => e.symm ▸ W.v_in 3 (by decide))⟩

lemma lateSingle {k : ℕ} (hk : 4 < k) (hu : k ≤ 8) {x : Fin 6} (hx : x ∈ W.N k) :
    W.N k = {x} := by
  have hor (r) (hr : r ∈ W.N k) : r = W.v k := by
    have hb := P.late hk.le hr
    obtain ⟨f,hf,hs⟩ := P.layers
    obtain ⟨m,hm,he⟩ := hs r hb
    have ha : r ∈ W.N m :=
      (mem_inter.mp (show r ∈ W.N m ∩ W.suffix 4 by simp [hf m hm,he])).1
    have hm' := (mem_Icc.mp hm).2
    obtain ⟨q,hq,eq⟩ := mem_image.mp hb
    have hq' := mem_Icc.mp hq
    obtain ⟨l,hl,h8,he'⟩ : ∃ l, 4 < l ∧ l ≤ 8 ∧ W.v l = r := by
      rcases hq'.1.eq_or_lt with e|e
      · subst q; exact ⟨j,P.F.hj,P.F.hm,P.F.he.trans eq⟩
      exact ⟨q,e,hq'.2,eq⟩
    have hrl : r ∈ W.N l := he' ▸ W.v_in l h8
    by_cases h : k=l
    · rw [h,he']
    exact False.elim ((W.inN.mp hrl).not_ge (no_third W.ha W.hd W.hl W.hs
      (W.inN.mp ha) (W.inN.mp hr) (by omega) l (by omega) h))
  ext r
  rw [mem_singleton]
  exact ⟨fun hr => (hor r hr).trans (hor x hx).symm,fun e => e.symm ▸ hx⟩

lemma firstOut (r : Fin 6) (hr : r ∈ W.N 1) (hb : r ∉ W.suffix 4) : r = W.v 3 :=
  (P.outside hb).resolve_left (fun e => W.near hr (e.symm ▸ W.v_in 2 (by decide)))

lemma shiftCase : W.ReturnShiftCase8 4 := by
  by_cases h2 : W.v 2 ∈ W.N 0
  · by_cases h3 : W.v 3 ∈ W.N 1
    · have h0 : W.N 0 = {W.v 2} := by
        ext r
        rw [mem_singleton]
        exact ⟨fun hr => (P.outside (P.zeroOut hr)).resolve_right
          (fun e => W.near hr (e.symm ▸ h3)),fun e => e.symm ▸ h2⟩
      obtain ⟨f,hf,_⟩ := P.layers
      have he := hf 1 (by decide)
      obtain ⟨hn,hb⟩ := mem_inter.mp (show f 1 ∈ W.N 1 ∩ W.suffix 4 by simp [he])
      have h1 : W.N 1 = {W.v 3,f 1} := by
        ext r
        rw [mem_insert,mem_singleton]
        constructor
        · intro hr
          by_cases ho : r ∈ W.suffix 4
          · exact .inr (mem_singleton.mp (he ▸ (mem_inter.mpr ⟨hr,ho⟩ : r ∈ W.N 1 ∩ W.suffix 4)))
          exact .inl (P.firstOut r hr ho)
        rintro (rfl|rfl) <;> assumption
      obtain ⟨q,hq,_,hqi⟩ := P.future hb
      refine .inr (.inr ⟨_,_,_,q,h0,h1,fun e => P.out3 (e.symm ▸ hb),
        W.v_in 2 (by decide),P.out2,P.out3,hq,hqi,?_⟩)
      exact fun hm => (W.inN.mp hm).not_ge (no_third W.ha W.hd W.hl W.hs
        (W.inN.mp hn) (W.inN.mp hqi) (by omega) (q-2) (by omega) (by omega))
    exact .inl ⟨1,_,P.out3,W.v_in 3 (by decide),h3⟩
  exact .inl ⟨0,_,P.out2,W.v_in 2 (by decide),h2⟩

lemma recur {m : ℕ} (hm : m ≤ 4) (r : Fin 6) (_ : r ∈ W.N m) (hb : r ∈ W.suffix 4) :
    ∃ a, m < a ∧ r ∈ W.N a := by
  obtain ⟨a,ha,_,he⟩ := P.future hb
  exact ⟨a,by omega,he⟩

lemma firstHigh (r) (hr : r ∈ W.N 1) (ho : r ∉ W.suffix 4) : r ∈ W.N 3 := by
  rw [P.firstOut r hr ho]
  exact W.v_in 3 (by decide)

lemma avoid {t : Fin 6} (ht : W.N 4 = {t}) {L : ℕ} (hl : L=2 ∨ L=3)
    (ht' : t ∈ W.N (4+L)) {q k : ℕ} {r : Fin 6}
    (hq : 1 ≤ q) (hu : q ≤ 3) (hh : 4 ≤ q+L)
    (hr : W.N q ∩ W.suffix 4 = {r}) (hk : r ∈ W.N k) : k ≠ q+4 ∧ k ≠ q+5 := by
  have h (i : ℕ) (hi : i=4 ∨ i=5) (he : k=q+i) : False := by
    refine P.F.budgetFrame8 P.shiftCase ht ht' hl hi hq hu hh P.zeroRet
      (P.recur (by decide)) (P.recur (by decide)) ?_
    intro x hx
    by_cases hb : x ∈ W.suffix 4
    · have e : x=r := mem_singleton.mp (hr ▸ (mem_inter.mpr ⟨hx,hb⟩ : x ∈ W.N q ∩ W.suffix 4))
      rw [e,← he]
      exact .inl hk
    exact .inr ⟨hb,fun e => P.firstHigh x (e ▸ hx) hb⟩
  exact ⟨h 4 (.inl rfl),h 5 (.inr rfl)⟩

lemma diffTime {x y : Fin 6} {m n p q : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (hne : m ≠ n)
    (hx : W.N m ∩ W.suffix 4 = {x}) (hy : W.N n ∩ W.suffix 4 = {y})
    (hp : W.N p = {x}) (hq : W.N q = {y}) : p ≠ q := by
  rintro rfl
  have e : x=y := singleton_inj.mp (hp.symm.trans hq)
  subst y
  obtain ⟨ha,hb⟩ := mem_inter.mp (show x ∈ W.N m ∩ W.suffix 4 by simp [hx])
  obtain ⟨hc,_⟩ := mem_inter.mp (show x ∈ W.N n ∩ W.suffix 4 by simp [hy])
  exact hne (P.earlyEq hm hn hb ha hc)

set_option maxHeartbeats 1200000 in
lemma close : False := by
  obtain ⟨f,hf,_⟩ := P.layers
  have ha := hf 1 (by decide)
  have hb := hf 2 (by decide)
  have hc := hf 3 (by decide)
  have ht := hf 4 (by decide)
  have h4 : W.N 4 = {f 4} := by rwa [inter_eq_left.mpr P.within4] at ht
  have late (m : ℕ) (hm : m ∈ Icc 1 4) : ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ W.N k = {f m} := by
    obtain ⟨_,h⟩ := mem_inter.mp (show f m ∈ W.N m ∩ W.suffix 4 by simp [hf m hm])
    obtain ⟨k,hk,hu,hx⟩ := P.future h
    exact ⟨k,hk,hu,P.lateSingle hk hu hx⟩
  obtain ⟨a,ha1,ha2,ha3⟩ := late 1 (by decide)
  obtain ⟨b,hb1,hb2,hb3⟩ := late 2 (by decide)
  obtain ⟨c,hc1,hc2,hc3⟩ := late 3 (by decide)
  obtain ⟨d,hd1,hd2,hd3⟩ := late 4 (by decide)
  have hab := P.diffTime (by decide) (by decide) (by decide) ha hb ha3 hb3
  have hac := P.diffTime (by decide) (by decide) (by decide) ha hc ha3 hc3
  have had := P.diffTime (by decide) (by decide) (by decide) ha ht ha3 hd3
  have hbc := P.diffTime (by decide) (by decide) (by decide) hb hc hb3 hc3
  have hbd := P.diffTime (by decide) (by decide) (by decide) hb ht hb3 hd3
  have hcd := P.diffTime (by decide) (by decide) (by decide) hc ht hc3 hd3
  have h4d : f 4 ∈ W.N d := by simp [hd3]
  have hd5 : d ≠ 5 := by
    rintro rfl
    exact W.near (m:=4) (i:=f 4) (by simp [h4]) h4d
  have hd8 : d ≠ 8 := by
    rintro rfl
    refine P.F.cut P.shiftCase (fun r hr => (P.zeroRet r hr).symm) h4 h4d (by decide)
      (by decide) (le_refl 4) ?_
    rw [h4]
    exact singleton_subset_iff.mpr h4d
  have hor := P.F.orderFrame8 P.shiftCase P.zeroRet (P.recur (by decide))
    (P.recur (by decide)) h4 (P.within4 (by simp [h4])) hb hc
  rcases (show d=6 ∨ d=7 by omega) with rfl|rfl
  · have hbx := P.avoid h4 (.inl rfl) h4d (by decide) (by decide) (by decide) hb
      (show f 2 ∈ W.N b by simp [hb3])
    have hcx := P.avoid h4 (.inl rfl) h4d (by decide) (by decide) (by decide) hc
      (show f 3 ∈ W.N c by simp [hc3])
    have ec : c=5 := by omega
    have eb : b=8 := by omega
    subst c; subst b
    exact hor (.inl ⟨hc3,hd3,by simp [hb3]⟩)
  have hax := P.avoid h4 (.inr rfl) h4d (by decide) (by decide) (by decide) ha
    (show f 1 ∈ W.N a by simp [ha3])
  have hbx := P.avoid h4 (.inr rfl) h4d (by decide) (by decide) (by decide) hb
    (show f 2 ∈ W.N b by simp [hb3])
  have ea : a=8 := by omega
  have eb : b=5 := by omega
  have ec : c=6 := by omega
  subst a; subst b; subst c
  exact hor (.inr ⟨hb3,hc3,hd3,_,ha,by simp [ha3],P.firstHigh⟩)

end NLA.Statements.MF15.Eight.FourPlace8
