import MF15Proof.Suffix

/-! Control the two rows omitted by a four-row suffix. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma fourthGain {R ρ : ℝ} (h : W.Spectral R ρ)
    (hall : ∀ i ∈ W.N 2, ∃ q, 2 < q ∧ i ∈ W.N q)
    (hb : 89/100*R ≤ W.D 1)
    (hg : 89/100*ρ*R*W.X 1 + W.D 1*W.col8 2 (W.v 1) ≤ W.col8 3 (W.v 1)) :
    R^3/2*W.X 1 ≤ W.col8 4 (W.v 1) := by
  let v := W.v 1
  let b := W.A v v
  let z := R/4
  have hr := h.pos
  have hx := W.xp 1 (by decide)
  have hz : 0 ≤ z := by unfold z; positivity
  change 89/100*R ≤ b at hb
  have hb0 : 0 ≤ b := W.ha _ _
  have hb2 : 2*z ≤ b := by unfold z; linarith only [hb,hr]
  have hp := W.hs
  have hρ := hb.trans (h.diag v)
  have hy : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
  have hy0 := (mul_pos hp hx).le.trans hy
  change 89/100*ρ*R*W.X 1 + b*W.col8 2 v ≤ W.col8 3 v at hg
  have ht : (89/100)^2*R^2*W.X 1 + b*W.col8 2 v ≤ W.col8 3 v := by
    linarith only [hg,mul_le_mul_of_nonneg_right hρ (mul_pos hr hx).le]
  have ht0 := (by positivity : 0 ≤ (89/100:ℝ)^2*R^2*W.X 1).trans ((le_add_of_nonneg_right (mul_nonneg hb0 hy0)).trans ht)
  have he : (b-z)*(W.col8 3 v - b*W.col8 2 v) ≤ W.col8 4 v := by
    rcases le_total W.s z with hs|hs
    · have hh := single_le_sum (s:=univ) (f:=fun i => W.A v i*(W.A^3) i W.j)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
      rw [← Matrix.mul_apply,← pow_succ'] at hh
      have e3 : W.col8 3 v + W.s*W.col8 2 v = (W.A^3) v W.j := lev_pair W.hd hp 3 v W.j
      have e4 : W.col8 4 v + W.s*W.col8 3 v = (W.A^4) v W.j := lev_pair W.hd hp 4 v W.j
      change b * (W.A^3) v W.j ≤ (W.A^4) v W.j at hh
      linarith only [hh,e4,congrArg (fun t => b*t) e3,mul_le_mul_of_nonneg_right hs ht0,
        mul_nonneg hb0 (mul_nonneg hp.le hy0),
        mul_nonneg (show 0 ≤ b-z by linarith only [hb2,hz]) (mul_nonneg hb0 hy0)]
    let G := fun n i => W.col8 (n+2) i + z*W.col8 (n+1) i + z^2*W.col8 n i
    have step (n : ℕ) (i) : G (n+1) i = ∑ j, W.A i j*G n j := by
      unfold G col8
      simp_rw [mul_add,mul_left_comm (W.A i _) z,mul_left_comm (W.A i _) (z^2),
        sum_add_distrib,← mul_sum,← Matrix.mul_apply,← lev_next W.hd]
    have hn (i) : 0 ≤ G 1 i := by
      rw [step 0]
      exact sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (W.tripleNN h (m:=0) hall le_rfl hs j)
    have hh : b*G 1 v ≤ G 2 v := by
      rw [step 1]
      exact single_le_sum (f:=fun i => W.A v i*G 1 i)
        (fun i _ => mul_nonneg (W.ha _ _) (hn i)) (mem_univ v)
    change b*(W.col8 3 v+z*W.col8 2 v+z^2*W.col8 1 v) ≤
      W.col8 4 v+z*W.col8 3 v+z^2*W.col8 2 v at hh
    have hpos := (mul_le_mul_of_nonneg_right hs hx.le).trans hy
    rw [show W.col8 1 v = -W.X 1 by simp [X,col8,v]] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hpos (mul_nonneg hb0 hz),
      mul_le_mul_of_nonneg_right hb2 (mul_nonneg hz hy0),
      mul_le_mul_of_nonneg_right hb2 (mul_nonneg hb0 hy0),
      mul_nonneg (sq_nonneg z) hy0]
  have hl : 64/100*R ≤ b-z := by unfold z; linarith only [hb,hr]
  linarith only [he,mul_le_mul_of_nonneg_right hl (show 0 ≤ W.col8 3 v - b*W.col8 2 v by linarith only [ht,show (0:ℝ) ≤ (89/100:ℝ)^2*R^2*W.X 1 by positivity]),
    mul_le_mul_of_nonneg_left ht hr.le,mul_pos (pow_pos hr 3) hx]

def fullHit (t : Fin 6) (m : ℕ) (i : Fin 6) : Prop :=
  (2 ≤ m ∧ m ≤ 8 ∧ W.v m = i) ∨ (m=3 ∧ i=t)

lemma filled {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 3) (hd : t ≠ W.v 3)
    (i : Fin 6) (hi : i ∈ W.suffix 2) :
    (∀ m, i ∈ W.N m → W.fullHit t m i) ∧ ∃ p q, p < q ∧ W.fullHit t p i ∧ W.fullHit t q i := by
  classical
  let B := W.suffix 2
  let f := fun r => (Icc 2 8).filter (fun m => W.v m = r)
  let g := fun r => if r = t then insert 3 (f r) else f r
  have he (r) : (g r).card = (f r).card + (if r = t then 1 else 0) := by
    by_cases h : r = t
    · subst r; simp [g,card_insert_of_notMem (by simp [f,hd.symm] : 3 ∉ f t)]
    simp [g,h]
  have hmem (r m) : m ∈ g r ↔ W.fullHit t m r := by
    by_cases h : r = t
    · subst r; simp [g,f,fullHit,and_assoc,or_comm]
    simp [g,f,h,fullHit,and_assoc]
  have hneg (r m) (hmg : m ∈ g r) : r ∈ W.N m := by
    rcases (hmem r m).mp hmg with ⟨_,hm,rfl⟩|⟨rfl,rfl⟩
    · exact W.v_in _ hm
    exact hn
  have hle (r) : (g r).card ≤ 2 :=
    two_dips W.ha W.hd W.hl W.hs r W.j _ fun m hm => W.inN.mp (hneg r m hm)
  have hsum : ∑ r ∈ B, (g r).card = 8 := by
    have hf : 7 = ∑ r ∈ B, (f r).card := by
      have hh := card_eq_sum_card_fiberwise (s:=Icc 2 8) (f:=W.v) (t:=B)
        (fun m hm => mem_image_of_mem W.v hm)
      rw [Nat.card_Icc] at hh
      exact hh
    change t ∈ B at ht
    simp_rw [he,sum_add_distrib,← hf]
    simp [ht]
  have hi' : 1 < (g i).card := by
    change i ∈ B at hi
    have hh := sum_le_sum (s:=B.erase i) (fun r _ => hle r)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,show B.card = 4 from hc] at hh
    rw [← add_sum_erase _ _ hi] at hsum
    omega
  constructor
  · intro m hm
    rw [← hmem]
    by_contra hh
    have hu := two_dips W.ha W.hd W.hl W.hs i W.j (insert m (g i)) (by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact W.inN.mp hm
      exact W.inN.mp (hneg i k hk))
    rw [card_insert_of_notMem hh] at hu
    omega
  obtain ⟨p,q,hp,hq,hne⟩ := one_lt_card_iff.mp hi'
  rcases lt_or_gt_of_ne hne with e|e
  · exact ⟨p,q,e,(hmem i p).mp hp,(hmem i q).mp hq⟩
  exact ⟨q,p,e,(hmem i q).mp hq,(hmem i p).mp hp⟩

lemma thirdShape {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 3) (hd : t ≠ W.v 3)
    (i : Fin 6) (hi : i ∈ W.suffix 2) (h3 : i ∈ W.N 3) :
    (i = W.v 3 ∨ i = t) ∧ ∃ q, 3 < q ∧ i ∈ W.N q := by
  obtain ⟨h,p,q,hp,hp',hq⟩ := W.filled hc ht hn hd i hi
  constructor
  · exact (h 3 h3).imp (fun hh => hh.2.2.symm) And.right
  have hne : i ≠ W.v 2 := by
    intro e; exact W.near (W.v_in 2 (by decide)) (e ▸ h3)
  have hh : 3 ≤ p := by
    rcases hp' with ⟨h,_,e⟩|⟨h,_⟩
    · have : p ≠ 2 := by rintro rfl; exact hne e.symm
      omega
    omega
  rcases hq with ⟨_,hm,e⟩|⟨h,_⟩
  · exact ⟨q,by omega,e ▸ W.v_in q hm⟩
  omega

lemma noFourReturn {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (h4 : (W.N 4).card ≤ 1) {m d L : ℕ} (he : m+d=4) (_hl : d ≤ L)
    (hm : 4+L ≤ 8) (hp : 0 < L)
    (hb : L=d ∨ L=d+1 ∧ R/2 ≤ W.D m)
    (hu : (W.N m).card ≤ 1) (hg : R^d/2*W.X m ≤ W.col8 4 (W.v m))
    (hn : W.v 4 ∈ W.N (4+L)) : False := by
  let w := W.v 4
  let v := W.v m
  have hr := h.pos
  have hx := W.xp m (by omega)
  have hw := W.xp 4 (by decide)
  have hv : 0 < W.col8 4 v := (by positivity : 0 < R^d/2*W.X m).trans_le hg
  have hne : w ≠ v := by
    intro e
    have hh : W.col8 4 w < 0 := W.neg 4 (by decide)
    rw [e] at hh
    exact hh.not_ge hv.le
  have hbad : (W.A^L) w v*W.col8 4 v + (W.A^L) w w * (-W.X 4) < 0 := by
    rw [show -W.X 4 = W.col8 4 w from neg_neg _]
    have hh := pair_lower (fun r => (W.A^L) w r * W.col8 4 r) v w hne.symm (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hh => hr
        (card_le_one.mp h4 r (W.inN.mpr hh) w (W.v_in 4 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 4+1+L=4+L+1 by omega]
    exact W.inN.mp hn
  have ha : W.X 4 ≤ (W.A^d) w v*W.X m := by
    have hh := W.simpleSum (by omega) hu d w
    rw [he,neg_mul] at hh
    change -W.col8 4 w ≤ _
    exact neg_le.mp hh
  have hcost := hc w 4 (4+L) (by decide) (by omega) hm (W.v_in 4 (by decide)) hn
  rw [show 4+L-4=L by omega] at hcost
  have hpay : R^L * W.X 4 ≤ 4*((W.A^L) w v*W.col8 4 v) := by
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hr.le _)).trans ?_
    rcases hb with e|⟨e,hb⟩
    · rw [e]
      linarith only [mul_le_mul_of_nonneg_left hg (powers_nn W.ha d w v),
        mul_nonneg (powers_nn W.ha d w v) hv.le]
    have hk : (W.A^d) w v*(R/2) ≤ (W.A^L) w v := by
      rw [e,pow_succ,Matrix.mul_apply]
      exact (mul_le_mul_of_nonneg_left hb (powers_nn W.ha d w v)).trans
        (single_le_sum (f:=fun r => (W.A^d) w r * W.A r v)
          (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ v))
    rw [show R^L=R^d*R by rw [e,pow_succ]]
    linarith only [mul_le_mul hk hg (by positivity) (powers_nn W.ha L w v)]
  linarith only [hpay,hbad,mul_le_mul_of_nonneg_right hcost hw.le]

lemma secondGain {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.SquareLow R)
    (hb : 89/100*R ≤ W.D 1) (hg : 89/100*ρ*R*W.X 1 ≤ W.col8 3 (W.v 1))
    (h1 : (W.N 1).card ≤ 1) (h2 : (W.N 2).card ≤ 1) (h3 : (W.N 3).card ≤ 2)
    (hall : ∀ x ∈ W.N 3, ∃ q, 3 < q ∧ x ∈ W.N q) :
    R^2/2*W.X 2 ≤ W.col8 4 (W.v 2) := by
  let i := W.v 2
  let v := W.v 1
  have hr := h.pos
  have hx := W.xp 1 (by decide)
  have hy := W.xp 2 (by decide)
  have hρ := hb.trans (h.diag (W.v 1))
  have ht : (89/100)^2*R^2*W.X 1 ≤ W.col8 3 v := by
    linarith only [hg,mul_le_mul_of_nonneg_right hρ (mul_pos hr hx).le]
  have hv : v ∉ W.N 3 := fun hn => (W.inN.mp hn).not_ge ((by positivity :
    0 ≤ (89/100:ℝ)^2*R^2*W.X 1).trans ht)
  have hh : (∑ _x ∈ W.N 3, -(R^2/9*W.X 2)) ≤ ∑ x ∈ W.N 3, W.A i x*W.col8 3 x := by
    refine sum_le_sum fun x hmem => ?_
    obtain ⟨k,hk,hk'⟩ := hall x hmem
    have hd := W.simpleSum (by decide) h2 1 x
    rw [pow_one] at hd
    change -W.A x i*W.X 2 ≤ W.col8 3 x at hd
    linarith only [mul_le_mul_of_nonneg_left hd (W.ha i x),
      mul_le_mul_of_nonneg_right (square_edge W.ha x i x) hy.le,
      mul_le_mul_of_nonneg_right (hc x 3 k (by decide) hk hmem hk') hy.le]
  rw [sum_const,nsmul_eq_mul] at hh
  have h3' : ((W.N 3).card:ℝ) ≤ 2 := by exact_mod_cast h3
  have keep : W.A i v*W.col8 3 v + ∑ x ∈ W.N 3, W.A i x*W.col8 3 x ≤ W.col8 4 i := by
    rw [← sum_insert hv (f:=fun x => W.A i x*W.col8 3 x)]
    unfold col8
    rw [lev_next W.hd W.s (3+1),Matrix.mul_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hh =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun he => hh (mem_insert.mpr (.inr (W.inN.mpr he))))
  have he : W.X 2 ≤ W.A i v*W.X 1 := W.simple_drop (by decide : 1 < 8) h1
  change _ ≤ W.col8 4 i
  linarith only [keep,hh,mul_le_mul_of_nonneg_right h3' (by positivity : 0 ≤ R^2/9*W.X 2),
    mul_le_mul_of_nonneg_left ht (W.ha i v),mul_le_mul_of_nonneg_left he (sq_nonneg R),
    mul_pos (pow_pos hr 2) hy]

lemma thirdOnly {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hu : W.v 0 ∉ W.suffix 2) (hv : W.v 1 ∉ W.suffix 2)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    (W.N 3).card ≤ 1 := by
  obtain ⟨R,ρ,h,hc,hj,hl⟩ := W.twoWitness
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hmass := W.wideMass h le_rfl hq hm he hb hu hv
  have hd : 89/100*R ≤ W.D 1 := by
    linarith only [hmass,h.small,show W.D 0 ≤ ρ from h.diag _]
  have hd' : 89/100*R ≤ W.D 0 := by
    linarith only [hmass,h.small,show W.D 1 ≤ ρ from h.diag _]
  have hr := h.pos
  have hne := (W.different 0 (by decide)).symm
  have hout : (W.suffix 2)ᶜ = {W.v 0,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hne]; decide
  have outside (x) (hx : x ∉ W.suffix 2) : x = W.v 0 ∨ x = W.v 1 := by
    have hh := mem_compl.mpr hx
    rwa [hout,mem_insert,mem_singleton] at hh
  obtain ⟨h02,h13,hg⟩ := W.wideGain h hj hmass h0 h1
  have h03 := W.noZeroThird hq hm he hu hv h0 h1
  have hB (x) (hx : x ∈ W.N 3) : x ∈ W.suffix 2 := by
    by_contra hn
    rcases outside x hn with rfl|rfl
    · exact h03 hx
    exact h13 hx
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := exists_mem_ne hn (W.v 3)
  have fill := W.filled hb (hB t ht) ht ht'
  have third (x) (hx : x ∈ W.N 3) := W.thirdShape hb (hB t ht) ht ht' x (hB x hx) hx
  have h2 : (W.N 2).card ≤ 1 := by
    have hh (x) (hx : x ∈ W.N 2) : x = W.v 2 := by
      by_cases hi : x ∈ W.suffix 2
      · rcases (fill x hi).1 2 hx with ⟨_,_,e⟩|⟨e,_⟩
        · exact e.symm
        omega
      rcases outside x hi with rfl|rfl
      · exact False.elim (h02 hx)
      exact False.elim (W.near (W.v_in 1 (by decide)) hx)
    exact card_le_one.mpr fun x hx y hy => (hh x hx).trans (hh y hy).symm
  have hall (x) (hx : x ∈ W.N 2) : ∃ r, 2 < r ∧ x ∈ W.N r := by
    have hh := card_le_one.mp h2 x hx _ (W.v_in 2 (by decide))
    rw [hh,← he]
    exact ⟨q,hq,W.v_in q hm⟩
  have hv4 := W.fourthGain h hall hd (W.wideGainDetails h hj hmass h0 h1).2.2
  have hu4 : W.v 0 ∉ W.N 4 := by
    intro hh
    have ha : W.D 0 < R/4 := W.tripleFuture h (m:=0) hall (k:=1) (by decide) hh h02
      (W.near (W.v_in 0 (by decide)))
    linarith only [ha,hd',hr]
  have h4 : (W.N 4).card ≤ 1 := by
    have hh (x) (hx : x ∈ W.N 4) : x = W.v 4 := by
      by_cases hi : x ∈ W.suffix 2
      · rcases (fill x hi).1 4 hx with ⟨_,_,e⟩|⟨e,_⟩
        · exact e.symm
        omega
      rcases outside x hi with rfl|rfl
      · exact False.elim (hu4 hx)
      have hp := W.xp 1 (by decide)
      exact False.elim ((W.inN.mp hx).not_ge ((by positivity : 0 ≤ R^3/2*W.X 1).trans hv4))
    exact card_le_one.mpr fun x hx y hy => (hh x hx).trans (hh y hy).symm
  have h3 : (W.N 3).card ≤ 2 := by
    rw [← card_pair ht'.symm]
    exact card_le_card fun x hx => by rw [mem_insert,mem_singleton]; exact (third x hx).1
  have hi4 := W.secondGain h hl hd hg h1 h2 h3 (fun x hx => (third x hx).2)
  have h42 : W.v 4 ≠ W.v 2 := by
    intro e
    have hh := W.neg 4 (by decide)
    rw [e] at hh
    have hp := W.xp 2 (by decide)
    exact hh.not_ge ((by positivity : 0 ≤ R^2/2*W.X 2).trans hi4)
  have h43 : W.v 4 ∉ W.N 3 := fun hx => W.near hx (W.v_in 4 (by decide))
  have after (r) (hr : W.fullHit t r (W.v 4)) : 4 ≤ r ∧ r ≤ 8 ∧ W.v r = W.v 4 := by
    rcases hr with ⟨ha,hb',e⟩|⟨_,e⟩
    · have hn2 : r ≠ 2 := by rintro rfl; exact h42 e.symm
      have hn3 : r ≠ 3 := by rintro rfl; exact h43 (e ▸ W.v_in 3 (by decide))
      exact ⟨by omega,hb',e⟩
    rw [e] at h43
    exact False.elim (h43 ht)
  obtain ⟨k,r,hkr,hk,hr'⟩ := (fill (W.v 4)
    (mem_image_of_mem W.v (show 4 ∈ Icc 2 8 by decide))).2
  obtain ⟨hk,-⟩ := after _ hk
  obtain ⟨-,hr',er⟩ := after _ hr'
  have hh : W.v 4 ∈ W.N r := er ▸ W.v_in r hr'
  have h5 : r ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) hh
  rcases (show r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl
  · exact W.noFourReturn h hc h4 (m:=2) (d:=2) (L:=2) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h2 hi4 hh
  · exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=3) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h1 hv4 hh
  exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=4) rfl (by decide) (by decide)
    (by decide) (.inr ⟨rfl,by linarith only [hd,hr]⟩) h1 hv4 hh

lemma entryCredit (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    (W.D 0*W.D 1 + W.D 1^2 - (W.A^2) (W.v 1) (W.v 1))*W.X 1 ≤ W.col8 3 (W.v 1) := by
  let u := W.v 0
  let v := W.v 1
  let B := (univ.erase v).erase u
  have nd : u ≠ v := (W.different 0 (by decide)).symm
  have hx := W.xp 1 (by decide)
  have he : W.A v v * W.X 1 ≤ W.s * W.A v u * W.X 0 := by
    have hh := W.only_lower (W.v_in 0 (by decide)) h0 nd.symm
    change W.A v v * W.col8 0 v + W.A v u * W.col8 0 u ≤ W.col8 1 v at hh
    have hp : W.col8 1 v + W.s*W.col8 0 v = W.A v W.j := by
      simpa only [pow_one,col8,Nat.zero_add] using lev_pair W.hd W.hs 1 v W.j
    change 0 < -W.col8 1 v at hx
    change W.A v v * (-W.col8 1 v) ≤ W.s*W.A v u*(-W.col8 0 u)
    linarith only [mul_le_mul_of_nonneg_left hh W.hs.le,mul_pos W.hs hx,
      mul_le_mul_of_nonneg_left (show -W.col8 1 v ≤ W.s * W.col8 0 v by
        linarith only [hp,W.ha v W.j]) (W.ha v v)]
  have hg : (W.A u u*W.A v v - W.A u v*W.A v u)*W.X 1 ≤ W.A v u*W.col8 2 u := by
    have hh : W.A u u * W.col8 1 u + W.A u v * (-W.X 1) ≤ W.col8 2 u := by
      rw [show -W.X 1 = W.col8 1 v from neg_neg _]
      exact W.only_lower (W.v_in 1 (by decide)) h1 nd
    have hy : W.s*W.X 0 ≤ W.col8 1 u := W.after_dip 0
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha v u),
      mul_le_mul_of_nonneg_left hy (mul_nonneg (W.ha v u) (W.ha u u)),
      mul_le_mul_of_nonneg_left he (W.ha u u)]
  have hi (i) : -W.A i v * W.X 1 ≤ W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    exact hh
  have hh := sum_le_sum (s:=B) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (W.ha v i))
  have hb : -side9 W.A B v * W.X 1 ≤ ∑ i ∈ B, W.A v i * W.col8 2 i := by
    refine le_trans (le_of_eq ?_) hh
    unfold side9
    rw [neg_mul,sum_mul,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hv : W.col8 3 v = W.A v v*W.col8 2 v +
      (W.A v u*W.col8 2 u + ∑ i ∈ B, W.A v i*W.col8 2 i) := by
    have e : W.col8 3 v = ∑ i, W.A v i*W.col8 2 i := by
      unfold col8
      rw [← Matrix.mul_apply,← lev_next W.hd]
    rw [e,← add_sum_erase _ _ (mem_univ v),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨nd,mem_univ _⟩)]
  have he := (pairtrace9 W.ha u v nd (B:=B) rfl).2.1
  have hy : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
  change (W.A u u*W.A v v+W.A v v^2-(W.A^2) v v)*W.X 1 ≤ W.col8 3 v
  linarith only [hv,hb,hg,congrArg (fun x => x * W.X 1) he,
    mul_nonneg (W.ha v v) ((mul_pos W.hs hx).le.trans hy)]

lemma retainedTrace {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1)
    (hu : W.v 2 ≠ W.v 0) :
    R^2/2 + side9 W.A ((univ.erase (W.v 1)).erase (W.v 2)) (W.v 2) ≤
      W.D 0*W.D 1 + W.D 1^2 - (W.A^2) (W.v 1) (W.v 1) := by
  let u := W.v 0
  let v := W.v 1
  let i := W.v 2
  let B := (univ.erase v).erase i
  have nd : i ≠ v := W.different 1 (by decide)
  have hm : u ∈ B := mem_erase.mpr ⟨hu.symm,mem_erase.mpr
    ⟨(W.different 0 (by decide)).symm,mem_univ _⟩⟩
  have hb : W.A u u^2 ≤ inside9 W.A B := by
    rw [sq]
    exact (single_le_sum (f:=fun j => W.A u j*W.A j u)
      (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) hm).trans
      (single_le_sum (f:=fun j => side9 W.A B j) (fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (W.ha _ _) (W.ha _ _)) hm)
  obtain ⟨-,he,hs,-⟩ := pairtrace9 W.ha i v nd (B:=B) rfl
  change R^2/2 + side9 W.A B i ≤ W.A u u*W.A v v + W.A v v^2 - (W.A^2) v v
  change 1-36/100*R ≤ W.A u u + W.A v v at ht
  have hsq := pow_le_pow_left₀ (by linarith only [h.small,h.rho,h.pos] : (0:ℝ) ≤ 1-36/100*R) ht 2
  have hp : 0 ≤ 1-ρ-5/4*R := by linarith only [h.small]
  have hρ : 89/100*R ≤ ρ := by linarith only [ht,h.small,h.diag u,h.diag v]
  unfold SquareBound at hj
  linarith only [he,hs,hj,hsq,hb,sq_nonneg (W.A i i),
    mul_nonneg hp (by linarith only [h.rho] : 0 ≤ ρ),
    mul_nonneg hp h.pos.le,mul_le_mul_of_nonneg_right hρ h.pos.le,sq_nonneg R]

lemma retainedGain {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) (h2 : (W.N 2).card ≤ 1) :
    R^2/2*W.X 2 ≤ W.col8 4 (W.v 2) := by
  let i := W.v 2
  let v := W.v 1
  let B := (univ.erase v).erase i
  have hu : W.v 2 ≠ W.v 0 := by
    intro e
    exact (W.wideGain h hj ht h0 h1).1 (e ▸ W.v_in 2 (by decide))
  have nd : i ≠ v := W.different 1 (by decide)
  have hh := sum_le_sum (s:=B) (fun r _ => mul_le_mul_of_nonneg_left
    (W.simpleSum (by decide) h2 1 r) (W.ha i r))
  rw [pow_one] at hh
  have hb : -side9 W.A B i * W.X 2 ≤ ∑ r ∈ B, W.A i r * W.col8 3 r := by
    refine le_trans (le_of_eq ?_) hh
    unfold side9
    rw [neg_mul,sum_mul,← sum_neg_distrib]
    exact sum_congr rfl fun r _ => by unfold i; ring
  have hv : W.col8 4 i = W.A i v*W.col8 3 v +
      (W.A i i*W.col8 3 i + ∑ r ∈ B, W.A i r*W.col8 3 r) := by
    have e : W.col8 4 i = ∑ r, W.A i r*W.col8 3 r := by
      unfold col8
      rw [← Matrix.mul_apply,← lev_next W.hd]
    rw [e,← add_sum_erase _ _ (mem_univ v),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨nd,mem_univ _⟩)]
  have hc : (R^2/2 + side9 W.A B i)*W.X 1 ≤ W.col8 3 v :=
    (mul_le_mul_of_nonneg_right (W.retainedTrace h hj ht hu) (W.xp 1 (by decide)).le).trans
      (W.entryCredit h0 h1)
  have hp : 0 ≤ side9 W.A B i := sum_nonneg fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have he : W.X 2 ≤ W.A i v*W.X 1 := W.simple_drop (by decide : 1 < 8) h1
  have hy : W.s*W.X 2 ≤ W.col8 3 i := W.after_dip 2
  change _ ≤ W.col8 4 i
  linarith only [hv,hb,mul_le_mul_of_nonneg_left hc (W.ha i v),
    mul_nonneg (W.ha i i) ((mul_pos W.hs (W.xp 2 (by decide))).le.trans hy),
    mul_le_mul_of_nonneg_left he (show 0 ≤ R^2/2+side9 W.A B i by positivity)]

lemma hitPair {i : Fin 6} (hi : 1 < W.hits i) :
    ∃ p r, 2 ≤ p ∧ p < r ∧ r ≤ 8 ∧ W.v p = i ∧ W.v r = i := by
  obtain ⟨p,r,hp,hr,hne⟩ := one_lt_card_iff.mp hi
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hr,er⟩ := mem_filter.mp hr
  obtain ⟨hp,hp'⟩ := mem_Icc.mp hp
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  rcases lt_or_gt_of_ne hne with e|e
  · exact ⟨p,r,hp,e,hr',ep,er⟩
  exact ⟨r,p,hr,e,hp',er,ep⟩

lemma noWideStart {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hu : W.v 0 ∉ W.suffix 2) (hv : W.v 1 ∉ W.suffix 2)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    False := by
  obtain ⟨R,ρ,h,hc,hj,hl⟩ := W.twoWitness
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hmass := W.wideMass h le_rfl hq hm he hb hu hv
  have hd : 89/100*R ≤ W.D 1 := by
    linarith only [hmass,h.small,show W.D 0 ≤ ρ from h.diag _]
  have hd' : 89/100*R ≤ W.D 0 := by
    linarith only [hmass,h.small,show W.D 1 ≤ ρ from h.diag _]
  have hr := h.pos
  have hne := (W.different 0 (by decide)).symm
  have hout : (W.suffix 2)ᶜ = {W.v 0,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hne]; decide
  have outside (x) (hx : x ∉ W.suffix 2) : x = W.v 0 ∨ x = W.v 1 := by
    have hh := mem_compl.mpr hx
    rwa [hout,mem_insert,mem_singleton] at hh
  obtain ⟨h02,h13,hg⟩ := W.wideGain h hj hmass h0 h1

  have h3 := W.thirdOnly hq hm he hu hv h0 h1
  have hsingle : ¬ 1 < W.hits (W.v 3) := by
    intro hh
    obtain ⟨p,r,hp,hpr,hr',ep,er⟩ := W.hitPair hh
    have hne : p ≠ 2 := by rintro rfl; exact W.different 2 (by decide) ep.symm
    exact h3.not_gt (W.wideThird h hj hc hmass h0 h1 (q:=r) (by omega) hr' (er ▸ W.v_in r hr'))
  have twice (x) (hx : x ∈ W.suffix 2) (hn : x ≠ W.v 3) : 1 < W.hits x := by
    obtain ⟨-,w,_,hw⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
    have e : W.v 3 = w := by
      by_contra he
      exact hsingle (hw _ (mem_erase.mpr ⟨he,mem_image_of_mem W.v
        (show 3 ∈ Icc 2 8 by decide)⟩))
    exact hw x (mem_erase.mpr ⟨fun he => hn (he.trans e.symm),hx⟩)
  have single (m) {x} (hx : x ∈ W.N m) (hi : x ∈ W.suffix 2) (hn : x ≠ W.v 3) : x = W.v m := by
    obtain ⟨p,r,hp,hpr,hr',ep,er⟩ := W.hitPair (twice x hi hn)
    by_contra hh
    have hip : x ∈ W.N p := ep ▸ W.v_in p (by omega)
    have hir : x ∈ W.N r := er ▸ W.v_in r hr'
    exact (W.inN.mp hx).not_ge (no_third W.ha W.hd W.hl W.hs (W.inN.mp hip)
      (W.inN.mp hir) hpr.ne m (by rintro rfl; exact hh ep.symm) (by rintro rfl; exact hh er.symm))
  have h2 : (W.N 2).card ≤ 1 := by
    have hh (x) (hx : x ∈ W.N 2) : x = W.v 2 := by
      by_cases hi : x ∈ W.suffix 2
      · exact single 2 hx hi (fun e => W.near hx (e.symm ▸ W.v_in 3 (by decide)))
      rcases outside x hi with rfl|rfl
      · exact False.elim (h02 hx)
      exact False.elim (W.near (W.v_in 1 (by decide)) hx)
    exact card_le_one.mpr fun x hx y hy => (hh x hx).trans (hh y hy).symm
  have hall (x) (hx : x ∈ W.N 2) : ∃ r, 2 < r ∧ x ∈ W.N r := by
    have hh := card_le_one.mp h2 x hx _ (W.v_in 2 (by decide))
    rw [hh,← he]
    exact ⟨q,hq,W.v_in q hm⟩
  have hv4 := W.fourthGain h hall hd (W.wideGainDetails h hj hmass h0 h1).2.2
  have hu4 : W.v 0 ∉ W.N 4 := by
    intro hh
    have ha : W.D 0 < R/4 := W.tripleFuture h (m:=0) hall (k:=1) (by decide) hh h02
      (W.near (W.v_in 0 (by decide)))
    linarith only [ha,hd',hr]
  have h4 : (W.N 4).card ≤ 1 := by
    have hh (x) (hx : x ∈ W.N 4) : x = W.v 4 := by
      by_cases hi : x ∈ W.suffix 2
      · exact single 4 hx hi (fun e => W.near (W.v_in 3 (by decide)) (e ▸ hx))
      rcases outside x hi with rfl|rfl
      · exact False.elim (hu4 hx)
      have hp := W.xp 1 (by decide)
      exact False.elim ((W.inN.mp hx).not_ge ((by positivity : 0 ≤ R^3/2*W.X 1).trans hv4))
    exact card_le_one.mpr fun x hx y hy => (hh x hx).trans (hh y hy).symm
  have hi4 := W.retainedGain h hj hmass h0 h1 h2
  have h42 : W.v 4 ≠ W.v 2 := by
    intro e
    have hh := W.neg 4 (by decide)
    rw [e] at hh
    have hp := W.xp 2 (by decide)
    exact hh.not_ge ((by positivity : 0 ≤ R^2/2*W.X 2).trans hi4)
  have h43 : W.v 4 ∉ W.N 3 := fun hx => W.near hx (W.v_in 4 (by decide))
  obtain ⟨k,r,hk,hkr,hr',ek,er⟩ := W.hitPair (twice (W.v 4)
    (mem_image_of_mem W.v (show 4 ∈ Icc 2 8 by decide)) (W.different 3 (by decide)))
  have hne2 : k ≠ 2 := by rintro rfl; exact h42 ek.symm
  have hne3 : k ≠ 3 := by rintro rfl; exact h43 (ek ▸ W.v_in 3 (by decide))
  have hh : W.v 4 ∈ W.N r := er ▸ W.v_in r hr'
  have h5 : r ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) hh
  rcases (show r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl
  · exact W.noFourReturn h hc h4 (m:=2) (d:=2) (L:=2) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h2 hi4 hh
  · exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=3) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h1 hv4 hh
  exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=4) rfl (by decide) (by decide)
    (by decide) (.inr ⟨rfl,by linarith only [hd,hr]⟩) h1 hv4 hh

end NLA.Statements.MF15.Eight
