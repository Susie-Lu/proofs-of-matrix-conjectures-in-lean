import MF15Proof.HighShifts

/-! Count early visits inside the suffix and retain the terms from the two outside rows. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def earlyHit (t : Fin 6) (m : ℕ) (i : Fin 6) : Prop :=
  (2 ≤ m ∧ m ≤ 8 ∧ W.v m = i) ∨ (m=0 ∧ i=t)

lemma earlyFill {t : Fin 6} (hc : (W.suffix 2).card = 4)
    (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 0)
    (i : Fin 6) (hi : i ∈ W.suffix 2) :
    (∀ m, i ∈ W.N m → W.earlyHit t m i) ∧ ∃ p q, p < q ∧ W.earlyHit t p i ∧ W.earlyHit t q i := by
  classical
  let B := W.suffix 2
  let f := fun r => (Icc 2 8).filter (fun m => W.v m = r)
  let g := fun r => if r = t then insert 0 (f r) else f r
  have he (r) : (g r).card = (f r).card + (if r = t then 1 else 0) := by
    by_cases h : r = t
    · subst r; simp [g,card_insert_of_notMem (by simp [f] : 0 ∉ f t)]
    simp [g,h]
  have hmem (r m) : m ∈ g r ↔ W.earlyHit t m r := by
    by_cases h : r = t
    · subst r; simp [g,f,earlyHit,and_assoc,or_comm]
    simp [g,f,h,earlyHit,and_assoc]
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

lemma earlyMeet {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) :
    ∃ t ∈ W.N 0, t ∈ W.suffix 2 := by
  by_contra! h0
  obtain ⟨R,ρ,h,-⟩ := W.twoWitness
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hu := h0 _ (W.v_in 0 (by decide))
  have hv := hd _ (W.v_in 1 (by decide))
  have hout : (W.suffix 2)ᶜ = {W.v 0,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair (W.different 0 (by decide)).symm]; decide
  have outside (y) (hy : y ∉ W.suffix 2) : y = W.v 0 ∨ y = W.v 1 := by
    have hh := mem_compl.mpr hy
    rwa [hout,mem_insert,mem_singleton] at hh
  have u (y) (hy : y ∈ W.N 0) : y = W.v 0 :=
    (outside y (h0 y hy)).resolve_right fun e => W.near hy (e.symm ▸ W.v_in 1 (by decide))
  have v (y) (hy : y ∈ W.N 1) : y = W.v 1 :=
    (outside y (hd y hy)).resolve_left fun e => W.near (W.v_in 0 (by decide)) (e ▸ hy)
  exact W.noWideStart hq hm he hu hv
    (card_le_one.mpr fun i hi j hj => (u i hi).trans (u j hj).symm)
    (card_le_one.mpr fun i hi j hj => (v i hi).trans (v j hj).symm)

lemma highShape {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hw : W.AllShiftCost R) (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q)
    (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) :
    W.v 3 ∈ W.N 0 ∧ (W.N 3).card ≤ 1 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨t,ht,ht'⟩ := W.earlyMeet hq hm he hd
  have hf := W.earlyFill hb ht' ht
  have htwo : 1 < (W.N 2).card := by
    by_contra! hu
    obtain ⟨y,hy,hy'⟩ := W.firstInside h hw hs hq hm he hu
    exact hd y hy hy'
  obtain ⟨x,hx,hxi⟩ := exists_mem_ne htwo (W.v 2)
  have hB (m) (hm : 2 ≤ m) (y) (hy : y ∈ W.N m) (hy' : y ∈ W.suffix 2) : y = W.v m := by
    rcases (hf y hy').1 m hy with ⟨_,_,e⟩|⟨e,_⟩
    · exact e.symm
    omega
  have ho : x ∉ W.suffix 2 := fun hh => hxi (hB 2 le_rfl x hx hh)
  have hv := hd _ (W.v_in 1 (by decide))
  have hxv : x ≠ W.v 1 := fun e => W.near (W.v_in 1 (by decide)) (e ▸ hx)
  have hout : (W.suffix 2)ᶜ = {x,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr ho)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hxv]; decide
  have outside (y) (hy : y ∉ W.suffix 2) : y = x ∨ y = W.v 1 := by
    have hh := mem_compl.mpr hy
    rwa [hout,mem_insert,mem_singleton] at hh
  have v (y) (hy : y ∈ W.N 1) : y = W.v 1 :=
    (outside y (hd y hy)).resolve_left fun e => W.near hy (e.symm ▸ hx)
  have h1 : (W.N 1).card ≤ 1 := card_le_one.mpr fun i hi j hj => (v i hi).trans (v j hj).symm
  have h2 : W.N 2 ⊆ {x,W.v 2} := by
    intro y hy
    rw [mem_insert,mem_singleton]
    by_cases hi : y ∈ W.suffix 2
    · exact Or.inr (hB 2 le_rfl y hy hi)
    exact Or.inl ((outside y hi).resolve_right fun e => W.near (W.v_in 1 (by decide)) (e ▸ hy))
  have hr := h.pos
  have ht2 : 1-36/100*R ≤ W.A x x + W.D 1 := by
    have hu := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
    rw [hout,sum_pair hxv,W.tr] at hu
    have hl : (∑ m ∈ Icc 2 8, W.D m) ≤ 36/100*R := by
      by_contra! hn
      linarith only [h.thin 2 q le_rfl hq hm he,sq_nonneg R,
        pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hn.le 2]
    unfold D
    linarith only [hu,(W.suffix_cost 2).trans hl]
  have hg := W.highThirdGain h hs hxv hxi ht2 h1 h2
    (W.shiftSquare h hs le_rfl hq (W.v_in 2 (by decide)) (he ▸ W.v_in q hm))
  have h3 : (W.N 3).card ≤ 1 := by
    have hu (y) (hy : y ∈ W.N 3) : y = W.v 3 := by
      by_cases hi : y ∈ W.suffix 2
      · exact hB 3 (by decide) y hy hi
      rcases outside y hi with rfl|rfl
      · exact False.elim (W.near hx hy)
      have hp := W.xp 1 (by decide)
      exact False.elim ((W.inN.mp hy).not_ge ((by positivity : 0 ≤ 3/5*R^2*W.X 1).trans hg))
    exact card_le_one.mpr fun i hi j hj => (hu i hi).trans (hu j hj).symm
  refine ⟨?_,h3⟩
  by_contra hn
  obtain ⟨-,p,r,hpr,hp,hr'⟩ := hf (W.v 3) (mem_image_of_mem W.v (show 3 ∈ Icc 2 8 by decide))
  have last (m) (hh : W.earlyHit t m (W.v 3)) : 3 ≤ m ∧ m ≤ 8 ∧ W.v m = W.v 3 := by
    rcases hh with ⟨ha,hb',e⟩|⟨_,e⟩
    · have : m ≠ 2 := by rintro rfl; exact W.different 2 (by decide) e.symm
      exact ⟨by omega,hb',e⟩
    exact False.elim (hn (e.symm ▸ ht))
  obtain ⟨hp',-⟩ := last _ hp
  obtain ⟨-,hr',er⟩ := last _ hr'
  exact h3.not_gt (W.repeatThird h hc (W.highOutside h le_rfl hq hm he hb hv) hg h1
    (q:=r) (by omega) hr' (er ▸ W.v_in _ hr'))

lemma protectEntry {R ρ : ℝ} (h : W.Spectral R ρ)
    {x e : Fin 6} (hx : x ≠ W.v 1) (he : e ≠ W.v 1) (hxe : x ≠ e)
    (ht : 1-36/100*R ≤ W.A x x + W.D 1)
    (h0 : W.N 0 ⊆ {x,e}) (h1 : (W.N 1).card ≤ 1) (hx2 : x ∈ W.N 2)
    (i : Fin 6) (hi : i ∈ W.N 2) :
    W.s*W.A i e ≤ W.A i (W.v 1)*W.A (W.v 1) e := by
  let v := W.v 1
  let a := W.A x x
  let b := W.A v v
  have hr := h.pos
  change 1-36/100*R ≤ a+b at ht
  have ha : 0 < a := by linarith only [ht,h.small,hr,show b ≤ ρ from h.diag v]
  have hd : W.A x v*W.A v x ≤ a*b := by
    have hl : 0 ≤ a+b-ρ := by linarith only [ht,h.small,hr]
    have hh : ρ*(a+b-ρ) ≤ a*b-W.A x v*W.A v x := W.two_sum h hx
    linarith only [hh,mul_nonneg (show 0 ≤ ρ by linarith only [h.rho]) hl]
  have hs := W.hs
  have hp := W.xp 1 (by decide)
  have pair (u) : -(W.s*W.col8 0 u) ≤ W.col8 1 u := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 u W.j,powers_nn W.ha 1 u W.j]
  have bound (u) (hu : u ∈ W.N 2) (r : Fin 6) (hrv : r ≠ v) :
      W.A u r*W.col8 1 r ≤ W.A u v*W.X 1 := by
    have hh := pair_lower (fun z => W.A u z*W.col8 1 z) r v hrv (by
      intro z _ hn
      exact mul_nonneg (W.ha _ _) (le_of_not_gt fun hz =>
        hn (card_le_one.mp h1 z (W.inN.mpr hz) v (W.v_in 1 (by decide)))))
    change W.A u r*W.col8 1 r ≤ W.A u v*(-W.col8 1 v)
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    linarith only [hh,W.inN.mp hu]
  have huv : b*W.col8 0 v + W.A v x*W.col8 0 x + W.A v e*W.col8 0 e ≤ W.col8 1 v := by
    let B : Finset (Fin 6) := {v,x,e}
    have hh : (∑ r ∈ B, W.A v r*W.col8 0 r) ≤ ∑ r, W.A v r*W.col8 0 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (h0 (W.inN.mpr h')))
    have hv : v ≠ e := he.symm
    have hvx : v ≠ x := hx.symm
    simp only [B,sum_insert,mem_insert,mem_singleton,hv,hvx,hxe,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    rw [add_assoc]
    exact hh
  have he1 : W.s*W.X 1 ≤ W.A v e*W.col8 1 e := by
    apply le_of_mul_le_mul_left _ ha
    have hv : W.X 1 ≤ W.s*W.col8 0 v := by
      change -W.col8 1 v ≤ _
      linarith only [pair v]
    have hxx : a*W.col8 1 x ≤ W.A x v*W.X 1 := bound x hx2 x hx
    rw [show W.col8 1 v = -W.X 1 by simp [X,v,col8]] at huv
    have hb : 0 ≤ b := W.ha _ _
    linarith only [mul_le_mul_of_nonneg_left huv (mul_pos ha hs).le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg ha.le hb),
      mul_le_mul_of_nonneg_left (pair x) (mul_nonneg ha.le (W.ha v x)),
      mul_le_mul_of_nonneg_left (pair e) (mul_nonneg ha.le (W.ha v e)),
      mul_le_mul_of_nonneg_left hxx (W.ha v x),mul_le_mul_of_nonneg_right hd hp.le]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left he1 (W.ha i e),
    mul_le_mul_of_nonneg_left (bound i hi e he) (W.ha v e)]

lemma keepThirdGain {R ρ : ℝ} (h : W.Spectral R ρ)
    (hs : 4/5*R ≤ W.s) {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2)
    (ht : 1-36/100*R ≤ W.A x x + W.D 1)
    (h1 : (W.N 1).card ≤ 1) (h2 : W.N 2 ⊆ {x,W.v 2})
    {e : Fin 6} (he : e ≠ W.v 1) (hex : e ≠ x) (hei : e ≠ W.v 2)
    (hc : 9*(W.A^2) (W.v 2) (W.v 2) ≤ R^2) :
    3/5*R^2*W.X 1 + W.A (W.v 1) e*W.col8 2 e ≤ W.col8 3 (W.v 1) := by
  let v := W.v 1
  let i := W.v 2
  let a := W.A x x
  let b := W.A v v
  let d := 89/100*R
  have hr := h.pos
  have ha : 0 ≤ a := W.ha x x
  have hb : d ≤ b := by
    change 1-36/100*R ≤ a+b at ht
    unfold d
    linarith only [ht,h.small,show a ≤ ρ from h.diag x]
  have hd : d ≤ a+b-ρ := by
    change 1-36/100*R ≤ a+b at ht
    unfold d; linarith only [ht,h.small]
  have det : a*d ≤ a*b-W.A x v*W.A v x := by
    have hd0 : 0 ≤ d := by unfold d; positivity
    exact (mul_le_mul (h.diag x) hd hd0 (by linarith only [h.rho])).trans (W.two_sum h hx)
  have hp := W.hs
  have hy := W.xp 1 (by decide)
  have low : -W.A x v*W.s*W.X 1 ≤ (a+W.s)*W.col8 2 x := by
    have hh := W.only_lower (W.v_in 1 (by decide)) h1 hx
    have hpair := lev_pair W.hd hp 2 x W.j
    change a*W.col8 1 x + W.A x v*W.col8 1 v ≤ W.col8 2 x at hh
    change W.col8 2 x + W.s*W.col8 1 x = _ at hpair
    change -W.A x v*W.s*(-W.col8 1 v) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,congrArg (fun z => a*z) hpair,
      mul_nonneg ha (powers_nn W.ha 2 x W.j)]
  have gain : d*W.s*W.X 1 ≤ b*W.col8 2 v + W.A v x*W.col8 2 x := by
    have hv : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hp)
    linarith only [mul_le_mul_of_nonneg_left low (W.ha v x),
      mul_le_mul_of_nonneg_right det (mul_pos hp hy).le,
      mul_le_mul_of_nonneg_right hb (mul_pos (pow_pos hp 2) hy).le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg (add_nonneg ha hp.le) (W.ha v v))]
  have loss : -(R^2/9*W.X 1) ≤ W.A v i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i v*W.X 1 ≤ W.col8 2 i at hh
    change 9*(W.A^2) i i ≤ R^2 at hc
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha v i),
      mul_le_mul_of_nonneg_right (square_edge W.ha i v i) hy.le,
      mul_le_mul_of_nonneg_right hc hy.le]
  have keep : b*W.col8 2 v + W.A v x*W.col8 2 x + W.A v i*W.col8 2 i + W.A v e*W.col8 2 e ≤ W.col8 3 v := by
    let B : Finset (Fin 6) := {v,x,i,e}
    have hh : (∑ r ∈ B, W.A v r*W.col8 2 r) ≤ ∑ r, W.A v r*W.col8 2 r := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn => ?_
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hn ?_)
      exact mem_insert.mpr (.inr (by
        have hh := h2 (W.inN.mpr h')
        simp only [mem_insert,mem_singleton] at hh ⊢
        exact hh.imp_right Or.inl))
    have hv : v ≠ i := (W.different 1 (by decide)).symm
    have hvx : v ≠ x := hx.symm
    have hxi : x ≠ i := hi
    have hve : v ≠ e := he.symm
    have hie : i ≠ e := hei.symm
    have hxe := hex.symm
    simp only [hve,hie,hxe,B,sum_insert,mem_insert,mem_singleton,hv,hvx,hxi,or_self,not_false_eq_true,
      sum_singleton] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    simp only [add_assoc]
    exact hh
  unfold d at gain
  linarith only [gain,loss,keep,mul_le_mul_of_nonneg_right hs (mul_pos hr hy).le,
    mul_pos (pow_pos hr 2) hy]

lemma fourthTransfer {R : ℝ} {i : Fin 6} (hne : W.v 3 ≠ W.v 1)
    (h3 : (W.N 3).card ≤ 1)
    (hp : W.s*W.A i (W.v 3) ≤ W.A i (W.v 1)*W.A (W.v 1) (W.v 3))
    (hg : 3/5*R^2*W.X 1 + W.A (W.v 1) (W.v 3)*W.col8 2 (W.v 3) ≤ W.col8 3 (W.v 1)) :
    3/5*R^2*W.A i (W.v 1)*W.X 1 ≤ W.col8 4 i := by
  let v := W.v 1
  let e := W.v 3
  have hpos : 0 ≤ W.col8 2 e :=
    le_of_not_gt fun hh => W.near (W.inN.mpr hh) (W.v_in 3 (by decide))
  have hpair : 0 ≤ W.col8 3 e + W.s*W.col8 2 e := by
    unfold col8
    rw [lev_pair W.hd W.hs]
    exact powers_nn W.ha _ _ _
  have keep : W.A i v*W.col8 3 v + W.A i e*W.col8 3 e ≤ W.col8 4 i := by
    have hh := pair_lower (fun z => W.A i z*W.col8 3 z) v e hne.symm (by
      intro z _ hn
      exact mul_nonneg (W.ha _ _) (le_of_not_gt fun hz =>
        hn (card_le_one.mp h3 z (W.inN.mpr hz) e (W.v_in 3 (by decide)))))
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    exact hh
  change W.s*W.A i e ≤ W.A i v*W.A v e at hp
  change 3/5*R^2*W.X 1 + W.A v e*W.col8 2 e ≤ W.col8 3 v at hg
  change 3/5*R^2*W.A i v*W.X 1 ≤ _
  linarith only [keep,mul_le_mul_of_nonneg_left hg (W.ha i v),
    mul_le_mul_of_nonneg_right hp hpos,mul_nonneg (W.ha i e) hpair]

lemma protectedFour {R ρ : ℝ} (h : W.Spectral R ρ)
    (hs : 4/5*R ≤ W.s) {x : Fin 6} (hx : x ≠ W.v 1) (hi : x ≠ W.v 2)
    (he : W.v 3 ≠ W.v 1)
    (ht : 1-36/100*R ≤ W.A x x + W.D 1)
    (h0 : W.N 0 ⊆ {x,W.v 3}) (h1 : (W.N 1).card ≤ 1)
    (h2 : W.N 2 ⊆ {x,W.v 2}) (hx2 : x ∈ W.N 2) (h3 : (W.N 3).card ≤ 1)
    (hc : 9*(W.A^2) (W.v 2) (W.v 2) ≤ R^2)
    (i : Fin 6) (hn : i ∈ W.N 2) :
    3/5*R^2*W.A i (W.v 1)*W.X 1 ≤ W.col8 4 i := by
  have hxe : x ≠ W.v 3 := fun e => W.near hx2 (e.symm ▸ W.v_in 3 (by decide))
  exact W.fourthTransfer he h3 (W.protectEntry h hx he hxe ht h0 h1 hx2 i hn)
    (W.keepThirdGain h hs hx hi ht h1 h2 he hxe.symm (W.different 2 (by decide)) hc)

lemma highFrame {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hw : W.AllShiftCost R) (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q)
    (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) :
    ∃ x, x ≠ W.v 1 ∧ x ≠ W.v 2 ∧ W.v 3 ≠ W.v 1 ∧
      1-36/100*R ≤ W.A x x + W.D 1 ∧ W.N 0 ⊆ {x,W.v 3} ∧ (W.N 1).card ≤ 1 ∧
      W.N 2 ⊆ {x,W.v 2} ∧ x ∈ W.N 2 ∧ (W.N 3).card ≤ 1 ∧
      9*(W.A^2) (W.v 2) (W.v 2) ≤ R^2 ∧ W.N 4 ⊆ {x,W.v 1,W.v 4} ∧
      89/100*R ≤ W.D 1 ∧ (W.v 4 ≠ W.v 2 → ∃ r, 4 < r ∧ r ≤ 8 ∧ W.v 4 ∈ W.N r) := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨t,ht,ht'⟩ := W.earlyMeet hq hm he hd
  have hf := W.earlyFill hb ht' ht
  have htwo : 1 < (W.N 2).card := by
    by_contra! hu
    obtain ⟨y,hy,hy'⟩ := W.firstInside h hw hs hq hm he hu
    exact hd y hy hy'
  obtain ⟨x,hx,hxi⟩ := exists_mem_ne htwo (W.v 2)
  have hB (m) (hm : 2 ≤ m) (y) (hy : y ∈ W.N m) (hy' : y ∈ W.suffix 2) : y = W.v m := by
    rcases (hf y hy').1 m hy with ⟨_,_,e⟩|⟨e,_⟩
    · exact e.symm
    omega
  have ho : x ∉ W.suffix 2 := fun hh => hxi (hB 2 le_rfl x hx hh)
  have hv := hd _ (W.v_in 1 (by decide))
  have hxv : x ≠ W.v 1 := fun e => W.near (W.v_in 1 (by decide)) (e ▸ hx)
  have hout : (W.suffix 2)ᶜ = {x,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr ho)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hxv]; decide
  have outside (y) (hy : y ∉ W.suffix 2) : y = x ∨ y = W.v 1 := by
    have hh := mem_compl.mpr hy
    rwa [hout,mem_insert,mem_singleton] at hh
  have v (y) (hy : y ∈ W.N 1) : y = W.v 1 :=
    (outside y (hd y hy)).resolve_left fun e => W.near hy (e.symm ▸ hx)
  have h1 : (W.N 1).card ≤ 1 := card_le_one.mpr fun i hi j hj => (v i hi).trans (v j hj).symm
  have h2 : W.N 2 ⊆ {x,W.v 2} := by
    intro y hy
    rw [mem_insert,mem_singleton]
    by_cases hi : y ∈ W.suffix 2
    · exact Or.inr (hB 2 le_rfl y hy hi)
    exact Or.inl ((outside y hi).resolve_right fun e => W.near (W.v_in 1 (by decide)) (e ▸ hy))
  have hr := h.pos
  have ht2 : 1-36/100*R ≤ W.A x x + W.D 1 := by
    have hu := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
    rw [hout,sum_pair hxv,W.tr] at hu
    have hl : (∑ m ∈ Icc 2 8, W.D m) ≤ 36/100*R := by
      by_contra! hn
      linarith only [h.thin 2 q le_rfl hq hm he,sq_nonneg R,
        pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hn.le 2]
    unfold D
    linarith only [hu,(W.suffix_cost 2).trans hl]

  obtain ⟨he0,h3⟩ := W.highShape h hc hw hs hq hm he hd
  have heB : W.v 3 ∈ W.suffix 2 := mem_image_of_mem W.v (show 3 ∈ Icc 2 8 by decide)
  have hev : W.v 3 ≠ W.v 1 := fun e => hv (e ▸ heB)
  have early := W.earlyFill hb heB he0
  refine ⟨x,hxv,hxi,hev,ht2,?_,h1,h2,hx,h3,
    W.shiftSquare h hs le_rfl hq (W.v_in 2 (by decide)) (he ▸ W.v_in q hm),
    ?_,W.highOutside h le_rfl hq hm he hb hv,?_⟩
  · intro y hy
    rw [mem_insert,mem_singleton]
    by_cases hi : y ∈ W.suffix 2
    · rcases (early y hi).1 0 hy with ⟨h',_⟩|⟨_,e⟩
      · omega
      exact Or.inr e
    exact Or.inl ((outside y hi).resolve_right fun e => W.near hy (e.symm ▸ W.v_in 1 (by decide)))
  · intro y hy
    rw [mem_insert,mem_insert,mem_singleton]
    by_cases hi : y ∈ W.suffix 2
    · exact Or.inr (Or.inr (hB 4 (by decide) y hy hi))
    exact (outside y hi).imp_right Or.inl
  intro hd4
  obtain ⟨-,p,r,hpr,hp,hr'⟩ := early (W.v 4) (mem_image_of_mem W.v (show 4 ∈ Icc 2 8 by decide))
  have last (m) (hh : W.earlyHit (W.v 3) m (W.v 4)) : 4 ≤ m ∧ m ≤ 8 ∧ W.v m = W.v 4 := by
    rcases hh with ⟨ha,hb',e⟩|⟨_,e⟩
    · have : m ≠ 2 := by rintro rfl; exact hd4 e.symm
      have : m ≠ 3 := by rintro rfl; exact W.different 3 (by decide) e.symm
      exact ⟨by omega,hb',e⟩
    exact False.elim (W.different 3 (by decide) e)
  obtain ⟨hp',-⟩ := last _ hp
  obtain ⟨-,hr',er⟩ := last _ hr'
  exact ⟨r,by omega,hr',er ▸ W.v_in _ hr'⟩

lemma noHighFour {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hw : W.AllShiftCost R) (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q)
    (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) :
    W.v 4 ≠ W.v 2 := by
  obtain ⟨x,hx,hi,he',ht,h0,h1,h2,hx2,h3,hc',-⟩ := W.highFrame h hc hw hs hq hm he hd
  have hg := W.protectedFour h hs hx hi he' ht h0 h1 h2 hx2 h3 hc' _ (W.v_in 2 (by decide))
  intro e
  have hh := W.neg 4 (by decide)
  rw [e] at hh
  have hp := W.xp 1 (by decide)
  have ha := W.ha (W.v 2) (W.v 1)
  exact hh.not_ge ((by positivity : 0 ≤ 3/5*R^2*W.A (W.v 2) (W.v 1)*W.X 1).trans hg)

lemma jointFour {R ρ : ℝ} (_h : W.Spectral R ρ) (hc : W.AllCost R)
    (h4 : (W.N 4).card ≤ 1) (hw : W.v 4 ∉ W.N 2)
    (hg : ∀ i ∈ W.N 2, R^2/2*(-W.col8 2 i) ≤ W.col8 4 i) :
    W.v 4 ∉ W.N 6 := by
  intro hn
  let w := W.v 4
  let B := W.A^2
  let c := R^2/2
  have hp : 0 ≤ c := by unfold c; positivity
  have low (i) (hi : i ∈ univ.erase w) : -c*(B w i*W.col8 2 i) ≤ B w i*W.col8 4 i := by
    have hh : -c*W.col8 2 i ≤ W.col8 4 i := by
      by_cases he : i ∈ W.N 2
      · simpa only [c,neg_mul,mul_neg] using hg i he
      have h2 : 0 ≤ W.col8 2 i := le_of_not_gt fun h' => he (W.inN.mpr h')
      have h4' : 0 ≤ W.col8 4 i := le_of_not_gt fun h' =>
        (mem_erase.mp hi).1 (card_le_one.mp h4 i (W.inN.mpr h') w (W.v_in 4 (by decide)))
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) h2).trans h4'
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (powers_nn W.ha _ _ _)
  have ht := sum_le_sum low
  rw [← mul_sum] at ht
  have form (m : ℕ) : W.col8 (m+2) w = B w w*W.col8 m w +
      ∑ i ∈ univ.erase w, B w i*W.col8 m i := by
    rw [add_sum_erase _ (fun i => B w i*W.col8 m i) (mem_univ w)]
    unfold B col8
    rw [← Matrix.mul_apply,← W.lev_long,show m+2+1=m+1+2 by omega]
  have hnn : 0 ≤ W.col8 2 w := le_of_not_gt fun hh => hw (W.inN.mpr hh)
  have hn4 : W.col8 4 w < 0 := W.neg 4 (by decide)
  have hcost : B w w ≤ c := by
    have hL : 4 * B w w ≤ R^2 := hc w 4 6 (by decide) (by decide) (by decide) (W.v_in 4 (by decide)) hn
    unfold c; linarith only [hL,sq_nonneg R]
  have hb : 0 ≤ B w w := powers_nn W.ha _ _ _
  linarith only [ht,form 4,congrArg (fun x => c*x) (form 2),
    show W.col8 6 w < 0 from W.inN.mp hn,mul_le_mul_of_nonpos_right hcost hn4.le,
    mul_nonneg hp (mul_nonneg hb hnn)]

lemma highShiftLimit {R ρ : ℝ} (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hw : W.AllShiftCost R) (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q)
    (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) :
    W.D 1 < W.s := by
  by_contra! hb
  obtain ⟨x,hx,hi,he',ht,h0,h1,h2,hx2,h3,hc',h4',hb',hl⟩ := W.highFrame h hc hw hs hq hm he hd
  have hr := h.pos
  have hp := W.xp 1 (by decide)
  have hxe : x ≠ W.v 3 := fun e => W.near hx2 (e.symm ▸ W.v_in 3 (by decide))
  have hg := W.keepThirdGain h hs hx hi ht h1 h2 he' hxe.symm (W.different 2 (by decide)) hc'
  have hv : R^3/2*W.X 1 ≤ W.col8 4 (W.v 1) := by
    have hz := W.fourthTransfer he' h3 (mul_le_mul_of_nonneg_right hb
      (W.ha (W.v 1) (W.v 3))) hg
    change 3/5*R^2*W.D 1*W.X 1 ≤ _ at hz
    linarith only [hz,mul_le_mul_of_nonneg_right hb' (mul_pos (pow_pos hr 2) hp).le,
      mul_pos (pow_pos hr 3) hp]
  have gain (i) (hn : i ∈ W.N 2) : R^2/2*(-W.col8 2 i) ≤ W.col8 4 i := by
    have hh := W.protectedFour h hs hx hi he' ht h0 h1 h2 hx2 h3 hc' i hn
    have hw := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hw
    change -W.A i (W.v 1)*W.X 1 ≤ W.col8 2 i at hw
    linarith only [hh,mul_le_mul_of_nonneg_left hw (sq_nonneg R),
      mul_nonneg (sq_nonneg R) (mul_nonneg (W.ha i (W.v 1)) hp.le)]
  have dis (i) (hn : i ∈ W.N 2) : i ∉ W.N 4 := by
    have hn' : 0 < -W.col8 2 i := neg_pos.mpr (W.inN.mp hn)
    exact fun h' => (W.inN.mp h').not_ge ((by positivity : 0 ≤ R^2/2*(-W.col8 2 i)).trans (gain i hn))
  have h4 : (W.N 4).card ≤ 1 := by
    have uniq (i) (hn : i ∈ W.N 4) : i = W.v 4 := by
      have hh := h4' hn
      rw [mem_insert,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|e
      · exact False.elim (dis _ hx2 hn)
      · exact False.elim ((W.inN.mp hn).not_ge ((by positivity : 0 ≤ R^3/2*W.X 1).trans hv))
      exact e
    exact card_le_one.mpr fun i hi j hj => (uniq i hi).trans (uniq j hj).symm
  have hn4 : W.v 4 ∉ W.N 2 := fun hh => dis _ hh (W.v_in 4 (by decide))
  obtain ⟨r,hr4,hr8,hr'⟩ := hl (W.noHighFour h hc hw hs hq hm he hd)
  have h5 : r ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) hr'
  rcases (show r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl
  · exact W.jointFour h hc h4 hn4 gain hr'
  · exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=3) rfl le_rfl (by decide)
      (by decide) (.inl rfl) h1 hv hr'
  exact W.noFourReturn h hc h4 (m:=1) (d:=3) (L:=4) rfl (by decide) (by decide)
    (by decide) (.inr ⟨rfl,by linarith only [hb',hr]⟩) h1 hv hr'

end NLA.Statements.MF15.Eight
