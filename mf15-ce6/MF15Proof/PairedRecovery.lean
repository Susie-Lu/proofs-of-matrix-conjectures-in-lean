import MF15Proof.Fork

/-! Lift the combined estimate through two and three levels. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma liftPairSum {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.A i i ≤ 6/100*(∑ j ∈ (univ.erase z).erase x, W.l j))
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    (hearly : ∀ k, 0 ≤ k → k ≤ 1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : ∀ i ∈ W.N 2, i ≠ e → i ∈ Uᶜ) (ho : e ∈ U) (hn : e ∈ W.N 2)
    {r u : Fin 6} (hru : r ≠ u) (h1 : W.N 1 = {r,u}) (h3 : W.N 3 = {r}) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    W.s*R*(-W.col8 2 e) ≤ W.col8 4 e ∧
    W.s*R*(-W.col8 2 e) ≤ W.A e u*W.col8 3 u ∧
    -W.col8 3 r ≤ W.A r e*(-W.col8 2 e) ∧ 107/100*R ≤ W.A r r + W.A u u := by
  intro R
  have hr : 0 < R := (W.duoAt hz hx hx').1.pos
  let Q := (W.A^2) e e-W.A e e^2
  let Z := -W.col8 2 e
  have hZ : 0 < Z := neg_pos.mpr (W.inN.mp hn)
  have hQ : (∑ i ∈ W.N 1, W.A e i*W.A i e) ≤ Q := by
    have hsub : W.N 1 ⊆ univ.erase e := fun i hi =>
      mem_erase.mpr ⟨fun h => mem_compl.mp (hearly 1 (by decide) le_rfl hi) (h.symm ▸ ho),mem_univ _⟩
    unfold Q
    rw [sq,Matrix.mul_apply,← add_sum_erase univ _ (mem_univ e),sq,add_sub_cancel_left]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  have hQ0 : 0 ≤ Q := (sum_nonneg (fun i _ => mul_nonneg (W.ha _ _) (W.ha _ _))).trans hQ
  have hsQ := add_nonneg (mul_nonneg W.hs.le hr.le) hQ0
  have hle : Z ≤ ∑ i ∈ W.N 1, W.A e i*(-W.col8 1 i) := by
    simp_rw [mul_neg,sum_neg_distrib]
    exact neg_le_neg (W.forkSum (k:=1) (S:=W.N 1) (Subset.refl _) e)
  have hr1 : r ∈ W.N 1 := by rw [h1]; simp
  have hu1 : u ∈ W.N 1 := by rw [h1]; simp
  have hr3 : W.col8 3 r < 0 := W.inN.mp (show r ∈ W.N 3 by rw [h3]; simp)
  have hn' (i) (hi : i ∈ W.N 1) :
      (W.s*R+Q)*(-W.col8 1 i) ≤ W.col8 3 i+W.A i e*Z := by
    have hl := W.weighRow hz hx hx' hs hc he hcube (m:=0) hearly heq0 ho hi
    unfold Z
    rw [mul_neg (W.A i e),← sub_eq_add_neg]
    exact hl
  have hv := hn' r hr1
  have hu := hn' u hu1
  rw [h1,sum_pair hru] at hle hQ
  have hpay : W.s*R*Z ≤ W.A e r*W.col8 3 r + W.A e u*W.col8 3 u := by
    linarith only [mul_le_mul_of_nonneg_left hle hsQ,mul_le_mul_of_nonneg_right hQ hZ.le,
      mul_le_mul_of_nonneg_left hv (W.ha e r),mul_le_mul_of_nonneg_left hu (W.ha e u)]
  have h4 := W.forkSum (k:=3) (S:={r,u}) (by rw [h3]; simp) e
  rw [sum_pair hru] at h4
  refine ⟨hpay.trans h4,?_,?_,?_⟩
  · change W.s*R*Z ≤ _
    linarith only [hpay,mul_nonpos_of_nonneg_of_nonpos (W.ha e r) hr3.le]
  · have hrp : 0 ≤ -W.col8 1 r := neg_nonneg.mpr (W.inN.mp hr1).le
    unfold Z at hv
    linarith only [hv,mul_nonneg hsQ hrp]
  have hD : ∑ i ∈ U, W.A i i ≤ ∑ _i ∈ U, 6/100*R := sum_le_sum he
  rw [sum_const,hc,nsmul_eq_mul] at hD
  norm_num only [Nat.cast_ofNat] at hD
  have hms := sum_add_sum_compl U fun i => W.A i i
  have hhs := hearly 1 (by decide) le_rfl
  have hsub : Uᶜ = insert r (insert u ((Uᶜ.erase r).erase u)) := by
    rw [insert_erase (mem_erase.mpr ⟨hru.symm,hhs hu1⟩),insert_erase (hhs hr1)]
  have hcard : ((Uᶜ.erase r).erase u).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hru.symm,hhs hu1⟩),card_erase_of_mem (hhs hr1),card_compl,hc]
    decide
  obtain ⟨v,hv'⟩ := card_eq_one.mp hcard
  have hm : v ∈ (Uᶜ.erase r).erase u := by rw [hv']; simp
  have huv := (mem_erase.mp hm).1.symm
  have hrv := (mem_erase.mp (mem_erase.mp hm).2).1.symm
  rw [hsub,hv',sum_insert (by simp [hru,hrv] : r ∉ ({u,v} : Finset _)),sum_pair huv,W.tr] at hms
  have h := (W.duoAt hz hx hx').1
  linarith only [hD,hms,h.small,h.diag v]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma liftStep {k : ℕ} {e : Fin 6} (h : W.N k = {e}) (i j : Fin 6) :
    W.A i j*W.col8 k j + W.A i e*W.col8 k e ≤ W.col8 (k+1) i := by
  by_cases he : j = e
  · subst j
    have hn : W.col8 k e < 0 := W.inN.mp (show e ∈ W.N k by rw [h]; simp)
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (W.ha i e) hn.le)).trans
      (W.chainSingle h i)
  have hh := W.forkSum (k:=k) (S:={j,e}) (by rw [h]; simp) i
  rwa [sum_pair he] at hh

lemma liftTwo (h : W.Spectral R ρ) {r y e x : Fin 6} (h3 : W.N 3 = {r})
    (h4 : W.N 4 = {e}) (h5 : W.N 5 = {x}) {q : ℕ} (hq : 4 < q) (he : e ∈ W.N q)
    (hy : W.s*R*(-W.col8 2 y) ≤ W.col8 4 y)
    (hv : -W.col8 3 r ≤ W.A r y*(-W.col8 2 y)) :
    5/6*(W.s*R)*(-W.col8 3 r) ≤ W.col8 5 r ∧
    W.s*(R/6)*(-W.col8 4 e) ≤ W.col8 6 e ∧
    (¬W.N 4 ⊆ W.N 6) ∧ (¬W.N 5 ⊆ W.N 7) ∧ (¬W.N 6 ⊆ W.N 8) := by
  have hr : 0 < -W.col8 3 r := neg_pos.mpr (W.inN.mp (show r ∈ W.N 3 by rw [h3]; simp))
  have hn : e ∈ W.N 4 := by rw [h4]; simp
  have hi : 0 < -W.col8 4 e := neg_pos.mpr (W.inN.mp hn)
  have hsr := mul_pos W.hs h.pos
  have h1 := W.forkEdge h (m:=1) le_rfl hn hq he r
  have h2 := W.forkEdge h (m:=1) le_rfl hn hq he x
  have hgr : 5/6*(W.s*R)*(-W.col8 3 r) ≤ W.col8 5 r := by
    linarith only [W.liftStep h4 r y,mul_le_mul_of_nonneg_left hy (W.ha r y),
      mul_le_mul_of_nonneg_left hv hsr.le,mul_le_mul_of_nonneg_right h1 hr.le,
      mul_le_mul_of_nonneg_left (W.chainSingle h3 e) (W.ha r e)]
  have hge : W.s*(R/6)*(-W.col8 4 e) ≤ W.col8 6 e := by
    linarith only [W.liftStep h5 e r,mul_le_mul_of_nonneg_left hgr (W.ha e r),
      mul_le_mul_of_nonneg_left (W.chainSingle h3 e) hsr.le,
      mul_le_mul_of_nonneg_right h2 hi.le,mul_pos hsr hi,
      mul_le_mul_of_nonneg_left (W.chainSingle h4 x) (W.ha e x)]
  have hg : W.s*(R/6)*(-W.col8 3 r) ≤ W.col8 5 r := by linarith only [hgr,mul_pos hsr hr]
  exact ⟨hgr,hge,W.shiftEither h h3 (J:=1) (.inl rfl) (by decide) (by decide) hg,
    W.shiftEither h h3 (J:=2) (.inr rfl) (by decide) (by decide) hg,
    W.shiftEither h h4 (J:=2) (.inr rfl) (by decide) (by decide) hge⟩

lemma liftTri (h : W.Spectral R ρ) {m q : ℕ} (hm : 1 ≤ m)
    {e : Fin 6} (he : e ∈ W.N (m+3)) (hq : m+3 < q) (he' : e ∈ W.N q)
    (a b : Fin 6) : W.A e a*W.A a b*W.A b e ≤ W.s*(R^2/12) := by
  refine le_trans ?_ (W.mixLoop h hm he hq he').2
  have ht : W.A e a*W.A a b ≤ (W.A^2) e b := by
    rw [sq,Matrix.mul_apply]
    exact single_le_sum (f:=fun j => W.A e j*W.A j b)
      (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ a)
  refine le_trans (mul_le_mul_of_nonneg_right ht (W.ha b e)) ?_
  rw [show 3=2+1 by decide,pow_succ,Matrix.mul_apply]
  exact single_le_sum (f:=fun j => (W.A^2) e j*W.A j e)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ b)

set_option maxHeartbeats 1000000 in
lemma liftThird (h : W.Spectral R ρ) (hs : W.s ≤ 6/100*R)
    {r u y e x : Fin 6} (hru : r ≠ u) (hu : u ∈ W.N 1) (h3 : W.N 3 = {r})
    (h4 : W.N 4 = {e}) (h5 : W.N 5 = {x}) {q p : ℕ} (hq : 4 < q) (he : e ∈ W.N q)
    (hp : 5 < p) (hx : x ∈ W.N p)
    (hy : W.s*R*(-W.col8 2 y) ≤ W.col8 4 y)
    (hu3 : W.s*R*(-W.col8 2 y) ≤ W.A y u*W.col8 3 u)
    (hv : -W.col8 3 r ≤ W.A r y*(-W.col8 2 y))
    (hd : 107/100*R ≤ W.A r r + W.A u u) :
    W.s*(R^2/12)*(-W.col8 3 r) ≤ W.col8 6 r ∧ e ∉ W.N 7 := by
  have hr := h.pos
  have hr3 : r ∈ W.N 3 := by rw [h3]; simp
  have hV : 0 < -W.col8 3 r := neg_pos.mpr (W.inN.mp hr3)
  have hsr := mul_pos W.hs hr
  have hgd := mul_pos (mul_pos hsr hr) hV
  suffices hg : W.s*(R^2/12)*(-W.col8 3 r) ≤ W.col8 6 r by
    refine ⟨hg,fun hn => W.shiftGapThree h h3 (J:=1) (.inl rfl) (by decide) (by decide) hg ?_⟩
    rw [h4]
    exact singleton_subset_iff.mpr hn
  rcases le_total (4/10*R) (W.A r r) with hd'|hd'
  · have hnn : 0 ≤ W.col8 4 r := le_of_not_gt fun hn => W.near hr3 (W.inN.mpr hn)
    have hloop := W.loopRetain (k:=4) (by positivity) hd' hnn
    have hg := (W.liftTwo h h3 h4 h5 hq he hy hv).1
    have ht : 34/100*R ≤ 4/10*R-W.s := by linarith only [hs]
    linarith only [hloop,hgd,mul_le_mul ht hg
      (mul_nonneg (mul_nonneg (by norm_num) hsr.le) hV.le) (by linarith only [ht,hr])]
  have hnn : 0 ≤ W.col8 2 u := le_of_not_gt fun hn => W.near hu (W.inN.mpr hn)
  have hu' : 0 ≤ W.col8 3 u := by
    refine le_of_not_gt fun hn => ?_
    have hm := W.inN.mpr hn
    rw [h3,mem_singleton] at hm
    exact hru hm.symm
  have hloop := W.loopRetain (k:=2) (show 0 ≤ 67/100*R by positivity)
    (show 67/100*R ≤ W.A u u by linarith only [hd,hd']) hnn
  have hl : 61/100*R*W.col8 3 u ≤ W.col8 4 u := by
    linarith only [hloop,mul_le_mul_of_nonneg_right hs hu']
  have h5y : 61/100*R*(W.s*R*(-W.col8 2 y))+W.A y e*W.col8 4 e ≤ W.col8 5 y := by
    linarith only [W.liftStep h4 y u,mul_le_mul_of_nonneg_left hl (W.ha y u),
      mul_le_mul_of_nonneg_left hu3 (show 0 ≤ 61/100*R by positivity)]
  have hTe := W.liftTri h (m:=1) le_rfl (e:=e) (by rw [h4]; simp) hq he r y
  have hTx := W.liftTri h (m:=2) (by decide) (e:=x) (by rw [h5]; simp) hp hx e r
  have h5x := (mul_le_mul_of_nonneg_left (W.chainSingle h3 e) (W.ha x e)).trans (W.chainSingle h4 x)
  linarith only [hgd,W.liftStep h5 r y,mul_le_mul_of_nonneg_left h5y (W.ha r y),
    mul_le_mul_of_nonneg_left h5x (W.ha r x),mul_le_mul_of_nonneg_left (W.chainSingle h3 e)
      (mul_nonneg (W.ha r y) (W.ha y e)),mul_le_mul_of_nonneg_right hTe hV.le,
    mul_le_mul_of_nonneg_right hTx hV.le,mul_le_mul_of_nonneg_left hv (mul_pos hsr hr).le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma branchCut {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hi : W.A i i ≤ W.s)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.A r r < W.s ∧ (W.A^3) r r ≤ (∑ j ∈ (univ.erase z).erase x, W.l j)^3/8) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    R ≤ W.A u u ∧ R ≤ W.A v v ∧ R^3/200 < W.crossTri i u v := by
  intro R
  let P : Finset (Fin 6) := {u,v,i}
  have hc : Pᶜ.card = 3 := by rw [card_compl]; simp [P,huv,hui,hvi]
  have h := (W.duoAt hz hx hx').1
  have hR : 0 < R := h.pos
  have hb (r) (hr : r ∈ Pᶜ) : W.A r r < W.s ∧ (W.A^3) r r ≤ R^3/8 :=
    hall r (mem_compl.mp hr)
  have h1 : ∑ r ∈ Pᶜ, W.A r r ≤ ∑ _r ∈ Pᶜ, W.s := sum_le_sum fun r hr => (hb r hr).1.le
  have h2 : ∑ r ∈ Pᶜ, (W.A^3) r r ≤ ∑ _r ∈ Pᶜ, R^3/8 := sum_le_sum fun r hr => (hb r hr).2
  rw [sum_const,hc,nsmul_eq_mul] at h1 h2
  norm_num at h1 h2
  have h3 := sum_add_sum_compl P fun r => W.A r r
  rw [W.tr] at h3
  simp only [P,sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi] at h3
  change W.s ≤ 6/100*R at hs
  have ht : 1-24/100*R ≤ W.A u u+W.A v v := by
    unfold P at h1
    linarith only [h1,h3,hi,hs]
  have hm : 5*R ≤ 4*(1-W.l z) := h.small
  have hu : R ≤ W.A u u := by linarith only [hm,h.diag v,ht,hR]
  have hv : R ≤ W.A v v := by linarith only [hm,h.diag u,ht,hR]
  refine ⟨hu,hv,?_⟩
  have h4 := W.cutSpectral hx (hz x) hx' (rfl : ∑ i ∈ (univ.erase z).erase x, W.l i = R)
    (add_le_add (h.diag u) (h.diag v) |>.trans (le_of_eq (two_mul _).symm)) hR ht
  have h5 := W.triCut Pᶜ
  rw [compl_compl] at h5
  have h6 := W.crossTrace huv hui hvi (by linarith only [hu,hR,hi,hs]) (by linarith only [hv,hR,hi,hs])
  dsimp only [P] at h5 h2
  linarith only [h2,h4,h5,h6]

lemma branchHigh {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.A r r < W.s ∧ (W.A^3) r r ≤ (∑ j ∈ (univ.erase z).erase x, W.l j)^3/8)
    (h0 : W.N 0 ⊆ {u,v}) (h2 : i ∈ W.N 2) (h4 : i ∈ W.N 4)
    (h3 : W.N 3 ⊆ {u,v}) : False := by
  have hi : i ∉ W.N 0 := by
    intro hh
    have := h0 hh
    simp [hui.symm,hvi.symm] at this
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := (W.duoAt hz hx hx').1.pos
  obtain ⟨hu,hv,hc⟩ := W.branchCut hz hx hx' hs huv hui hvi (W.fresh_lt (m:=0) h2 hi).le hall
  change W.s ≤ 6/100*R at hs
  change R ≤ _ at hu hv
  have hh := W.crossLoss hr huv hui hvi (by linarith only [hr,hu,hs]) (by linarith only [hr,hv,hs])
    hc h0 h2 h4
  have hj : 0 ≤ W.col8 1 i := le_of_not_gt fun hn => W.near (W.inN.mpr hn) h2
  have hg : W.s^3 ≤ R^3/400 := by
    linarith only [pow_le_pow_left₀ W.hs.le hs 3,pow_pos hr 3]
  exact hh.not_ge ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg) hj).trans
    (sum_nonneg fun r h => mul_nonneg (W.ha _ _) (le_of_not_gt fun hn =>
      mem_compl.mp h (h3 (W.inN.mpr hn)))))

lemma branchSmall {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i : Fin 6} (hn : W.N 4 = {i} ∨ W.N 5 = {i}) (hret : W.N 6 ⊆ W.N 8) :
    (W.A^3) i i ≤ (∑ j ∈ (univ.erase z).erase x, W.l j)^3/8 := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  by_contra hh
  have hs6 : W.s*(R/6) ≤ W.s*R := by linarith only [mul_pos W.hs hr]
  rcases hn with hn|hn
  · have hi : i ∈ W.N 4 := by rw [hn]; simp
    have hg := W.weighGain hz hx hx' hs (m:=1) hi le_rfl (le_of_not_ge hh)
    exact W.shiftEither h hn (J:=2) (Or.inr rfl) (by decide) (by decide)
      ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hi)).le).trans hg.le) hret
  have hi : i ∈ W.N 5 := by rw [hn]; simp
  have hg := W.weighGain hz hx hx' hs (m:=2) hi (by decide) (le_of_not_ge hh)
  exact W.shiftEither h hn (J:=1) (Or.inl rfl) (by decide) (by decide)
    ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hi)).le).trans hg.le) hret

lemma branchFour {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    (hret : W.N 6 ⊆ W.N 8)
    (hall : ∀ i ∈ W.N 4, (∑ j ∈ (univ.erase z).erase x, W.l j)^3/8 ≤ (W.A^3) i i) : False := by
  exact W.shiftSquareReturn (W.duoAt hz hx hx').1 (k:=4) (by decide) le_rfl
    (fun i hi => W.weighGain hz hx hx' hs (m:=1) hi le_rfl (hall i hi)) hret

lemma branchThree {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (hall : ∀ i ∈ U, W.A i i < W.s ∧ (W.A^3) i i ≤ (∑ j ∈ (univ.erase z).erase x, W.l j)^3/8)
    {e r : Fin 6} (he : e ∈ U) {p q : ℕ} (hp : 4 ≤ p) (hpq : p < q)
    (hn : e ∈ W.N p) (hm : e ∈ W.N q) (hrU : r ∉ U) (h3 : W.N 3 = {r}) (h1 : r ∉ W.N 1) :
    (¬W.N 4 ⊆ W.N 6) ∧ (¬W.N 5 ⊆ W.N 7) := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have hn3 : r ∈ W.N 3 := by rw [h3]; simp
  have hb : R^3/8 ≤ (W.A^3) r r := by
    by_contra! hh
    refine W.forkFour hz hx hx' hs (U:=insert r U) (by rw [card_insert_of_notMem hrU,hc]) ?_
      (mem_insert_of_mem he) hp hpq hn hm
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨W.fresh_lt (m:=1) hn3 h1,hh.le⟩
    exact hall i h
  have hg := W.bridgeGain hz hx hx' hs (m:=0) hn3 h1 hb
  have hgain : W.s*(R/6)*(-W.col8 3 r) ≤ W.col8 5 r :=
    (mul_le_mul_of_nonneg_right (show W.s*(R/6) ≤ W.s*R by linarith only [mul_pos W.hs hr])
      (neg_pos.mpr (W.inN.mp hn3)).le).trans hg.le
  exact ⟨W.shiftEither h h3 (J:=1) (.inl rfl) (by decide) (by decide) hgain,
    W.shiftEither h h3 (J:=2) (.inr rfl) (by decide) (by decide) hgain⟩

set_option maxHeartbeats 1500000 in
lemma branchEnd {z b : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hb : b ∈ univ.erase z)
    (hb' : ∀ i ∈ univ.erase z, W.l i ≤ W.l b)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase b, W.l i))
    {a r t i e x : Fin 6} (har : a ≠ r) (hat : a ≠ t) (hai : a ≠ i) (hae : a ≠ e)
    (hax : a ≠ x) (hrt : r ≠ t) (hri : r ≠ i) (hre : r ≠ e) (hrx : r ≠ x)
    (hti : t ≠ i) (hte : t ≠ e) (htx : t ≠ x) (hie : i ≠ e) (hix : i ≠ x) (hex : e ≠ x)
    (h0 : W.N 0 = {a}) (h1 : W.N 1 = {r,t}) (h2 : W.N 2 = {a,i}) (h3 : W.N 3 = {r})
    (h45 : W.N 4 = {i,e} ∧ W.N 5 = {t} ∨ W.N 4 = {i,t} ∧ W.N 5 = {e})
    (h6 : W.N 6 = {x}) (h7 : e ∈ W.N 7) (h8 : x ∈ W.N 8) : False := by
  let R := ∑ i ∈ (univ.erase z).erase b, W.l i
  have h := (W.duoAt hz hb hb').1
  have hr : 0 < R := h.pos
  have hi2 : i ∈ W.N 2 := by rw [h2]; simp
  have hi4 : i ∈ W.N 4 := by rcases h45 with ⟨h4,-⟩|⟨h4,-⟩ <;> rw [h4] <;> simp
  have hx6 : x ∈ W.N 6 := by rw [h6]; simp
  have hret : W.N 6 ⊆ W.N 8 := by rw [h6]; exact singleton_subset_iff.mpr h8
  have hd : W.shiftDouble e := by
    rcases h45 with ⟨h4,-⟩|⟨-,h5⟩
    · exact ⟨4,7,by decide,by decide,by rw [h4]; simp,h7⟩
    exact ⟨5,7,by decide,by decide,by rw [h5]; simp,h7⟩
  have hx : W.shiftDouble x := ⟨6,8,by decide,by decide,hx6,h8⟩
  have hec := W.cutRowBound hz hb hb' hs (i:=e) (Or.inr (Or.inr hd))
  have hxc := W.cutRowBound hz hb hb' hs (i:=x) (Or.inr (Or.inr hx))
  have hid := W.fresh_lt (m:=0) hi2 (by rw [h0]; simp [hai.symm])
  have hi3 : R^3/8 ≤ (W.A^3) i i := by
    by_contra! hh
    let U : Finset (Fin 6) := {i,e,x}
    have hc : U.card = 3 := by simp [U,hie,hix,hex]
    have hdiag (j) (hj : j ∈ U) : W.A j j ≤ 6/100*R := by
      refine le_trans ?_ (show W.s ≤ 6/100*R from hs)
      simp only [U,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact hid.le
      · exact hec.1.le
      exact hxc.1.le
    have hcub (j) (hj : W.shiftDouble j) : (W.A^3) j j ≤ R^3/16 := by
      obtain ⟨p,q,hp,hq,hj1,hj2⟩ := hj
      obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
      have hl := cube_cost W.ha W.hd W.hl W.hs j W.j hp hq (W.inN.mp hj1) (W.inN.mp hj2)
        a b c d hab hac had hbc hbd hcd
      change R = _ at hR
      rw [← hR] at hl
      linarith only [hl]
    have hsum : (∑ j ∈ U, (W.A^3) j j) ≤ R^3/4 := by
      simp [U,hie,hix,hex]
      linarith only [hcub e hd,hcub x hx,hh]
    have hm (k : ℕ) (_ : 0 ≤ k) (hk : k ≤ 1) : W.N k ⊆ Uᶜ := by
      interval_cases k
      · simp [h0,U,hai,hae,hax]
      intro j hj
      rw [h1,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> simp [U,hri,hre,hrx,hti,hte,htx]
    have hother (j) (hj : j ∈ W.N 2) (hne : j ≠ i) : j ∈ Uᶜ := by
      rw [h2,mem_insert,mem_singleton] at hj
      rw [hj.resolve_right hne]
      simp [U,hai,hae,hax]
    have hl := W.liftPairSum hz hb hb' hs hc hdiag hsum hm hother (by simp [U]) hi2 hrt h1 h3
    exact (W.inN.mp hi4).not_ge ((mul_pos (mul_pos W.hs hr) (neg_pos.mpr (W.inN.mp hi2))).le.trans hl.1)
  have ht : W.A t t < W.s ∧ (W.A^3) t t ≤ R^3/8 := by
    rcases h45 with ⟨-,h5⟩|⟨h4,-⟩
    · exact ⟨W.fresh_lt (m:=3) (by rw [h5]; simp) (by rw [h3]; simp [hrt.symm]),
        W.branchSmall hz hb hb' hs (.inr h5) hret⟩
    refine ⟨W.fresh_lt (m:=2) (by rw [h4]; simp) (by rw [h2]; simp [hat.symm,hti]),?_⟩
    by_contra! hh
    refine W.branchFour hz hb hb' hs hret ?_
    intro j hj
    rw [h4,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hi3
    exact hh.le
  refine W.branchHigh hz hb hb' hs har hai hri ?_ (by rw [h0]; simp) hi2 hi4 (by rw [h3]; simp)
  intro j hj
  have hall : ({a,r,i,t,e,x} : Finset (Fin 6)) = univ := by
    apply eq_univ_of_card
    simp [har,hat,hai,hae,hax,hrt,hri,hre,hrx,hti.symm,hte,htx,hie,hix,hex]
  have hj' : j ∈ ({a,r,i,t,e,x} : Finset (Fin 6)) := by rw [hall]; simp
  have hm : j = t ∨ j = e ∨ j = x := by simp only [mem_insert,mem_singleton] at hj hj'; tauto
  rcases hm with rfl|rfl|rfl
  · exact ht
  · exact hec
  exact hxc

end NLA.Statements.MF15.Eight
