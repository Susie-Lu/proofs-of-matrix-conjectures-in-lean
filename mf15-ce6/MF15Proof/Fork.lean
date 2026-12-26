import MF15Proof.TripleRelay

/-! Exclude a split fourth layer using a two-step return.
Weight two returning rows to control their combined loss. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma forkSum {k : ℕ} {S : Finset (Fin 6)} (hn : W.N k ⊆ S) (i : Fin 6) :
    (∑ j ∈ S, W.A i j * W.col8 k j) ≤ W.col8 (k+1) i := by
  unfold col8
  conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
    mul_nonneg (W.ha _ _) (le_of_not_gt fun h => hj (hn (W.inN.mpr h)))

lemma forkEdge {R ρ : ℝ} (h : W.Spectral R ρ) {m q : ℕ} (hm : 1 ≤ m)
    {e : Fin 6} (he : e ∈ W.N (m+3)) (hq : m+3 < q) (he' : e ∈ W.N q)
    (t : Fin 6) : W.A t e*W.A e t ≤ W.s*(R/6) := by
  refine le_trans ?_ (W.mixLoop h hm he hq he').1
  rw [sq,Matrix.mul_apply,mul_comm]
  exact single_le_sum (f:=fun j => W.A e j*W.A j e)
    (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ t)

set_option maxHeartbeats 800000 in
lemma forkPay {R ρ : ℝ} (h : W.Spectral R ρ) {r i e t x : Fin 6}
    (hie : i ≠ e) (hix : i ≠ x) (hex : e ≠ x)
    (h3 : W.N 3 = {r}) (h4 : W.N 4 = {i,e}) (h5 : W.N 5 = {t}) (h6 : W.N 6 = {x})
    (h7 : e ∈ W.N 7) (h8 : x ∈ W.N 8)
    (hr : W.s*(R/2)*(-W.col8 3 r) ≤ W.col8 5 r)
    (hi : W.s*(R/2)*(-W.col8 4 i) ≤ W.col8 6 i) :
    W.s*(R/6)*(-W.col8 5 t) ≤ W.col8 7 t := by
  have hrt : r ≠ t := by
    have hn : 0 < -W.col8 3 r := neg_pos.mpr (W.inN.mp (show r ∈ W.N 3 by rw [h3]; simp))
    have hp := h.pos
    have hs := W.hs
    intro eq
    exact (W.inN.mp (show r ∈ W.N 5 by rw [h5,eq]; simp)).not_ge
      (le_trans (by positivity) hr)
  have hd : 0 ≤ W.s*(R/2) := mul_nonneg W.hs.le (half_pos h.pos).le
  have hZ : 0 < -W.col8 5 t := neg_pos.mpr (W.inN.mp (show t ∈ W.N 5 by rw [h5]; simp))
  have hs4 := W.forkSum (k:=4) (S:={i,e}) h4.subset t
  have hs5 := W.forkSum (k:=5) (S:={r,t}) (by rw [h5]; simp) e
  have hs6 := W.forkSum (k:=6) (S:={i,e,x}) (by rw [h6]; simp) t
  rw [sum_pair hie] at hs4
  rw [sum_pair hrt] at hs5
  rw [sum_insert (by simp [hie,hix] : i ∉ ({e,x} : Finset _)),sum_pair hex] at hs6
  have hge : W.s*(R/2)*(-W.col8 4 e)+W.A e t*W.col8 5 t ≤ W.col8 6 e := by
    linarith only [hs5,mul_le_mul_of_nonneg_left hr (W.ha e r),
      mul_le_mul_of_nonneg_left (W.chainSingle h3 e) hd]
  have he' := W.forkEdge h (m:=1) le_rfl (e:=e) (by rw [h4]; simp) (by decide : 1+3 < 7) h7 t
  have hx' := W.forkEdge h (m:=3) (by decide) (e:=x) (by rw [h6]; simp) (by decide : 3+3 < 8) h8 t
  linarith only [hs6,mul_le_mul_of_nonneg_left hs4 hd,
    mul_le_mul_of_nonneg_left hge (W.ha t e),mul_le_mul_of_nonneg_left hi (W.ha t i),
    mul_le_mul_of_nonneg_left (W.chainSingle h5 x) (W.ha t x),
    mul_le_mul_of_nonneg_right he' hZ.le,mul_le_mul_of_nonneg_right hx' hZ.le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma forkStart (h : W.Spectral R ρ) {m : ℕ} {v : Fin 6} (hv : v ∈ W.N (m+1))
    (hd : R/2 ≤ W.A v v)
    (hs : W.s ≤ R/2) (he : Disjoint (W.N (m+2)) (W.N m)) :
    R/2*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+3) v := by
  let b := W.A v v
  have hb : 0 ≤ b := W.ha _ _
  have hh : 0 < -W.col8 (m+1) v := neg_pos.mpr (W.inN.mp hv)
  let F := fun r => W.A v r*(W.col8 (m+2) r+b*(W.A^(m+1)) r W.j)
  have hsum : F v ≤ ∑ r, F r := by
    refine single_le_sum (f:=F) (fun r _ => mul_nonneg (W.ha _ _) ?_) (mem_univ v)
    by_cases hn : r ∈ W.N (m+2)
    · exact W.highBackLoss h hb hn (fun hx => disjoint_left.mp he hn hx) (.inl (hs.trans hd))
    exact add_nonneg (le_of_not_gt fun ht => hn (W.inN.mpr ht))
      (mul_nonneg hb (powers_nn W.ha _ _ _))
  have he : ∑ r, F r = W.col8 (m+3) v+b*(W.A^(m+2)) v W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A v _) b,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  have hp : W.col8 (m+2) v + W.s*W.col8 (m+1) v = (W.A^(m+2)) v W.j :=
    lev_pair W.hd W.hs (m+2) v W.j
  unfold F b at hsum
  linarith only [hsum,congrArg (fun z => W.A v v*z) hp,
    mul_nonneg (sq_nonneg (W.A v v)) (powers_nn W.ha (m+1) v W.j),
    mul_le_mul_of_nonneg_right hd (mul_pos W.hs hh).le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma forkFour {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 4)
    (hall : ∀ i ∈ U, W.A i i < W.s ∧ (W.A^3) i i ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/8)
    {r : Fin 6} (hr : r ∈ U) {p q : ℕ} (hp : 4 ≤ p) (hpq : p < q)
    (hn : r ∈ W.N p) (hm : r ∈ W.N q) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hR : 0 < R := h.pos
  change W.s ≤ 6/100*R at hs
  have hu (i) (hi : i ∈ U) : W.A i i < W.s ∧ (W.A^3) i i ≤ R^3/8 :=
    hall i hi
  have h0 : (W.A^3) r r ≤ R^3/200 := by
    have hh := (W.mixLoop h (show 1 ≤ p-3 by omega)
      (by rwa [Nat.sub_add_cancel (show 3 ≤ p by omega)] : r ∈ W.N (p-3+3)) (by omega) hm).2
    change (W.A^3) r r ≤ W.s*(R^2/12) at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hs (sq_nonneg R)]
  have h1 : ∑ i ∈ U.erase r, (W.A^3) i i ≤ ∑ _i ∈ U.erase r, R^3/8 :=
    sum_le_sum fun i hi => (hu i (mem_erase.mp hi).2).2
  rw [sum_const,card_erase_of_mem hr,hc,nsmul_eq_mul] at h1
  norm_num at h1
  have h2 : ∑ i ∈ U, W.A i i ≤ ∑ _i ∈ U, W.s := sum_le_sum fun i hi => (hu i hi).1.le
  rw [sum_const,hc,nsmul_eq_mul] at h2
  norm_num at h2
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show Uᶜ.card = 2 by rw [card_compl,hc]; decide)
  have h3 := sum_add_sum_compl U fun i => W.A i i
  rw [he,sum_pair huv,W.tr] at h3
  have h4 := W.cutSpectral hx (hz x) hx' (rfl : ∑ i ∈ (univ.erase z).erase x, W.l i = R)
    (add_le_add (h.diag u) (h.diag v) |>.trans (le_of_eq (two_mul _).symm)) hR
    (by linarith only [hs,h2,h3])
  have h5 := W.triCut U
  rw [he,← add_sum_erase _ _ hr] at h5
  have hur : u ≠ r := fun e => mem_compl.mp (show u ∈ Uᶜ by rw [he]; simp) (e.symm ▸ hr)
  have hvr : v ≠ r := fun e => mem_compl.mp (show v ∈ Uᶜ by rw [he]; simp) (e.symm ▸ hr)
  linarith only [h0,h1,h4,h5,W.cutPair u v r huv hur hvr]

set_option maxHeartbeats 1200000 in
lemma forkEnd {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {r i e t x : Fin 6} (hie : i ≠ e) (hit : i ≠ t) (hix : i ≠ x)
    (het : e ≠ t) (hex : e ≠ x) (htx : t ≠ x)
    (h3 : W.N 3 = {r}) (h4 : W.N 4 = {i,e}) (h5 : W.N 5 = {t}) (h6 : W.N 6 = {x})
    (h7 : e ∈ W.N 7) (h8 : x ∈ W.N 8) (h2 : Disjoint (W.N 4) (W.N 2))
    (ht : t ∉ W.N 3) : False := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  have h := (W.duoAt hz hy hy').1
  have hr : 0 < R := h.pos
  have hi4 : i ∈ W.N 4 := by rw [h4]; simp
  have he4 : e ∈ W.N 4 := by rw [h4]; simp
  have ht5 : t ∈ W.N 5 := by rw [h5]; simp
  have hx6 : x ∈ W.N 6 := by rw [h6]; simp
  have hr3 : r ∈ W.N 3 := by rw [h3]; simp
  have hret : W.N 6 ⊆ W.N 8 := by rw [h6]; exact singleton_subset_iff.mpr h8
  refine W.shiftEither h h5 (J:=1) (.inl rfl) (by decide) (by decide) ?_ hret
  by_cases ht3 : (W.A^3) t t ≤ R^3/8
  case neg =>
    have hgain := W.bridgeGain hz hy hy' hs (m:=2) ht5 ht (le_of_not_ge ht3)
    exact le_trans (mul_le_mul_of_nonneg_right
      (show W.s*(R/6) ≤ W.s*R by linarith only [mul_pos W.hs hr]) (neg_pos.mpr (W.inN.mp ht5)).le) hgain.le
  let U : Finset (Fin 6) := {i,e,t,x}
  have hc : U.card = 4 := by simp [U,hie,hit,hix,het,hex,htx]
  have hec := W.cutRowBound hz hy hy' hs (i:=e) (Or.inr (Or.inl ⟨7,by decide,h7⟩))
  have hxc := W.cutRowBound hz hy hy' hs (i:=x) (Or.inr (Or.inl ⟨8,by decide,h8⟩))
  have hit2 := disjoint_left.mp h2 hi4
  have hid := W.fresh_lt (m:=2) hi4 hit2
  have htd := W.fresh_lt (m:=3) ht5 ht
  have hi3 : R^3/8 ≤ (W.A^3) i i := by
    by_contra! hh
    refine W.forkFour hz hy hy' hs hc ?_ (r:=x) (by simp [U]) (p:=6) (q:=8)
      (by decide) (by decide) hx6 h8
    intro a ha
    simp only [U,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨hid,hh.le⟩
    · exact hec
    · exact ⟨htd,ht3⟩
    exact hxc
  have hgi := W.bridgeGain hz hy hy' hs (m:=1) hi4 hit2 hi3
  have hsu : (∑ a ∈ U, W.A a a) ≤ 4*W.s := by
    simp [U,hie,hit,hix,het,hex,htx]
    linarith only [hid,htd,hec.1,hxc.1]
  have hrU : r ∈ Uᶜ := by
    have hri : r ≠ i := fun eq => W.near hr3 (eq.symm ▸ hi4)
    have hre : r ≠ e := fun eq => W.near hr3 (eq.symm ▸ he4)
    have hrt : r ≠ t := fun eq => ht (eq ▸ hr3)
    have hrx : r ≠ x := by
      intro eq
      subst r
      exact (W.inN.mp hr3).not_ge (no_third W.ha W.hd W.hl W.hs
        (W.inN.mp hx6) (W.inN.mp h8) (by decide) 3 (by decide) (by decide))
    simp [U,hri,hre,hrt,hrx]
  have hmass := sum_add_sum_compl U fun a => W.A a a
  rw [← add_sum_erase _ _ hrU,W.tr] at hmass
  have hcard : (Uᶜ.erase r).card = 1 := by rw [card_erase_of_mem hrU,card_compl,hc]; decide
  obtain ⟨v,hv⟩ := card_eq_one.mp hcard
  rw [hv,sum_singleton] at hmass
  have hs' : W.s ≤ 6/100*R := hs
  have hhigh : R/2 ≤ W.A r r := by linarith only [hmass,h.small,h.diag v,hsu,hs',hr]
  have hh := W.forkStart h (m:=2) hr3 hhigh (by linarith only [hs',hr]) h2
  refine W.forkPay h hie hix hex h3 h4 h5 h6 h7 h8 ?_ ?_
  · linarith only [hh]
  exact (mul_le_mul_of_nonneg_right (show W.s*(R/2) ≤ W.s*R by linarith only [mul_pos W.hs hr])
    (neg_pos.mpr (W.inN.mp hi4)).le).trans hgi.le

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 800000 in
lemma weighScalar {R s E F G a b c d e f X : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ 6/100*R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hE : 0 ≤ E) (hE' : 8*E ≤ 3*R^2) (hF : 0 ≤ F) (hF' : 16*F ≤ R^3)
    (hG : 0 ≤ G) (hG' : 256*G ≤ R^4)
    (hx : 0 < X) (hdr : X+d/2 ≤ s*c) (hbe : R^3/8*b ≤ e) (hcf : R^3/8*c ≤ f)
    (hsg : e-R*d+E*c-F*b+G*a ≤ 0 ∨ 0 ≤ f-R*e+E*d-F*c+G*b) :
    s*R*X < f-s*e-s^2*X := by
  have hde : R^2*d ≤ 96/100*f := by
    linarith only [mul_le_mul_of_nonneg_left hdr (sq_nonneg R),mul_nonneg (sq_nonneg R) hx.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' hc) (sq_nonneg R),hcf]
  have hef : R*e ≤ 2*f := by
    rcases hsg with h|h
    · have hh : e ≤ 2*(R*d) := by
        linarith only [h,hbe,mul_le_mul_of_nonneg_right hF' hb,mul_nonneg hE hc,mul_nonneg hG ha]
      linarith only [mul_le_mul_of_nonneg_left hh hr.le,hde,hf]
    linarith only [h,mul_le_mul_of_nonneg_right hE' hd,hde,mul_nonneg hF hc,
      mul_le_mul_of_nonneg_right hG' hb,mul_le_mul_of_nonneg_left hbe hr.le,hf]
  have hv : s*e ≤ 12/100*f := by
    linarith only [mul_le_mul_of_nonneg_right hs' he,hef]
  have hu : R^2*X ≤ 48/100*f := by
    linarith only [mul_le_mul_of_nonneg_left hdr (sq_nonneg R),mul_nonneg (sq_nonneg R) hd,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' hc) (sq_nonneg R),hcf]
  linarith only [hu,hv,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) hx.le,
    mul_le_mul_of_nonneg_right hs' (mul_nonneg hr.le hx.le),mul_pos (pow_pos hr 2) hx]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma weighGain {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i : Fin 6} {m : ℕ} (hi : i ∈ W.N (m+3)) (hm : 1 ≤ m)
    (h3 : (∑ i ∈ (univ.erase z).erase y, W.l i)^3/8 ≤ (W.A^3) i i) :
    W.s*(∑ i ∈ (univ.erase z).erase y, W.l i)*(-W.col8 (m+3) i) < W.col8 (m+5) i := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  let Y := fun n : ℕ => (W.A^n) i W.j
  have nn (k) : 0 ≤ Y k := powers_nn W.ha _ _ _
  have pair (m : ℕ) : W.col8 (m+1) i + W.s*W.col8 m i = Y (m+1) :=
    lev_pair W.hd W.hs (m+1) i W.j
  have hr : 0 < R := (W.duoAt hz hy hy').1.pos
  have hn : 0 < -W.col8 (m+3) i := neg_pos.mpr (W.inN.mp hi)
  change W.s ≤ 6/100*R at hs
  have push (n : ℕ) : R^3/8*Y n ≤ Y (n+3) := by
    refine (mul_le_mul_of_nonneg_right h3 (nn n)).trans ?_
    unfold Y
    rw [add_comm n 3,pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^3) i r*(W.A^n) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  have hprior : -W.col8 (m+1) i ≤ W.s*Y m := by
    by_cases h1 : i ∈ W.N (m+1)
    · obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm] at he
      subst m
      have hn0 : 0 ≤ W.col8 l i := no_third W.ha W.hd W.hl W.hs
        (W.inN.mp h1) (W.inN.mp hi) (by omega) l (by omega) (by omega)
      linarith only [pair (l+1),congrArg (fun x => W.s*x) (pair l),
        mul_nonneg (sq_nonneg W.s) hn0,nn (l+1+1)]
    exact (neg_nonpos.mpr (le_of_not_gt fun h => h1 (W.inN.mpr h))).trans (mul_nonneg W.hs.le (nn m))
  have hpay : 2*W.s^3*Y m ≤ Y (m+3) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (nn m)) (push m)
    linarith only [pow_le_pow_left₀ W.hs.le hs 3,pow_pos hr 3]
  let B := (univ.erase z).erase y
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hy]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht'⟩ := card_eq_four.mp hc
  have hne (i) (hi : i ∈ B) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have heq : W.l a+W.l b+W.l c+W.l d = R := by
    change _ = ∑ i ∈ B, W.l i
    rw [ht']; simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  let g := diff4 (W.l a) (W.l b) (W.l c) (W.l d) Y
  have step (k : ℕ) : 0 < g k → 0 < g (k+1) :=
    powerDiffStep8 W.ha W.hd W.hl i W.j a b c d z hab hac had hbc hbd hcd
      (hne a (by rw [ht']; simp)) (hne b (by rw [ht']; simp))
      (hne c (by rw [ht']; simp)) (hne d (by rw [ht']; simp)) hz k
  have hg : g m ≤ 0 ∨ 0 ≤ g (m+1) := (le_or_gt (g m) 0).imp_right fun h => (step m h).le
  have ha := W.hl a
  have hb := W.hl b
  have hc := W.hl c
  have hd := W.hl d
  obtain ⟨he,-⟩ := powerCubeCoeff ha hb hc hd
  obtain ⟨hf,hG⟩ := sym_bounds _ _ _ _ ha hb hc hd
  simp only [g,diff4_apply,heq] at hg
  rw [heq] at he hf hG
  refine lt_of_lt_of_le (weighScalar hr W.hs hs (nn m) (nn (m+1)) (nn (m+2)) (nn (m+3))
    (nn (m+4)) (nn (m+5)) (by unfold pairSum; positivity) he (by unfold cubicSum; positivity)
    hf (by positivity) hG hn ?_ (push (m+1)) (push (m+2)) hg) ?_
  · linarith only [pair (m+2),congrArg (fun x => W.s*x) (pair (m+1)),mul_le_mul_of_nonneg_left hprior (sq_nonneg W.s),hpay]
  linarith only [pair (m+4),congrArg (fun x => W.s*x) (pair (m+3))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

set_option maxHeartbeats 800000 in
lemma weighNet {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) {e : Fin 6} (he : ∀ i ∈ W.N (m+2), i ≠ e → i ∈ ({u,v,t} : Finset (Fin 6)))
    (ho : e ∉ ({u,v,t} : Finset (Fin 6))) :
    (W.s*R+((W.A^2) e e-W.A e e^2))*(-W.col8 (m+1) t) < W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  have hc : R ≤ W.A u u+W.A v v+W.A t t-ρ := by
    linarith only [D.spec.small,D.mass,D.spec.pos]
  have h3 : (∑ i ∈ ({u,v,t} : Finset (Fin 6)), W.A t i * W.col8 (m+2) i) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
    let B := ({u,v,t} : Finset (Fin 6))
    let f := fun i => W.A t i * W.col8 (m+2) i
    have ht : (∑ i, f i) = W.col8 (m+3) t := by
      unfold f col8
      conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    rw [← ht]
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm,← add_sum_erase univ f (mem_univ e)]
    refine add_le_add (le_refl _) ?_
    have hsub : B ⊆ univ.erase e := fun i hi => mem_erase.mpr ⟨fun h => ho (h ▸ hi),mem_univ _⟩
    refine sum_le_sum_of_subset_of_nonneg hsub fun i hi hi' =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => hi' (he i (W.inN.mpr hn) (mem_erase.mp hi).1))
  rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt,← add_assoc] at h3
  rw [add_mul]
  refine lt_of_lt_of_le (shiftKeepCoef (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v) (V:=-W.col8 (m+1) t)
    D.spec.pos.le (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
    (W.ha t t) W.hs ((W.ha _ _).trans (D.spec.diag t)) (neg_pos.mpr (W.inN.mp hn))
    (f:=W.A u t) (k:=W.A v t) (D.bridgeDet ho) D.coeff.1 hc D.coeff.2 ?_ ?_ ?_) h3
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly u
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly v
  simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using D.step hearly t

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma weighRow {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.A i i ≤ 6/100*(∑ j ∈ (univ.erase z).erase x, W.l j))
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : ∀ i ∈ W.N (m+2), i ≠ e → i ∈ Uᶜ) (ho : e ∈ U) {t : Fin 6} (hn : t ∈ W.N (m+1)) :
    (W.s*(∑ i ∈ (univ.erase z).erase x, W.l i)+((W.A^2) e e-W.A e e^2))*(-W.col8 (m+1) t) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have ht' := hearly (m+1) (by omega) (by omega) hn
  have hh : (Uᶜ.erase t).card = 2 := by
    rw [card_erase_of_mem ht',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hut : u ≠ t := (mem_erase.mp (show u ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have hvt : v ≠ t := (mem_erase.mp (show v ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have heq : Uᶜ = ({u,v,t} : Finset (Fin 6)) := by
    calc
      _ = insert t (Uᶜ.erase t) := (insert_erase ht').symm
      _ = _ := by rw [hpair]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have D : W.ShiftBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.shiftSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      intro i hi
      exact he i (by simpa using hi)
    rw [← heq,compl_compl]
    exact hcube
  refine (D.weighNet ?_ hn (by rw [← heq]; exact heq0) (by rw [← heq]; simpa using ho)).le
  rw [← heq]
  exact hearly

lemma weighLoss {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.A i i ≤ 6/100*(∑ j ∈ (univ.erase z).erase x, W.l j))
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    (hearly : ∀ k, 0 ≤ k → k ≤ 1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : ∀ i ∈ W.N 2, i ≠ e → i ∈ Uᶜ) (ho : e ∈ U) (hn : e ∈ W.N 2)
    (h13 : W.N 1 ⊆ W.N 3) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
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
  have hsum : (W.s*R+Q)*Z ≤ Q*Z := by
    have hle : Z ≤ ∑ i ∈ W.N 1, W.A e i*(-W.col8 1 i) := by
      simp_rw [mul_neg,sum_neg_distrib]
      exact neg_le_neg (W.forkSum (k:=1) (S:=W.N 1) (Subset.refl _) e)
    refine (mul_le_mul_of_nonneg_left hle hsQ).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ hZ.le)
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hl := W.weighRow hz hx hx' hs hc he hcube (m:=0) hearly heq0 ho hi
    have hh : (W.s*R+Q)*(-W.col8 1 i) ≤ W.A i e*Z := by
      unfold Q Z R
      norm_num only [Nat.zero_add] at hl
      have hneg : W.col8 3 i < 0 := W.inN.mp (h13 hi)
      linarith only [hl,hneg]
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha e i)]
  linarith only [hsum,mul_pos (mul_pos W.hs hr) hZ]

lemma weighEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i)
    (hearly : ∀ k, 0 ≤ k → k ≤ 1 → W.N k ⊆ Uᶜ)
    (heq0 : ∀ i ∈ W.N 2, i ≠ y → i ∈ Uᶜ) (hn : y ∈ W.N 2)
    (hcase : (∃ q, 6 ≤ q ∧ y ∈ W.N q) ∨ (W.N 6 ⊆ W.N 8 ∧ (W.N 4 = {y} ∨ W.N 5 = {y})))
    (h13 : W.N 1 ⊆ W.N 3) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have hy0 : y ∉ W.N 0 := fun hm => mem_compl.mp (hearly 0 le_rfl (by decide) hm) hy
  have hdiag (i) (hi : i ∈ U) : W.A i i ≤ 6/100*R := by
    refine le_trans ?_ (show W.s ≤ 6/100*R from hs)
    by_cases hi' : i = y
    · subst i
      exact (W.fresh_lt (m:=0) hn hy0).le
    exact (W.cutRowBound hz hx hx' hs (i:=i) (Or.inr (Or.inr (hd i hi hi')))).1.le
  have h1 : (W.A^3) y y ≤ R^3/8 := by
    rcases hcase with hq|⟨hret,hy4⟩
    · exact (W.cutRowBound hz hx hx' hs (i:=y) (Or.inr (Or.inl hq))).2
    by_contra h1
    have hs6 : W.s*(R/6) ≤ W.s*R := by linarith only [mul_pos W.hs hr]
    rcases hy4 with hn|hn
    · have hy' : y ∈ W.N 4 := by rw [hn]; simp
      have hg := W.weighGain hz hx hx' hs (m:=1) hy' le_rfl (le_of_not_ge h1)
      exact W.shiftEither h hn (J:=2) (Or.inr rfl) (by decide) (by decide)
        ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hy')).le).trans hg.le) hret
    have hy' : y ∈ W.N 5 := by rw [hn]; simp
    have hg := W.weighGain hz hx hx' hs (m:=2) hy' (by decide) (le_of_not_ge h1)
    exact W.shiftEither h hn (J:=1) (Or.inl rfl) (by decide) (by decide)
      ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hy')).le).trans hg.le) hret
  have hcube : (∑ i ∈ U, (W.A^3) i i) ≤ R^3/4 := by
    have h2 : (∑ i ∈ U.erase y, (W.A^3) i i) ≤ ∑ _i ∈ U.erase y, R^3/16 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,q,hp,hq,hi1,hi2⟩ := hd i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
      have hh := cube_cost W.ha W.hd W.hl W.hs i W.j hp hq (W.inN.mp hi1) (W.inN.mp hi2)
        a b c d hab hac had hbc hbd hcd
      change R = _ at hR
      rw [← hR] at hh
      linarith only [hh]
    rw [sum_const,card_erase_of_mem hy,hc,nsmul_eq_mul] at h2
    norm_num at h2
    rw [← add_sum_erase U _ hy]
    change _ ≤ R^3/4
    linarith only [h1,h2]
  exact W.weighLoss hz hx hx' hs hc hdiag hcube hearly heq0 hy hn h13

end NLA.Statements.MF15.Eight
