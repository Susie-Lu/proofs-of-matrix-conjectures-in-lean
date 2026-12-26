import MF15Proof.ExtraRecovery

/-! Propagate recovery when a later negative layer returns. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 800000 in
lemma surgeScalar {R E F G a b c d e f g : ℝ} (hr : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hE : 0 ≤ E) (hE' : 8*E ≤ 3*R^2) (hF : 0 ≤ F) (hF' : 16*F ≤ R^3)
    (hG : 0 ≤ G) (hG' : 256*G ≤ R^4)
    (hdr : d ≤ 6/100*R*c) (hbf : 2/5*R^4*b ≤ f) (hcf : 2/5*R^3*c ≤ f)
    (hcg : 2/5*R^4*c ≤ g)
    (hsg : (e-R*d+E*c-F*b+G*a ≤ 0 ∧ f-R*e+E*d-F*c+G*b ≤ 0) ∨
      (0 ≤ f-R*e+E*d-F*c+G*b ∧ 0 ≤ g-R*f+E*e-F*d+G*c)) :
    R*e ≤ 2*f ∧ R*f ≤ 2*g := by
  have hde : R^2*d ≤ 15/100*f := by
    linarith only [mul_le_mul_of_nonneg_left hdr (sq_nonneg R),hcf]
  have hfb : R*(F*b) ≤ 16/100*f := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF' hb) hr.le,hbf,hf]
  have hGb : G*b ≤ 1/100*f := by
    linarith only [mul_le_mul_of_nonneg_right hG' hb,hbf,hf]
  have hFc : F*c ≤ 16/100*f := by
    linarith only [mul_le_mul_of_nonneg_right hF' hc,hcf,hf]
  have hGc : G*c ≤ 1/100*g := by
    linarith only [mul_le_mul_of_nonneg_right hG' hc,hcg,hg]
  rcases hsg with ⟨h1,h2⟩|⟨h2,h3⟩
  · have h : R*e ≤ 31/100*f := by
      linarith only [mul_le_mul_of_nonneg_left h1 hr.le,hde,hfb,
        mul_nonneg hr.le (mul_nonneg hE hc),mul_nonneg hr.le (mul_nonneg hG ha)]
    have hz : f ≤ 0 := by linarith only [h,h2,hFc,mul_nonneg hE hd,mul_nonneg hG hb]
    constructor
    · linarith only [h,hf]
    linarith only [mul_le_mul_of_nonneg_left hz hr.le,hg]
  have hu : R*e ≤ 11/10*f := by
    linarith only [h2,mul_nonneg hF hc,mul_le_mul_of_nonneg_right hE' hd,hde,hGb,hf]
  constructor
  · linarith only [hu,hf]
  linarith only [h3,mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_right hE' he,
    mul_nonneg hF hd,hGc,hg]

lemma surgePay {R s X c f g e k l : ℝ} (hr : 0 < R) (hs : 0 < s)
    (hs' : s ≤ 6/100*R) (hx : 0 < X) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hxc : X ≤ s*c)
    (hcf : 2/5*R^3*c ≤ f) (hcg : 2/5*R^4*c ≤ g)
    (hef : R*e ≤ 2*f) (hfg : R*f ≤ 2*g)
    (hk : f-s*e-s^2*X ≤ k) (hl : g-s*f ≤ l) :
    4*R^2*X ≤ k ∧ 4*R^3*X ≤ l := by
  have h1 : s*e ≤ 12/100*f := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_left hef hs.le,mul_le_mul_of_nonneg_right hs' hf]
  have h2 : s*f ≤ 12/100*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' hf,hfg]
  have h3 := hxc.trans (mul_le_mul_of_nonneg_right hs' hc)
  constructor
  · linarith only [hk,h1,hcf,mul_le_mul_of_nonneg_left h3 (sq_nonneg R),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) hx.le,hf]
  linarith only [hl,h2,hcg,mul_le_mul_of_nonneg_left h3 (pow_nonneg hr.le 3),hg]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma surgeGain {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.cutRow r)
    (h4 : i ∈ W.N 4) (h2 : i ∉ W.N 2) :
    let R := ∑ i ∈ (univ.erase z).erase y, W.l i
    4*R^2*(-W.col8 4 i) ≤ W.col8 6 i ∧ 4*R^3*(-W.col8 4 i) ≤ W.col8 7 i := by
  intro R
  let Y := fun n : ℕ => (W.A^n) i W.j
  have nn (k) : 0 ≤ Y k := powers_nn W.ha _ _ _
  have pair (m : ℕ) : W.col8 (m+1) i + W.s*W.col8 m i = Y (m+1) :=
    lev_pair W.hd W.hs (m+1) i W.j
  have hr : 0 < R := (W.duoAt hz hy hy').1.pos
  have hn : 0 < -W.col8 4 i := neg_pos.mpr (W.inN.mp h4)
  have hn2 : 0 ≤ W.col8 2 i := le_of_not_gt fun hn => h2 (W.inN.mpr hn)
  have hn5 : 0 ≤ W.col8 5 i := le_of_not_gt fun hn => W.near h4 (W.inN.mpr hn)
  have hxc : -W.col8 4 i ≤ W.s*Y 3 := by
    linarith only [pair 3,congrArg (fun x => W.s*x) (pair 2),mul_nonneg (sq_nonneg W.s) hn2,nn 4]
  change W.s ≤ 6/100*R at hs
  have hdr : Y 4 ≤ 6/100*R*Y 3 := by
    linarith only [pair 3,congrArg (fun x => W.s*x) (pair 2),mul_nonneg (sq_nonneg W.s) hn2,
      hn,mul_le_mul_of_nonneg_right hs (nn 3)]
  obtain ⟨hu,hv,ht⟩ := W.deepCut hz hy hy' hs huv hui hvi (W.fresh_lt (m:=2) h4 h2).le hall
  change 2/5*R^3 < W.crossTri i u v at ht
  have hh3 : 2/5*R^3 ≤ (W.A^3) i i := by
    refine ht.le.trans (le_trans ?_ (lowThreeBound W.ha {u,v} i i))
    simp only [crossTri,lowThree,lowTwo,sum_pair huv]
    linarith only [mul_nonneg (W.ha i u) (mul_nonneg (W.ha u u) (W.ha u i)),
      mul_nonneg (W.ha i v) (mul_nonneg (W.ha v v) (W.ha v i))]
  have hh4 : 2/5*R^4 ≤ (W.A^4) i i := by
    linarith only [mul_lt_mul_of_pos_left ht hr,W.crossFourth hr.le huv hu hv i]
  have push {b : ℝ} {m : ℕ} (hb : b ≤ (W.A^m) i i) (n : ℕ) : b*Y n ≤ Y (m+n) := by
    refine (mul_le_mul_of_nonneg_right hb (nn n)).trans ?_
    unfold Y
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^m) i r*(W.A^n) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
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
  have hg : (g 1 ≤ 0 ∧ g 2 ≤ 0) ∨ (0 ≤ g 2 ∧ 0 ≤ g 3) := by
    rcases le_or_gt (g 2) 0 with h|h
    · exact .inl ⟨le_of_not_gt fun hh => h.not_gt (step 1 hh),h⟩
    exact .inr ⟨h.le,(step 2 h).le⟩
  have ha := W.hl a
  have hb := W.hl b
  have hc := W.hl c
  have hd := W.hl d
  obtain ⟨he,-⟩ := powerCubeCoeff ha hb hc hd
  obtain ⟨hf,hG⟩ := sym_bounds _ _ _ _ ha hb hc hd
  simp only [g,diff4_apply,heq] at hg
  rw [heq] at he hf hG
  obtain ⟨h56,h67⟩ := surgeScalar hr (nn 1) (nn 2) (nn 3) (nn 4) (nn 5) (nn 6) (nn 7)
    (by unfold pairSum; positivity) he (by unfold cubicSum; positivity) hf (by positivity) hG
    hdr (push hh4 2) (push hh3 3) (push hh4 3) hg
  refine surgePay hr W.hs hs hn (nn 3) (nn 6) (nn 7) hxc (push hh3 3) (push hh4 3) h56 h67 ?_ ?_
  · linarith only [pair 5,congrArg (fun x => W.s*x) (pair 4)]
  linarith only [pair 6,congrArg (fun x => W.s*x) (pair 5),mul_nonneg (sq_nonneg W.s) hn5]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ} {i : Fin 6}

lemma surgeLoss (hu : W.N 4 = {i}) (m : ℕ) (r : Fin 6) :
    -W.col8 (4+m) r ≤ (W.A^m) r i*(-W.col8 4 i) := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (W.A^m) r j*W.col8 4 j)
    (subset_univ {i}) (fun j _ hj => mul_nonneg (powers_nn W.ha _ _ _)
      (le_of_not_gt fun hn => hj (hu ▸ W.inN.mpr hn)))
  rw [sum_singleton,W.mixSum] at hh
  linarith only [hh]

lemma surgeSix (h : W.Spectral R ρ) (hs : W.s ≤ 6/100*R) (hu : W.N 4 = {i})
    (hg : 4*R^2*(-W.col8 4 i) ≤ W.col8 6 i) (hr : W.N 6 ⊆ W.N 8) : False := by
  have hp := h.pos
  let Y := fun r => (W.A^4) r W.j
  let g := fun r => -W.col8 6 r / Y r
  obtain ⟨r,h6,hm⟩ := exists_max_image (W.N 6) g ⟨W.v 6,W.v_in 6 (by decide)⟩
  let M := g r
  have hY (x) (hx : x ∈ W.N 6) :
      0 < Y x ∧ (W.A^6) x W.j ≤ W.s*(R/6)*Y x := by
    have hh := W.shortEntry h (L:=2) (p:=6) le_rfl (by decide) hx (hr hx)
    simpa [Y] using hh
  have hM : 0 < M := div_pos (neg_pos.mpr (W.inN.mp h6)) (hY r h6).1
  have hMr : M*Y r = -W.col8 6 r := div_mul_cancel₀ _ (hY r h6).1.ne'
  have non (x) : 0 ≤ W.col8 6 x+M*Y x := by
    by_cases hx : x ∈ W.N 6
    · have hh : -W.col8 6 x ≤ M*Y x := (div_le_iff₀ (hY x hx).1).mp (hm x hx)
      linarith only [hh]
    exact add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn))
      (mul_nonneg hM.le (powers_nn W.ha _ _ _))
  have hi : 0 < -W.col8 4 i := neg_pos.mpr (W.inN.mp (show i ∈ W.N 4 by rw [hu]; simp))
  have hcost : W.s*(R/6)*(-W.col8 4 i) ≤ W.col8 6 i := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hi.le) hg
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,sq_nonneg R]
  have hsum := single_le_sum (f:=fun x => (W.A^2) r x*(W.col8 6 x+M*Y x))
    (fun x _ => mul_nonneg (powers_nn W.ha _ _ _) (non x)) (mem_univ i)
  simp only [mul_add,sum_add_distrib,W.mixSum,mul_left_comm ((W.A^2) r _) M,← mul_sum] at hsum
  have he : ∑ x, (W.A^2) r x*Y x = (W.A^6) r W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add]
  rw [he] at hsum
  have hbound := mul_le_mul_of_nonneg_left (hY r h6).2 hM.le
  have hfirst := mul_le_mul_of_nonneg_left (W.surgeLoss hu 2 r) (mul_nonneg W.hs.le
    (show 0 ≤ R/6 by positivity))
  have hlast := mul_le_mul_of_nonneg_left hcost (powers_nn W.ha 2 r i)
  rw [show 4+2=6 by decide] at hfirst
  have hneg : W.col8 (6+2) r < 0 := W.inN.mp (hr h6)
  linarith only [hsum,hbound,hfirst,hlast,hneg,
    congrArg (fun x => W.s*(R/6)*x) hMr,
    mul_nonneg hM.le (mul_nonneg (powers_nn W.ha 2 r i) (show 0 ≤ Y i from powers_nn W.ha _ _ _))]

lemma surgeDebit (L : ℕ) (r : Fin 6) :
    0 ≤ W.col8 (5+L) r + ∑ x ∈ W.N 5, (W.A^L) r x*(-W.col8 5 x) := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (W.A^L) r j*W.col8 5 j)
    (subset_univ (W.N 5)) (fun j _ hj => mul_nonneg (powers_nn W.ha _ _ _)
      (le_of_not_gt fun hn => hj (W.inN.mpr hn)))
  rw [W.mixSum] at hh
  simp only [mul_neg,sum_neg_distrib]
  linarith only [hh]

lemma surgeCost (h : W.Spectral R ρ) (hu : W.N 4 = {i})
    {L : ℕ} (hg : 4*R^(L+1)*(-W.col8 4 i) ≤ W.col8 (5+L) i)
    {z : Fin 6} (hz : z ∈ W.N (5+(L+1))) :
    4*R^(L+1)*(-W.col8 5 z) < ∑ x ∈ W.N 5, (W.A^(L+1)) z x*(-W.col8 5 x) := by
  let D := fun r => ∑ x ∈ W.N 5, (W.A^L) r x*(-W.col8 5 x)
  have hd : 0 ≤ D i := sum_nonneg fun x hx =>
    mul_nonneg (powers_nn W.ha _ _ _) (neg_pos.mpr (W.inN.mp hx)).le
  have hsum := single_le_sum (f:=fun r => W.A z r*(W.col8 (5+L) r+D r))
    (fun r _ => mul_nonneg (W.ha _ _) (W.surgeDebit L r)) (mem_univ i)
  have he : ∑ r, W.A z r*W.col8 (5+L) r = W.col8 (5+(L+1)) z := by
    simpa only [pow_one,Nat.add_assoc] using W.mixSum (5+L) 1 z
  have he' : ∑ r, W.A z r*D r = ∑ x ∈ W.N 5, (W.A^(L+1)) z x*(-W.col8 5 x) := by
    unfold D
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [pow_succ' W.A L,Matrix.mul_apply,sum_mul,mul_assoc]
  simp only [mul_add,sum_add_distrib,he,he'] at hsum
  have hh := W.surgeLoss hu 1 z
  rw [pow_one,show 4+1=5 by decide] at hh
  have hp : 0 ≤ 4*R^(L+1) := by have := h.pos; positivity
  have hn : W.col8 (5+(L+1)) z < 0 := W.inN.mp hz
  linarith only [hn,hsum,mul_nonneg (W.ha z i) hd,mul_le_mul_of_nonneg_left hg (W.ha z i),
    mul_le_mul_of_nonneg_left hh hp]

lemma surgeSingle (h : W.Spectral R ρ) (hs : W.s ≤ 6/100*R) (hu : W.N 4 = {i})
    (hg : 4*R^2*(-W.col8 4 i) ≤ W.col8 6 i ∧ 4*R^3*(-W.col8 4 i) ≤ W.col8 7 i)
    {z : Fin 6} (hh : W.N 5 = {z}) (hz : z ∈ W.N 7 ∨ z ∈ W.N 8) : False := by
  have h5 : z ∈ W.N 5 := by rw [hh]; simp
  have hp : 0 < -W.col8 5 z := neg_pos.mpr (W.inN.mp h5)
  have hr := h.pos
  rcases hz with h7|h8
  · have he := W.surgeCost h hu (L:=1) hg.1 h7
    rw [hh,sum_singleton] at he
    have ht := (W.mixLoop h (m:=2) (by decide) h5 (by decide : 2+3<7) h7).1
    have hx : (W.A^2) z z ≤ 4*R^2 := by
      linarith only [ht,mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]
    exact he.not_ge (mul_le_mul_of_nonneg_right hx hp.le)
  have he := W.surgeCost h hu (L:=2) hg.2 h8
  rw [hh,sum_singleton] at he
  have ht := (W.mixLoop h (m:=2) (by decide) h5 (by decide : 2+3<8) h8).2
  have hx : (W.A^3) z z ≤ 4*R^3 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  exact he.not_ge (mul_le_mul_of_nonneg_right hx hp.le)

lemma surgeLoop (h : W.Spectral R ρ) {e : Fin 6} (h5 : e ∈ W.N 5) (h7 : e ∈ W.N 7) :
    (W.A^5) e e ≤ R^5/64 := by
  let f := fun k => lev W.S W.l W.s k e W.j
  have hnn (k) (hk : 1 ≤ k) (hk' : k ≤ 4) : 0 ≤ f k := by
    rw [← Nat.sub_add_cancel hk]
    exact no_third W.ha W.hd W.hl W.hs (W.inN.mp h5) (W.inN.mp h7)
      (by decide) _ (by omega) (by omega)
  obtain ⟨u,v,hne,hu⟩ := h.duo
  have step (k : ℕ) (hk : 2 ≤ k) (hk' : k < 5) : 2*f (k+1) ≤ R*f k := by
    have hh : f (k+1) ≤ (W.l u+W.l v)*f k :=
      pre_ratio W.ha W.hd W.hl W.hs (by decide : 3 ≤ 5) (by decide : 5 < 7) (W.inN.mp h5)
        (W.inN.mp h7) u v hne hk hk'
    linarith only [hh,mul_le_mul_of_nonneg_right hu (hnn k (by omega) (by omega))]
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hgap := (tight_local W.ha W.hd W.hl W.hs e W.j (by decide : 3 ≤ 5)
    (by decide : 5 < 7) (W.inN.mp h5) (W.inN.mp h7) a b c d hab hac had hbc hbd hcd).2.2.1
  rw [← hR] at hgap
  change 16*f 7 ≤ R^3*f 4 at hgap
  have h1 : 0 < (W.A^1) e W.j := (W.shortEntryAny h (L:=4) (p:=5) (by decide)
    (by decide) h5 (by decide : 5 < 7) h7).1
  have h2 : f 2 ≤ (W.A^1) e W.j := by
    unfold f
    linarith only [lev_pair W.hd W.hs 1 e W.j,
      mul_nonneg W.hs.le (show 0 ≤ lev W.S W.l W.s 1 e W.j from hnn 1 le_rfl (by decide))]
  have h6 : (W.A^6) e W.j ≤ f 7 := by
    have hn : lev W.S W.l W.s 6 e W.j < 0 := W.inN.mp h5
    unfold f
    linarith only [lev_pair W.hd W.hs 6 e W.j,mul_neg_of_pos_of_neg W.hs hn]
  have hr := h.pos
  apply le_of_mul_le_mul_right _ h1
  have hh : (W.A^5) e e*(W.A^1) e W.j ≤ (W.A^6) e W.j := by
    change _ ≤ (W.A^(5+1)) e W.j
    rw [pow_add W.A 5 1,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^5) e r*(W.A^1) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ e)
  linarith only [hh,h6,hgap,mul_le_mul_of_nonneg_left (step 3 (by decide) (by decide)) (pow_nonneg hr.le 3),
    mul_le_mul_of_nonneg_left (step 2 le_rfl (by decide)) (pow_nonneg hr.le 4),
    mul_le_mul_of_nonneg_left h2 (pow_nonneg hr.le 5)]

lemma surgeMixed (h : W.Spectral R ρ) (hs : W.s ≤ 6/100*R) (hu : W.N 4 = {i})
    (hg : 4*R^2*(-W.col8 4 i) ≤ W.col8 6 i ∧ 4*R^3*(-W.col8 4 i) ≤ W.col8 7 i)
    {e x : Fin 6} (hex : e ≠ x) (hh : W.N 5 = {e,x})
    (h7 : e ∈ W.N 7) (h8 : x ∈ W.N 8) : False := by
  have he : e ∈ W.N 5 := by rw [hh]; simp
  have hx : x ∈ W.N 5 := by rw [hh]; simp
  let E := -W.col8 5 e
  let X := -W.col8 5 x
  have hE : 0 < E := neg_pos.mpr (W.inN.mp he)
  have hX : 0 < X := neg_pos.mpr (W.inN.mp hx)
  have hr := h.pos
  have he' := W.surgeCost h hu (L:=1) hg.1 h7
  have hx' := W.surgeCost h hu (L:=2) hg.2 h8
  rw [hh,sum_pair hex,show 1+1=2 by decide] at he'
  rw [hh,sum_pair hex,show 2+1=3 by decide] at hx'
  have hb : (W.A^2) e e ≤ R^2 := by
    have ht := (W.mixLoop h (m:=2) (by decide) he (by decide : 2+3<7) h7).1
    linarith only [ht,mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]
  have hc : (W.A^3) x x ≤ R^3 := by
    have ht := (W.mixLoop h (m:=2) (by decide) hx (by decide : 2+3<8) h8).2
    linarith only [ht,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  have h1 : 3*R^2*E < (W.A^2) e x*X := by
    unfold E X at *
    linarith only [he',mul_le_mul_of_nonneg_right hb hE.le]
  have h2 : 3*R^3*X < (W.A^3) x e*E := by
    unfold E X at *
    linarith only [hx',mul_le_mul_of_nonneg_right hc hX.le]
  have h3 : (W.A^2) e x*(W.A^3) x e ≤ (W.A^5) e e := by
    rw [show 5=2+3 from rfl,pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^2) e r*(W.A^3) r e)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ x)
  have h4 : 3*R^2*E*(3*R^3*X) < (W.A^2) e x*X*((W.A^3) x e*E) :=
    (mul_lt_mul_of_pos_right h1 (by positivity : 0 < 3*R^3*X)).trans_le
      (mul_le_mul_of_nonneg_left h2.le (mul_nonneg (powers_nn W.ha _ _ _) hX.le))
  linarith only [h4,mul_le_mul_of_nonneg_right (h3.trans (W.surgeLoop h he h7)) (mul_pos hX hE).le,
    mul_pos (pow_pos hr 5) (mul_pos hE hX)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma surgeEnd {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i : Fin 6} (h4 : W.N 4 = {i}) (h2 : i ∉ W.N 2)
    {U : Finset (Fin 6)} (hc : U.card = 3) (hi : i ∉ U)
    (he : ∀ r ∈ U, W.cutRow r)
    (hret : W.N 6 ⊆ W.N 8 ∨ (∃ e, W.N 5 = {e} ∧ (e ∈ W.N 7 ∨ e ∈ W.N 8)) ∨
      (∃ e x, e ≠ x ∧ W.N 5 = {e,x} ∧ e ∈ W.N 7 ∧ x ∈ W.N 8)) : False := by
  have hi' : i ∈ Uᶜ := mem_compl.mpr hi
  have hh : (Uᶜ.erase i).card = 2 := by
    rw [card_erase_of_mem hi',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hui : u ≠ i := (mem_erase.mp (show u ∈ Uᶜ.erase i by rw [hpair]; simp)).1
  have hvi : v ≠ i := (mem_erase.mp (show v ∈ Uᶜ.erase i by rw [hpair]; simp)).1
  have hall (r) (hr : r ∉ ({u,v,i} : Finset (Fin 6))) : W.cutRow r := by
    apply he r
    by_contra hm
    have hr' : r ∈ Uᶜ.erase i := mem_erase.mpr ⟨fun e => hr (by simp [e]),mem_compl.mpr hm⟩
    rw [hpair] at hr'
    simp at hr' hr
    tauto
  have h := (W.duoAt hz hy hy').1
  have hg := W.surgeGain hz hy hy' hs huv hui hvi hall (by rw [h4]; simp) h2
  rcases hret with h6|⟨e,he,hq⟩|⟨e,x,hex,he,h7,h8⟩
  · exact W.surgeSix h hs h4 hg.1 h6
  · exact W.surgeSingle h hs h4 hg he hq
  exact W.surgeMixed h hs h4 hg hex he h7 h8

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 800000 in
lemma afterScalar {R E F G a b c d e f g : ℝ} (hr : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hE : 0 ≤ E) (hE' : 8*E ≤ 3*R^2) (hF : 0 ≤ F) (hF' : 16*F ≤ R^3)
    (hG : 0 ≤ G) (hG' : 256*G ≤ R^4)
    (hdr : d ≤ 7/100*R*c) (hbf : 3/10*R^4*b ≤ f) (hcf : 3/10*R^3*c ≤ f)
    (hcg : 3/10*R^4*c ≤ g)
    (hsg : (e-R*d+E*c-F*b+G*a ≤ 0 ∧ f-R*e+E*d-F*c+G*b ≤ 0) ∨
      (0 ≤ f-R*e+E*d-F*c+G*b ∧ 0 ≤ g-R*f+E*e-F*d+G*c)) :
    R*e ≤ 2*f ∧ R*f ≤ 2*g := by
  have hde : R^2*d ≤ 24/100*f := by
    linarith only [mul_le_mul_of_nonneg_left hdr (sq_nonneg R),hcf,hf]
  have hfb : R*(F*b) ≤ 21/100*f := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF' hb) hr.le,hbf,hf]
  have hGb : G*b ≤ 14/1000*f := by
    linarith only [mul_le_mul_of_nonneg_right hG' hb,hbf,hf]
  have hFc : F*c ≤ 21/100*f := by
    linarith only [mul_le_mul_of_nonneg_right hF' hc,hcf,hf]
  have hGc : G*c ≤ 14/1000*g := by
    linarith only [mul_le_mul_of_nonneg_right hG' hc,hcg,hg]
  rcases hsg with ⟨h1,h2⟩|⟨h2,h3⟩
  · have h : R*e ≤ 45/100*f := by
      linarith only [mul_le_mul_of_nonneg_left h1 hr.le,hde,hfb,
        mul_nonneg hr.le (mul_nonneg hE hc),mul_nonneg hr.le (mul_nonneg hG ha)]
    have hz : f ≤ 0 := by linarith only [h,h2,hFc,mul_nonneg hE hd,mul_nonneg hG hb]
    constructor
    · linarith only [h,hf]
    linarith only [mul_le_mul_of_nonneg_left hz hr.le,hg]
  have hu : R*e ≤ 112/100*f := by
    linarith only [h2,mul_nonneg hF hc,mul_le_mul_of_nonneg_right hE' hd,hde,hGb,hf]
  constructor
  · linarith only [hu,hf]
  linarith only [h3,mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_right hE' he,
    mul_nonneg hF hd,hGc,hg]

lemma afterPay {R s X c f g e k l : ℝ} (hr : 0 < R) (hs : 0 < s)
    (hs' : s ≤ 6/100*R) (hx : 0 < X) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hxc : X ≤ s*c)
    (hcf : 3/10*R^3*c ≤ f) (hcg : 3/10*R^4*c ≤ g)
    (hef : R*e ≤ 2*f) (hfg : R*f ≤ 2*g)
    (hk : f-s*e-s^2*X ≤ k) (hl : g-s*f ≤ l) :
    4*R^2*X ≤ k ∧ 4*R^3*X ≤ l := by
  have h1 : s*e ≤ 12/100*f := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_left hef hs.le,mul_le_mul_of_nonneg_right hs' hf]
  have h2 : s*f ≤ 12/100*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' hf,hfg]
  have h3 := hxc.trans (mul_le_mul_of_nonneg_right hs' hc)
  constructor
  · linarith only [hk,h1,hcf,mul_le_mul_of_nonneg_left h3 (sq_nonneg R),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 2) hx.le,hf]
  linarith only [hl,h2,hcg,mul_le_mul_of_nonneg_left h3 (pow_nonneg hr.le 3),hg]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

set_option maxHeartbeats 800000 in
lemma relaxedGain {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i : Fin 6} (h4 : i ∈ W.N 4)
    (h3 : 3/10*(∑ i ∈ (univ.erase z).erase y, W.l i)^3 ≤ (W.A^3) i i)
    (hfour : 3/10*(∑ i ∈ (univ.erase z).erase y, W.l i)^4 ≤ (W.A^4) i i) :
    let R := ∑ i ∈ (univ.erase z).erase y, W.l i
    4*R^2*(-W.col8 4 i) ≤ W.col8 6 i ∧ 4*R^3*(-W.col8 4 i) ≤ W.col8 7 i := by
  intro R
  let Y := fun n : ℕ => (W.A^n) i W.j
  have nn (k) : 0 ≤ Y k := powers_nn W.ha _ _ _
  have pair (m : ℕ) : W.col8 (m+1) i + W.s*W.col8 m i = Y (m+1) :=
    lev_pair W.hd W.hs (m+1) i W.j
  have hr : 0 < R := (W.duoAt hz hy hy').1.pos
  have hn : 0 < -W.col8 4 i := neg_pos.mpr (W.inN.mp h4)
  have hn5 : 0 ≤ W.col8 5 i := le_of_not_gt fun hn => W.near h4 (W.inN.mpr hn)
  change W.s ≤ 6/100*R at hs
  have hh3 : 3/10*R^3 ≤ (W.A^3) i i := h3
  have hh4 : 3/10*R^4 ≤ (W.A^4) i i := hfour
  have push {b : ℝ} {m : ℕ} (hb : b ≤ (W.A^m) i i) (n : ℕ) : b*Y n ≤ Y (m+n) := by
    refine (mul_le_mul_of_nonneg_right hb (nn n)).trans ?_
    unfold Y
    rw [pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^m) i r*(W.A^n) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  have hb4 : 2*W.s^3*Y 1 ≤ Y 4 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (nn 1)) (push hh3 1)
    linarith only [pow_le_pow_left₀ W.hs.le hs 3,pow_pos hr 3]
  have hb2 : -W.col8 2 i ≤ W.s*Y 1 := by
    by_cases h2 : i ∈ W.N 2
    · have hi : i ∉ W.N 0 := fun hn => (W.inN.mp hn).not_ge
        (no_third W.ha W.hd W.hl W.hs (W.inN.mp h2) (W.inN.mp h4) (by decide) 0 (by decide) (by decide))
      have hn0 : 0 ≤ W.col8 0 i := le_of_not_gt fun hn => hi (W.inN.mpr hn)
      linarith only [pair 1,congrArg (fun x => W.s*x) (pair 0),mul_nonneg (sq_nonneg W.s) hn0,nn 2]
    exact (neg_nonpos.mpr (le_of_not_gt fun hn => h2 (W.inN.mpr hn))).trans (mul_nonneg W.hs.le (nn 1))
  have hbase : -W.col8 4 i+Y 4/2 ≤ W.s*Y 3 := by
    linarith only [pair 3,congrArg (fun x => W.s*x) (pair 2),hb4,mul_le_mul_of_nonneg_left hb2 (sq_nonneg W.s)]
  have hxc : -W.col8 4 i ≤ W.s*Y 3 := by linarith only [hbase,nn 4]
  have hdr : Y 4 ≤ 7/100*R*Y 3 := by
    have hb : 7*W.s^3*Y 1 ≤ Y 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (nn 1)) (push hh3 1)
      linarith only [pow_le_pow_left₀ W.hs.le hs 3,pow_pos hr 3]
    linarith only [pair 3,congrArg (fun x => W.s*x) (pair 2),hb,mul_le_mul_of_nonneg_left hb2 (sq_nonneg W.s),
      hn,mul_le_mul_of_nonneg_right hs (nn 3)]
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
  have hg : (g 1 ≤ 0 ∧ g 2 ≤ 0) ∨ (0 ≤ g 2 ∧ 0 ≤ g 3) := by
    rcases le_or_gt (g 2) 0 with h|h
    · exact .inl ⟨le_of_not_gt fun hh => h.not_gt (step 1 hh),h⟩
    exact .inr ⟨h.le,(step 2 h).le⟩
  have ha := W.hl a
  have hb := W.hl b
  have hc := W.hl c
  have hd := W.hl d
  obtain ⟨he,-⟩ := powerCubeCoeff ha hb hc hd
  obtain ⟨hf,hG⟩ := sym_bounds _ _ _ _ ha hb hc hd
  simp only [g,diff4_apply,heq] at hg
  rw [heq] at he hf hG
  obtain ⟨h56,h67⟩ := afterScalar hr (nn 1) (nn 2) (nn 3) (nn 4) (nn 5) (nn 6) (nn 7)
    (by unfold pairSum; positivity) he (by unfold cubicSum; positivity) hf (by positivity) hG
    hdr (push hh4 2) (push hh3 3) (push hh4 3) hg
  refine afterPay hr W.hs hs hn (nn 3) (nn 6) (nn 7) hxc (push hh3 3) (push hh4 3) h56 h67 ?_ ?_
  · linarith only [pair 5,congrArg (fun x => W.s*x) (pair 4)]
  linarith only [pair 6,congrArg (fun x => W.s*x) (pair 5),mul_nonneg (sq_nonneg W.s) hn5]

set_option maxHeartbeats 800000 in
lemma afterGain {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i u v : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hall : ∀ r ∉ ({u,v,i} : Finset (Fin 6)), W.cutRow r)
    (h4 : i ∈ W.N 4) (h2 : i ∈ W.N 2) :
    let R := ∑ i ∈ (univ.erase z).erase y, W.l i
    4*R^2*(-W.col8 4 i) ≤ W.col8 6 i ∧ 4*R^3*(-W.col8 4 i) ≤ W.col8 7 i := by
  intro R
  have hr : 0 < R := (W.duoAt hz hy hy').1.pos
  have hi : i ∉ W.N 0 := fun hn => (W.inN.mp hn).not_ge
    (no_third W.ha W.hd W.hl W.hs (W.inN.mp h2) (W.inN.mp h4) (by decide) 0 (by decide) (by decide))
  obtain ⟨hu,hv,ht⟩ := W.deepCut hz hy hy' hs huv hui hvi (W.fresh_lt (m:=0) h2 hi).le hall
  change 2/5*R^3 < W.crossTri i u v at ht
  have hh3 : 2/5*R^3 ≤ (W.A^3) i i := by
    refine ht.le.trans (le_trans ?_ (lowThreeBound W.ha {u,v} i i))
    simp only [crossTri,lowThree,lowTwo,sum_pair huv]
    linarith only [mul_nonneg (W.ha i u) (mul_nonneg (W.ha u u) (W.ha u i)),
      mul_nonneg (W.ha i v) (mul_nonneg (W.ha v v) (W.ha v i))]
  have hh4 : 2/5*R^4 ≤ (W.A^4) i i := by
    linarith only [mul_lt_mul_of_pos_left ht hr,W.crossFourth hr.le huv hu hv i]
  exact W.relaxedGain hz hy hy' hs h4
    (show 3/10*R^3 ≤ (W.A^3) i i by linarith only [hh3,pow_pos hr 3])
    (show 3/10*R^4 ≤ (W.A^4) i i by linarith only [hh4,pow_pos hr 4])

lemma afterEnd {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i : Fin 6} (h4 : W.N 4 = {i})
    {U : Finset (Fin 6)} (hc : U.card = 3) (hi : i ∉ U)
    (he : ∀ r ∈ U, W.cutRow r)
    (hret : W.N 6 ⊆ W.N 8 ∨ (∃ e, W.N 5 = {e} ∧ (e ∈ W.N 7 ∨ e ∈ W.N 8)) ∨
      (∃ e x, e ≠ x ∧ W.N 5 = {e,x} ∧ e ∈ W.N 7 ∧ x ∈ W.N 8)) : False := by
  have hi' : i ∈ Uᶜ := mem_compl.mpr hi
  have hh : (Uᶜ.erase i).card = 2 := by
    rw [card_erase_of_mem hi',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hui : u ≠ i := (mem_erase.mp (show u ∈ Uᶜ.erase i by rw [hpair]; simp)).1
  have hvi : v ≠ i := (mem_erase.mp (show v ∈ Uᶜ.erase i by rw [hpair]; simp)).1
  have hall (r) (hr : r ∉ ({u,v,i} : Finset (Fin 6))) : W.cutRow r := by
    apply he r
    by_contra hm
    have hr' : r ∈ Uᶜ.erase i := mem_erase.mpr ⟨fun e => hr (by simp [e]),mem_compl.mpr hm⟩
    rw [hpair] at hr'
    simp at hr' hr
    tauto
  have h := (W.duoAt hz hy hy').1
  by_cases h2 : i ∈ W.N 2
  case neg => exact W.surgeEnd hz hy hy' hs h4 h2 hc hi he hret
  have hg := W.afterGain hz hy hy' hs huv hui hvi hall (by rw [h4]; simp) h2
  rcases hret with h6|⟨e,he,hq⟩|⟨e,x,hex,he,h7,h8⟩
  · exact W.surgeSix h hs h4 hg.1 h6
  · exact W.surgeSingle h hs h4 hg he hq
  exact W.surgeMixed h hs h4 hg hex he h7 h8

end NLA.Statements.MF15.Eight
