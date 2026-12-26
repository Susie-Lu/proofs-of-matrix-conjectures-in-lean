import MF15Proof.TripleShift

/-! Transfer recovery through a triple for a small shift.
Cross an intermediate singleton using a determinant bound. -/

namespace NLA.Statements.MF15.Eight

set_option maxHeartbeats 1000000 in
lemma thirdCoef {a p f w c k g l b s H J V X Y ρ E : ℝ}
    (ha : a ≤ ρ) (hc : c ≤ ρ) (hp : 0 ≤ p) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (_hb : 0 ≤ b) (hs : 0 < s) (hρ : 0 ≤ ρ) (hV : 0 < V)
    (hd : (ρ+s)*E < a*(c*b-k*l)-p*(w*b-k*g)+f*(w*l-c*g))
    (he : ρ*b ≤ a*c-p*w+b*(a+c)-g*f-l*k)
    (ht : 0 ≤ a+c-ρ)
    (hm : 0 ≤ a*c-p*w)
    (hu : -s*H ≤ a*H+p*J-f*V ∧ a*H+p*J-f*V ≤ X)
    (hv : -s*J ≤ w*H+c*J-k*V ∧ w*H+c*J-k*V ≤ Y)
    (hz : s*V ≤ g*H+l*J-b*V) :
    E*V < g*X+l*Y := by
  have h1 := add_nonneg (mul_nonneg (sub_nonneg.mpr hc) hg) (mul_nonneg hl hw)
  have h2 := add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hl) (mul_nonneg hg hp)
  have h3 := add_nonneg hm (mul_nonneg hs.le ht)
  have h4 := add_pos_of_nonneg_of_pos hρ hs
  refine lt_of_mul_lt_mul_left ?_ h4.le
  linarith only [mul_lt_mul_of_pos_right hd hV,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le) hV.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg s)) hV.le,
    mul_le_mul_of_nonneg_left hu.1 h1,mul_le_mul_of_nonneg_left hv.1 h2,
    mul_le_mul_of_nonneg_left hz h3,
    mul_le_mul_of_nonneg_left hu.2 (mul_nonneg h4.le hg),
    mul_le_mul_of_nonneg_left hv.2 (mul_nonneg h4.le hl)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma thirdDet
    (h : ∀ T : ℝ, 1-18/100*R ≤ T →
      156/100*R^3+ρ*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace)
    (hs : W.s ≤ 6/100*R) :
    (ρ+W.s)*(R^2/6) < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh := D.cube
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hl
  have hg := h _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t D.huv D.hut D.hvt) hp,
    mul_le_mul_of_nonneg_right hs (sq_nonneg R)]

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma loopRetain {d : ℝ} {k : ℕ} {i : Fin 6} (hd : 0 ≤ d) (hb : d ≤ W.A i i)
    (hn : 0 ≤ W.col8 k i) :
    (d-W.s)*W.col8 (k+1) i ≤ W.col8 (k+2) i := by
  have hh : d*(W.A^(k+1)) i W.j ≤ (W.A^(k+2)) i W.j := by
    refine (mul_le_mul_of_nonneg_right hb (powers_nn W.ha _ _ _)).trans ?_
    conv_rhs => rw [pow_succ', Matrix.mul_apply]
    exact single_le_sum (f:=fun j => W.A i j*(W.A^(k+1)) j W.j)
      (fun j _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  have h1 : W.col8 (k+1) i+W.s*W.col8 k i = (W.A^(k+1)) i W.j :=
    lev_pair W.hd W.hs (k+1) i W.j
  have h2 : W.col8 (k+2) i+W.s*W.col8 (k+1) i = (W.A^(k+2)) i W.j :=
    lev_pair W.hd W.hs (k+2) i W.j
  have hle : W.col8 (k+1) i ≤ (W.A^(k+1)) i W.j := by
    linarith only [h1,mul_nonneg W.hs.le hn]
  linarith only [hh,h2,mul_le_mul_of_nonneg_left hle hd]

namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D
end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 800000 in
lemma shiftGapThree (h : W.Spectral R ρ) {t : Fin 6}
    {k : ℕ} (h2 : W.N k = {t}) {J : ℕ} (hj : J = 1 ∨ J = 2)
    (hp' : 3 < k+J) (hm' : k+J ≤ 5)
    (hgain : W.s*(R^2/12)*(-W.col8 k t) ≤ W.col8 (k+3) t)
    (hret : W.N (k+J) ⊆ W.N (k+J+3)) : False := by
  let p := k+J
  have hp : 3 < p := by unfold p; omega
  have hm : p ≤ 8 := by unfold p; omega
  have hne : (W.N p).Nonempty := ⟨_,W.v_in p hm⟩
  let Y := fun i => (W.A^(p-3)) i W.j
  have hb (i) (hi : i ∈ W.N p) : 0 < Y i ∧ (W.A^p) i W.j ≤ W.s*(R^2/12)*Y i := by
    have hh := W.shortEntry h (L:=3) (by decide) hp hi (hret hi)
    rw [show R*(R/2)^((3:ℕ)-2)/6=R^2/12 by norm_num; ring] at hh
    exact hh
  obtain ⟨r,hr,hmax⟩ := exists_max_image (W.N p) (fun i => -W.col8 p i/Y i) hne
  let M := -W.col8 p r/Y r
  have hM : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hr)) (hb r hr).1
  have heq : M*Y r = -W.col8 p r := div_mul_cancel₀ _ (hb r hr).1.ne'
  have hpos (i) : 0 ≤ W.col8 p i+M*Y i := by
    by_cases hi : i ∈ W.N p
    · have hd : -W.col8 p i/Y i ≤ M := hmax i hi
      linarith only [(div_le_iff₀ (hb i hi).1).mp hd]
    exact add_nonneg (le_of_not_gt fun hn => hi (W.inN.mpr hn))
      (mul_nonneg hM.le (powers_nn W.ha _ _ _))
  have h4 (i) : 0 ≤ W.col8 (k+3) i+M*(W.A^k) i W.j := by
    have hn : 0 ≤ ∑ j, (W.A^(k+3-p)) i j*(W.col8 p j+M*Y j) := sum_nonneg
      fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (hpos j)
    unfold Y at hn
    simp_rw [mul_add,mul_left_comm ((W.A^(k+3-p)) i _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show p+(k+3-p)=k+3 by unfold p; omega,
      show k+3-p+(p-3)=k by unfold p; omega] at hn
    exact hn
  have hl : (W.A^J) r t*W.col8 k t ≤ W.col8 p r := by
    have hh : (∑ j ∈ ({t} : Finset (Fin 6)), (W.A^J) r j*W.col8 k j) ≤ W.col8 p r := by
      rw [show W.col8 p r = _ from (W.mixSum k J r).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hj ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using hh
  let F := fun i => (W.A^J) r i*(W.col8 (k+3) i+M*(W.A^k) i W.j)
  have hsum : F t ≤ ∑ i, F i := single_le_sum (f:=F)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (h4 i)) (mem_univ t)
  have he : ∑ i, F i = W.col8 (p+3) r+M*(W.A^p) r W.j := by
    unfold F
    simp_rw [mul_add,mul_left_comm ((W.A^J) r _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show k+3+J=p+3 by unfold p; omega,
      show J+k=p by unfold p; omega]
  rw [he] at hsum
  have hneg : W.col8 (p+3) r < 0 := W.inN.mp (hret hr)
  have hs := W.hs
  have hR := h.pos
  have hz : 0 ≤ W.s*(R^2/12) := by positivity
  unfold F at hsum
  linarith only [hsum,hneg,mul_le_mul_of_nonneg_left (hb r hr).2 hM.le,
    congrArg (fun x => W.s*(R^2/12)*x) heq,mul_le_mul_of_nonneg_left hl hz,
    mul_le_mul_of_nonneg_left hgain (powers_nn W.ha J r t),
    mul_nonneg (powers_nn W.ha J r t) (mul_nonneg hM.le (powers_nn W.ha k t W.j))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

set_option maxHeartbeats 800000 in
lemma riseNet {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) {e : Fin 6} (he : W.N (m+2) = {e}) :
    W.s*R*(-W.col8 (m+1) t) < W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  have hc : R ≤ W.A u u+W.A v v+W.A t t-ρ := by
    linarith only [D.spec.small,D.mass,D.spec.pos]
  have h3 : (∑ i ∈ ({u,v,t} : Finset (Fin 6)), W.A t i * W.col8 (m+2) i) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
    let B := ({u,v,t} : Finset (Fin 6))
    let f := fun i => W.A t i * W.col8 (m+2) i
    have hle : ∑ i ∈ B, f i ≤ ∑ i ∈ B.erase e, f i := by
      by_cases h : e ∈ B
      · have hn : W.col8 (m+2) e < 0 := W.inN.mp (show e ∈ W.N (m+2) by rw [he]; simp)
        rw [← add_sum_erase B f h]
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (W.ha t e) hn.le)
      rw [erase_eq_of_notMem h]
    have ht : (∑ i, f i) = W.col8 (m+3) t := by
      unfold f col8
      conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    rw [← ht]
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm,← add_sum_erase univ f (mem_univ e)]
    refine add_le_add (le_refl _) (hle.trans ?_)
    refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase e (subset_univ B)) fun i hi _ =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => ?_)
    have hm := W.inN.mpr hn
    rw [he,mem_singleton] at hm
    exact (mem_erase.mp hi).1 hm
  rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt,← add_assoc] at h3
  refine lt_of_lt_of_le (shiftCofactor (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v) (V:=-W.col8 (m+1) t)
    D.spec.pos.le (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
    (W.ha t t) W.hs ((W.ha _ _).trans (D.spec.diag t)) (neg_pos.mpr (W.inN.mp hn))
    (f:=W.A u t) (k:=W.A v t) D.positive D.coeff.1 hc D.coeff.2 ?_ ?_ ?_) h3
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly u
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly v
  simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using D.step hearly t

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma shiftNet {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : W.N (m+2) = {e}) (t : Fin 6) :
    W.s*(∑ i ∈ (univ.erase z).erase x, W.l i)*(-W.col8 (m+1) t) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  by_cases hn : t ∈ W.N (m+1)
  case neg =>
    have hh : 0 ≤ W.col8 (m+1) t := le_of_not_gt fun hneg => hn (W.inN.mpr hneg)
    have ht : W.A t e*W.col8 (m+2) e ≤ W.col8 (m+3) t := W.chainSingle heq0 t
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg W.hs.le hr.le)
      (neg_nonpos.mpr hh)) (sub_nonneg.mpr ht)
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
      exact (W.cutRowBound hz hx hx' hs (he i (by simpa using hi))).1.le.trans hs
    rw [← heq,compl_compl]
    exact hcube
  refine (D.riseNet ?_ hn heq0).le
  rw [← heq]
  exact hearly

lemma shiftRelay {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : W.N (m+2) = {e})
    {q : ℕ} (hp : 2 < m+2) (hq : m+2 < q) (heq : e ∈ W.N q) :
    W.s*((∑ i ∈ (univ.erase z).erase x, W.l i)/6)*(-W.col8 (m+2) e) < W.col8 (m+4) e ∧
    ∀ J : ℕ, (J = 1 ∨ J = 2) → m+2+J ≤ 6 →
      ¬ W.N (m+2+J) ⊆ W.N (m+2+J+2) := by
  have h := (W.duoAt hz hx hx').1
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have hn : e ∈ W.N (m+2) := by rw [heq0]; simp
  have hX : 0 < -W.col8 (m+2) e := neg_pos.mpr (W.inN.mp hn)
  have hd : (W.A^2) e e ≤ W.s*(R/6) := by
    have hy := W.shortEntryAny h (L:=2) le_rfl hp hn hq heq
    refine le_of_mul_le_mul_right ?_ hy.1
    have hh := single_le_sum (f:=fun i => (W.A^2) e i*(W.A^(m+2-2)) i W.j)
      (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ e)
    rw [← Matrix.mul_apply,← pow_add,show 2+(m+2-2)=m+2 by omega] at hh
    simpa only [Nat.sub_self,pow_zero,mul_one] using hh.trans hy.2
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (W.shiftNet hz hx hx' hs hc he hcube hearly heq0 i) (W.ha e i))
  have hv (k : ℕ) : ∑ i, W.A e i*W.col8 k i = W.col8 (k+1) e := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
  have ha : ∑ i, W.A e i*W.A i e = (W.A^2) e e := by rw [sq,Matrix.mul_apply]
  change (∑ i, W.A e i*(W.s*R*(-W.col8 (m+1) i))) ≤
    ∑ i, W.A e i*(W.col8 (m+3) i-W.A i e*W.col8 (m+2) e) at hsum
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (W.A e _) (W.s*R),
    ← mul_assoc (W.A e _) (W.A _ e),← mul_sum,← sum_mul,mul_neg,sum_neg_distrib,hv,ha] at hsum
  have hg : W.s*(R/6)*(-W.col8 (m+2) e) < W.col8 (m+4) e := by
    linarith only [hsum,mul_le_mul_of_nonneg_right hd hX.le,mul_pos (mul_pos W.hs hr) hX]
  exact ⟨hg,fun J hJ hm => W.shiftEither h heq0 hJ (by omega) hm hg.le⟩

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 800000 in
lemma bridgeScalar {R s E F G a b c d e f X : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ 6/100*R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hE : 0 ≤ E) (hE' : 8*E ≤ 3*R^2) (hF : 0 ≤ F) (hF' : 16*F ≤ R^3)
    (hG : 0 ≤ G) (hG' : 256*G ≤ R^4)
    (hx : 0 < X) (hdr : X+d ≤ s*c) (hbe : R^3/8*b ≤ e) (hcf : R^3/8*c ≤ f)
    (hsg : e-R*d+E*c-F*b+G*a ≤ 0 ∨ 0 ≤ f-R*e+E*d-F*c+G*b) :
    s*R*X < f-s*e-s^2*X := by
  have hde : R^2*d ≤ 48/100*f := by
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
lemma bridgeGain {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i : Fin 6} {m : ℕ} (hi : i ∈ W.N (m+3)) (h0 : i ∉ W.N (m+1))
    (h3 : (∑ i ∈ (univ.erase z).erase y, W.l i)^3/8 ≤ (W.A^3) i i) :
    W.s*(∑ i ∈ (univ.erase z).erase y, W.l i)*(-W.col8 (m+3) i) < W.col8 (m+5) i := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  let Y := fun n : ℕ => (W.A^n) i W.j
  have nn (k) : 0 ≤ Y k := powers_nn W.ha _ _ _
  have pair (m : ℕ) : W.col8 (m+1) i + W.s*W.col8 m i = Y (m+1) :=
    lev_pair W.hd W.hs (m+1) i W.j
  have hr : 0 < R := (W.duoAt hz hy hy').1.pos
  have hn : 0 < -W.col8 (m+3) i := neg_pos.mpr (W.inN.mp hi)
  have hn0 : 0 ≤ W.col8 (m+1) i := le_of_not_gt fun hn => h0 (W.inN.mpr hn)
  change W.s ≤ 6/100*R at hs
  have push (n : ℕ) : R^3/8*Y n ≤ Y (n+3) := by
    refine (mul_le_mul_of_nonneg_right h3 (nn n)).trans ?_
    unfold Y
    rw [add_comm n 3,pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^3) i r*(W.A^n) r W.j)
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
  have hg : g m ≤ 0 ∨ 0 ≤ g (m+1) := (le_or_gt (g m) 0).imp_right fun h => (step m h).le
  have ha := W.hl a
  have hb := W.hl b
  have hc := W.hl c
  have hd := W.hl d
  obtain ⟨he,-⟩ := powerCubeCoeff ha hb hc hd
  obtain ⟨hf,hG⟩ := sym_bounds _ _ _ _ ha hb hc hd
  simp only [g,diff4_apply,heq] at hg
  rw [heq] at he hf hG
  refine lt_of_lt_of_le (bridgeScalar hr W.hs hs (nn m) (nn (m+1)) (nn (m+2)) (nn (m+3))
    (nn (m+4)) (nn (m+5)) (by unfold pairSum; positivity) he (by unfold cubicSum; positivity)
    hf (by positivity) hG hn ?_ (push (m+1)) (push (m+2)) hg) ?_
  · linarith only [pair (m+2),congrArg (fun x => W.s*x) (pair (m+1)),mul_nonneg (sq_nonneg W.s) hn0]
  linarith only [pair (m+4),congrArg (fun x => W.s*x) (pair (m+3))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma bridgeSquare {e : Fin 6} (he : e ∉ ({u,v,t} : Finset (Fin 6))) :
    W.A u u^2 + W.A v v^2 + W.A t t^2 +
      2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u) +
      2*((W.A^2) e e-W.A e e^2) ≤ (W.A^2).trace := by
  let B : Finset (Fin 6) := {u,v,t}
  let S := univ.erase e
  let f := fun (i j : Fin 6) => W.A i j*W.A j i
  have hx (i j) : 0 ≤ f i j := mul_nonneg (W.ha _ _) (W.ha _ _)
  have hB : B ⊆ S := fun i hi => mem_erase.mpr ⟨fun h => he (h ▸ hi),mem_univ _⟩
  have hle : ∑ i ∈ B, ∑ j ∈ B, f i j ≤ ∑ i ∈ S, ∑ j ∈ S, f i j := by
    refine le_trans (sum_le_sum (s:=B) (fun i _ =>
      sum_le_sum_of_subset_of_nonneg (f:=f i) hB (fun j _ _ => hx i j))) ?_
    exact sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => sum_nonneg fun j _ => hx i j)
  have htr : (W.A^2).trace = (W.A^2) e e + (∑ i ∈ S, f e i) + ∑ i ∈ S, ∑ j ∈ S, f i j := by
    change ∑ i, (W.A^2) i i = _
    rw [← add_sum_erase univ _ (mem_univ e),add_assoc,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sq,Matrix.mul_apply,← add_sum_erase univ _ (mem_univ e)]
    unfold f S
    rw [mul_comm (W.A e i)]
  have heq : (W.A^2) e e = W.A e e^2 + ∑ i ∈ S, f e i := by
    rw [sq,Matrix.mul_apply,← add_sum_erase univ _ (mem_univ e),sq]
  have hform : (∑ i ∈ B, ∑ j ∈ B, f i j) = W.A u u^2 + W.A v v^2 + W.A t t^2 +
      2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u) := by
    simp [B,f,D.huv,D.hut,D.hvt]
    ring
  linarith only [hform,heq,htr,hle,sq_nonneg (W.A e e)]

lemma bridgeDet {e : Fin 6} (he : e ∉ ({u,v,t} : Finset (Fin 6))) :
    (ρ+W.s)*((W.A^2) e e-W.A e e^2) < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh := D.cube
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hl
  have hg := D.bound D.top _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hx : 0 ≤ W.A u u+W.A v v+W.A t t-(ρ+W.s) := by
    linarith only [D.mass,D.hs,D.spec.pos,D.spec.small]
  have hQ : 0 ≤ ((W.A^2) e e-W.A e e^2) := by
    rw [sq,Matrix.mul_apply,sq]
    exact sub_nonneg.mpr (single_le_sum (f:=fun j => W.A e j*W.A j e)
      (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ e))
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left (D.bridgeSquare he) hp,mul_nonneg hx hQ]

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

set_option maxHeartbeats 800000 in
lemma bridgeNet {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) {e : Fin 6} (he : W.N (m+2) = {e})
    (ho : e ∉ ({u,v,t} : Finset (Fin 6))) :
    (W.s*R+((W.A^2) e e-W.A e e^2))*(-W.col8 (m+1) t) < W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  have hc : R ≤ W.A u u+W.A v v+W.A t t-ρ := by
    linarith only [D.spec.small,D.mass,D.spec.pos]
  have h3 : (∑ i ∈ ({u,v,t} : Finset (Fin 6)), W.A t i * W.col8 (m+2) i) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
    let B := ({u,v,t} : Finset (Fin 6))
    let f := fun i => W.A t i * W.col8 (m+2) i
    have hle : ∑ i ∈ B, f i ≤ ∑ i ∈ B.erase e, f i := by
      by_cases h : e ∈ B
      · have hn : W.col8 (m+2) e < 0 := W.inN.mp (show e ∈ W.N (m+2) by rw [he]; simp)
        rw [← add_sum_erase B f h]
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (W.ha t e) hn.le)
      rw [erase_eq_of_notMem h]
    have ht : (∑ i, f i) = W.col8 (m+3) t := by
      unfold f col8
      conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    rw [← ht]
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm,← add_sum_erase univ f (mem_univ e)]
    refine add_le_add (le_refl _) (hle.trans ?_)
    refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase e (subset_univ B)) fun i hi _ =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hn => ?_)
    have hm := W.inN.mpr hn
    rw [he,mem_singleton] at hm
    exact (mem_erase.mp hi).1 hm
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

lemma bridgeRow {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.A i i ≤ 6/100*(∑ j ∈ (univ.erase z).erase x, W.l j))
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : W.N (m+2) = {e}) (ho : e ∈ U) (t : Fin 6) :
    (W.s*(∑ i ∈ (univ.erase z).erase x, W.l i)+((W.A^2) e e-W.A e e^2))*(-W.col8 (m+1) t) ≤ W.col8 (m+3) t - W.A t e*W.col8 (m+2) e := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  by_cases hn : t ∈ W.N (m+1)
  case neg =>
    have hh : 0 ≤ W.col8 (m+1) t := le_of_not_gt fun hneg => hn (W.inN.mpr hneg)
    have ht : W.A t e*W.col8 (m+2) e ≤ W.col8 (m+3) t := W.chainSingle heq0 t
    have hQ : 0 ≤ ((W.A^2) e e-W.A e e^2) := by
      rw [sq,Matrix.mul_apply,sq]
      exact sub_nonneg.mpr (single_le_sum (f:=fun j => W.A e j*W.A j e)
        (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ e))
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (add_nonneg (mul_nonneg W.hs.le hr.le) hQ)
      (neg_nonpos.mpr hh)) (sub_nonneg.mpr ht)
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
  refine (D.bridgeNet ?_ hn heq0 (by rw [← heq]; simpa using ho)).le
  rw [← heq]
  exact hearly

lemma bridgeRelay {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.A i i ≤ 6/100*(∑ j ∈ (univ.erase z).erase x, W.l j))
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (heq0 : W.N (m+2) = {e})
    (ho : e ∈ U) (hee : W.A e e ≤ W.s) :
    W.s*((∑ i ∈ (univ.erase z).erase x, W.l i)/6)*(-W.col8 (m+2) e) < W.col8 (m+4) e ∧
    ∀ J : ℕ, (J = 1 ∨ J = 2) → m+2+J ≤ 6 →
      ¬ W.N (m+2+J) ⊆ W.N (m+2+J+2) := by
  have h := (W.duoAt hz hx hx').1
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have hn : e ∈ W.N (m+2) := by rw [heq0]; simp
  have hX : 0 < -W.col8 (m+2) e := neg_pos.mpr (W.inN.mp hn)
  have hd : W.A e e^2 ≤ W.s*(6/100*R) := by
    rw [sq]
    exact mul_le_mul hee (he e ho) (W.ha _ _) W.hs.le
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (W.bridgeRow hz hx hx' hs hc he hcube hearly heq0 ho i) (W.ha e i))
  have hv (k : ℕ) : ∑ i, W.A e i*W.col8 k i = W.col8 (k+1) e := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
  have ha : ∑ i, W.A e i*W.A i e = (W.A^2) e e := by rw [sq,Matrix.mul_apply]
  change (∑ i, W.A e i*((W.s*R+((W.A^2) e e-W.A e e^2))*(-W.col8 (m+1) i))) ≤
    ∑ i, W.A e i*(W.col8 (m+3) i-W.A i e*W.col8 (m+2) e) at hsum
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (W.A e _) (W.s*R+((W.A^2) e e-W.A e e^2)),
    ← mul_assoc (W.A e _) (W.A _ e),← mul_sum,← sum_mul,mul_neg,sum_neg_distrib,hv,ha] at hsum
  have hg : W.s*(R/6)*(-W.col8 (m+2) e) < W.col8 (m+4) e := by
    linarith only [hsum,mul_le_mul_of_nonneg_right hd hX.le,mul_pos (mul_pos W.hs hr) hX]
  exact ⟨hg,fun J hJ hm => W.shiftEither h heq0 hJ (by omega) hm hg.le⟩

lemma bridgeEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i)
    (hearly : ∀ k, 2 ≤ k → k ≤ 3 → W.N k ⊆ Uᶜ)
    {e : Fin 6} (he : e ∈ U) (h4 : W.N 4 = {e})
    (hy4 : W.N 4 = {y} ∨ W.N 5 = {y})
    (hret : W.N 6 ⊆ W.N 8) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  have ht (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 3) : y ∉ W.N k :=
    fun hm => mem_compl.mp (hearly k hk hk' hm) hy
  have ht4 : e ∈ W.N 4 := by rw [h4]; simp
  have he2 : e ∉ W.N 2 := fun hm => mem_compl.mp (hearly 2 le_rfl (by decide) hm) he
  have hs6 : W.s*(R/6) ≤ W.s*R := by linarith only [mul_pos W.hs hr]
  by_cases h1 : (W.A^3) y y ≤ R^3/8
  case neg =>
    rcases hy4 with hn|hn
    · have hy' : y ∈ W.N 4 := by rw [hn]; simp
      have hg := W.bridgeGain hz hx hx' hs (m:=1) hy' (ht 2 le_rfl (by decide)) (le_of_not_ge h1)
      exact W.shiftEither h hn (J:=2) (Or.inr rfl) (by decide) (by decide)
        ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hy')).le).trans hg.le) hret
    have hy' : y ∈ W.N 5 := by rw [hn]; simp
    have hg := W.bridgeGain hz hx hx' hs (m:=2) hy' (ht 3 (by decide) le_rfl) (le_of_not_ge h1)
    exact W.shiftEither h hn (J:=1) (Or.inl rfl) (by decide) (by decide)
      ((mul_le_mul_of_nonneg_right hs6 (neg_pos.mpr (W.inN.mp hy')).le).trans hg.le) hret
  have hdiag (i) (hi : i ∈ U) : W.A i i ≤ 6/100*R := by
    refine le_trans ?_ (show W.s ≤ 6/100*R from hs)
    by_cases hi' : i = y
    · subst i
      rcases hy4 with hn|hn
      · exact (W.fresh_lt (m:=2) (by rw [hn]; simp) (ht 2 le_rfl (by decide))).le
      exact (W.fresh_lt (m:=3) (by rw [hn]; simp) (ht 3 (by decide) le_rfl)).le
    exact (W.cutRowBound hz hx hx' hs (i:=i) (Or.inr (Or.inr (hd i hi hi')))).1.le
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
  exact (W.bridgeRelay hz hx hx' hs hc hdiag hcube (m:=2) hearly h4 he
    (W.fresh_lt (m:=2) ht4 he2).le).2 2 (Or.inr rfl) (by decide) hret

end NLA.Statements.MF15.Eight
