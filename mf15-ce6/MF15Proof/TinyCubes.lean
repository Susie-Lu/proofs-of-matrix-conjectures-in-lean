import MF15Proof.TwinReturns

/-! Show that too many rows with small cube moments are impossible. -/

namespace NLA.Statements.MF15
open Finset Matrix

lemma powerCubeCoeff {r t u v : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    8*pairSum r t u v ≤ 3*(r+t+u+v)^2 ∧
      6*cubicSum r t u v ≤ (r+t+u+v)*pairSum r t u v := by
  have tri (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      6*a*b*c ≤ a^2*(b+c)+b^2*(a+c)+c^2*(a+b) := by
    linarith only [mul_nonneg ha.le (sq_nonneg (b-c)),mul_nonneg hb.le (sq_nonneg (a-c)),
      mul_nonneg hc.le (sq_nonneg (a-b))]
  unfold cubicSum pairSum
  constructor
  · linarith only [sq_nonneg (r-t),sq_nonneg (r-u),sq_nonneg (r-v),
      sq_nonneg (t-u),sq_nonneg (t-v),sq_nonneg (u-v)]
  linarith only [tri r t u hr ht hu,tri r t v hr ht hv,tri r u v hr hu hv,tri t u v ht hu hv]

theorem powerCubeDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) (hdrop : (A^(m+6)) i j < s*(A^(m+5)) i j)
    (hs' : s ≤ (l a+l b+l c+l d)/5) :
    let R := l a+l b+l c+l d
    (A^3) i i ≤ min ((s+R/16)*R^2) (23/100*R^3) := by
  intro R
  let y := fun k => (A^k) i j
  let g := diff4 (l a) (l b) (l c) (l d) y
  have step (k) : 0 < g k → 0 < g (k+1) :=
    powerDiffStep8 ha hd hl i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu k
  have hsg : (g m ≤ 0 ∧ g (m+1) ≤ 0) ∨ (0 ≤ g (m+1) ∧ 0 ≤ g (m+2)) := by
    rcases le_or_gt (g (m+1)) 0 with h|h
    · exact .inl ⟨le_of_not_gt fun hh => h.not_gt (step m hh),h⟩
    exact .inr ⟨h.le,(step (m+1) h).le⟩
  simp only [g,diff4_apply] at hsg
  have h1 := hl a
  have h2 := hl b
  have h3 := hl c
  have h4 := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨he,hef⟩ := powerCubeCoeff h1 h2 h3 h4
  obtain ⟨hf,hg⟩ := sym_bounds _ _ _ _ h1 h2 h3 h4
  have non (n) : 0 ≤ y (m+n) := powers_nn ha _ _ _
  have push (k) : (A^3) i i * y (m+k) ≤ y (m+k+3) := by
    unfold y
    rw [Nat.add_comm (m+k) 3,pow_add A 3 (m+k),Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (A^3) i r*(A^(m+k)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  by_contra! hn
  have hB : s*R^2 ≤ (A^3) i i := by
    refine le_trans (le_min ?_ ?_) hn.le
    · linarith only [pow_pos hr 3]
    linarith only [mul_le_mul_of_nonneg_right (show s ≤ R/5 from hs') (sq_nonneg R),pow_pos hr 3]
  have hB' : R^3/16 ≤ (A^3) i i := by
    refine le_trans (le_min ?_ ?_) hn.le
    · linarith only [mul_nonneg hs.le (sq_nonneg R)]
    linarith only [pow_pos hr 3]
  refine cubeScalar8 hr hs hs' (by unfold pairSum; positivity) he
    (by unfold cubicSum; positivity) hf hef (by positivity) hg
    (non 0) (non 1) (non 2) (non 3) (non 4) (non 5) (non 6)
    (push 1) (push 2) (push 3) hdrop hsg hB hB' ?_
  rcases min_lt_iff.mp hn with h|h
  · left; linarith only [h]
  right; linarith only [h,pow_pos hr 3]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma freshCube {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    {i : Fin 6} {q : ℕ} (hq : 6 ≤ q) (hi : i ∈ W.N q) (h0 : i ∉ W.N (q-2))
    (hs : W.s ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)/5) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^3) i i ≤ min ((W.s+R/16)*R^2) (23/100*R^3) := by
  let B := (univ.erase z).erase x
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hx]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (i) (hi : i ∈ B) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hd := hn d (by rw [ht]; simp)
  let R := W.l a+W.l b+W.l c+W.l d
  have hEq : ∑ i ∈ B, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
  unfold B at hEq
  rw [hEq] at hs ⊢
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm 6 m] at hi h0
  have hprev : 0 ≤ lev W.S W.l W.s (m+5) i W.j :=
    le_of_not_gt fun hn => h0 (W.inN.mpr hn)
  refine powerCubeDrop W.ha W.hd W.hl W.hs i W.j a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz m ?_ hs
  linarith only [W.inN.mp hi,lev_pair W.hd W.hs (m+6) i W.j,
    congrArg (fun y => W.s*y) (lev_pair W.hd W.hs (m+5) i W.j),mul_nonneg (sq_nonneg W.s) hprev]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma fewScalar {R r x m T : ℝ} (hr : 87/100*R ≤ r) (hR : 0 < R) (hx : 0 ≤ x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    9/4*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 9/4*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxr hx) hR.le,
        mul_le_mul_of_nonneg_right hxr (sq_nonneg R),mul_le_mul_of_nonneg_right hr (sq_nonneg R),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hx) hR.le,mul_nonneg hx (sq_nonneg R),pow_pos hR 3]
    · rw [hm,min_eq_right h]
      have hx' := sub_nonneg.mpr h
      have hr' := sub_nonneg.mpr (h.trans hxr)
      linarith only [mul_nonneg (mul_nonneg hr' hx') hR.le,
        mul_nonneg hr' (sq_nonneg R),mul_nonneg hx' (sq_nonneg R),pow_pos hR 3]
  have hT : L ≤ T := ht
  have hq : 0 ≤ T^2+T*L+L^2-3*(r^2+x^2+m*R) := by
    linarith only [he,pow_le_pow_left₀ hL hT 2,mul_le_mul_of_nonneg_right hT hL]
  linarith only [hlow,mul_nonneg (sub_nonneg.mpr hT) hq]

variable (W : Eight)
lemma fewSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 87/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    9/4*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+82/100*R ≤ T := by linarith only [ht,hn]
  have hm : m ≤ W.l u := min_le_left _ _
  have hs : ∑ i ∈ B, (3*T*W.l i^2-2*W.l i^3) ≤ (3*T*m-2*m^2)*R := by
    rw [← he,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl : W.l i ≤ m := by
      refine le_min (hx i (mem_erase.mp hi).2) ?_
      rw [← he]
      exact single_le_sum (f:=W.l) (fun j _ => (W.hl j).le) hi
    have hd : 0 ≤ 3*T-2*(m+W.l i) := by
      linarith only [ht',hz,hm,hl,hR,W.hl u]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) (W.hl i).le]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  linarith only [hs,fewScalar hr hR (W.hl u).le hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure FewBlock (W : Eight) (R ρ : ℝ) (u v t : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  bound : 87/100*R ≤ ρ → ∀ T : ℝ, 1-18/100*R ≤ T →
    9/4*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace
  hs : W.s ≤ R/5
  huv : u ≠ v
  hut : u ≠ t
  hvt : v ≠ t
  low : W.A t t ≤ R/5
  early : ∀ k, k ≤ 1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6))
  budget : ∀ i ∉ ({u,v,t} : Finset (Fin 6)),
    W.A i i ≤ 6/100*R ∧ (W.A^3) i i ≤ R^3/8

namespace FewBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.FewBlock R ρ u v t)
include D

lemma card : ({u,v,t} : Finset (Fin 6))ᶜ.card = 3 := by
  rw [card_compl]
  simp [D.huv,D.hut,D.hvt]

lemma mass : 1-18/100*R ≤ W.A u u+W.A v v+W.A t t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, W.A i i ≤ ∑ _i ∈ Bᶜ, 6/100*R := by
    refine sum_le_sum fun i hi => ?_
    exact (D.budget i (mem_compl.mp hi)).1
  have ht := sum_add_sum_compl B (fun i => W.A i i)
  rw [W.tr] at ht
  unfold B at hh ht
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  simp only [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset (Fin 6))),sum_pair D.hvt] at ht
  linarith only [hh,ht,D.spec.pos]

lemma diag : 87/100*R ≤ W.A u u+W.A v v-ρ := by
  linarith only [D.mass,D.low,D.spec.small]

lemma pair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
  let r := 1-ρ
  have hr := D.spec.pos
  have hr0 : 5*R ≤ 4*r := D.spec.small
  have hl : 0 ≤ r-38/100*R := by linarith only [hr0,hr]
  have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
    have ht' : r-38/100*R ≤ W.A u u+W.A v v-ρ := by
      unfold r
      linarith only [D.mass,D.low]
    linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
  have hj := D.square
  unfold SquareBound at hj
  unfold r at hh
  linarith only [W.triSquare u v t D.huv D.hut D.hvt,hj,hh,sq_nonneg (W.A t t)]

lemma positive : 0 < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, (W.A^3) i i ≤ ∑ _i ∈ Bᶜ, R^3/8 := by
    refine sum_le_sum fun i hi => ?_
    exact (D.budget i (mem_compl.mp hi)).2
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hh hl
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hg := D.bound (by linarith only [D.diag,D.spec.diag u,D.spec.diag v]) _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t D.huv D.hut D.hvt) hp]

end FewBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace FewBlock
variable {W : Eight} {R ρ : ℝ} {t u v : Fin 6} (D : W.FewBlock R ρ u v t)
include D

lemma step (i : Fin 6) :
    -W.s*W.col8 1 i ≤ W.A i u*W.col8 1 u+(W.A i v*W.col8 1 v+W.A i t*W.col8 1 t) ∧
    W.A i u*W.col8 1 u+(W.A i v*W.col8 1 v+W.A i t*W.col8 1 t) ≤ W.col8 2 i := by
  rw [← sum_pair (f:=fun j => W.A i j*W.col8 1 j) D.hvt,
    ← sum_insert (f:=fun j => W.A i j*W.col8 1 j) (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _))]
  have hsum (k : ℕ) (hk : k ≤ 1) :
      (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A i j*W.col8 k j) ≤ W.col8 (k+1) i := by
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    exact D.early _ hk (W.inN.mpr hneg)
  refine ⟨?_,hsum 1 le_rfl⟩
  refine le_trans (mul_le_mul_of_nonpos_left (hsum 0 (by decide)) (neg_nonpos.mpr W.hs.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp : -W.s*W.col8 0 j ≤ W.col8 1 j := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 1 j W.j,powers_nn W.ha 1 j W.j]
  linarith only [mul_le_mul_of_nonneg_left hp (W.ha i j)]

lemma spare (hn : t ∈ W.N 1) : (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) ≤
      (ρ+W.s)*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) := by
  have hr := D.spec.pos
  have hd : 0 < W.A u u+W.A v v-ρ := lt_of_lt_of_le (by positivity) D.diag
  refine spareBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u) (W.ha u t)
    (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (neg_pos.mpr (W.inN.mp hn))
    hd (by linarith only [D.spec.diag u,D.spec.diag v,hd])
    (D.spec.diag u) (D.spec.diag v) (by linarith only [hd]) D.pair D.positive ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (D.step u).1
  · simpa [add_assoc] using (D.step u).2
  · simpa [add_assoc] using (D.step v).1
  · simpa [add_assoc] using (D.step v).2
  simpa [add_assoc] using (D.step t).1

lemma eff (hn : t ∈ W.N 1) (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    let a := W.A u u
    let c := W.A v v
    let b := W.A t t
    let p := W.A u v
    let w := W.A v u
    let f := W.A u t
    let k := W.A v t
    let g := W.A t u
    let l := W.A t v
    let s := W.s
    let d := a+c-ρ
    let h := c-p*w/(a+s)
    let j := k-w*f/(a+s)
    let U := -W.col8 1 u
    let V := -W.col8 1 t
    let Z := -W.col8 2 v
    d ≤ h ∧ h ≤ ρ ∧ ρ*d+l*k ≤ a*h ∧
    h*((s+b)*V+g*U) ≤ l*k*V ∧ d+s+b ≤ a ∧
    (h+s)*Z ≤ s*j*V ∧ (a*c-p*w+s*c)*U ≤ p*k*V := by
  have hm' (i) := D.step i
  have hr := D.spec.pos
  refine effective (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha v u) (W.ha u v)
    (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (show 0 < -W.col8 1 u from neg_pos.mpr (W.inN.mp hu1)) (show 0 < -W.col8 1 t from neg_pos.mpr (W.inN.mp hn))
    (D.spec.diag u) (D.spec.diag v) (lt_of_lt_of_le (by positivity) D.diag) D.pair ?_ ?_ (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

lemma pay (hn : t ∈ W.N 1) (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    let d := W.A u u+W.A v v-ρ
    W.s*d^2*(-W.col8 1 t)+W.s*d*(W.A t u*(-W.col8 1 u)) ≤
    W.A t u*(W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  intro d
  obtain ⟨hh,hh',hD,hK,-,hz,-⟩ := D.eff hn hu1 hv2
  have hr := D.spec.pos
  have hg := D.spare hn
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  refine spareFee (W.ha u u) (W.ha v u) (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs (show 0 < -W.col8 1 t from neg_pos.mpr (W.inN.mp hn)) (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) (by linarith only [D.hs,D.diag,hr])
    (by linarith only [D.spec.diag v]) D.positive hg ?_ (show W.s*(-W.col8 1 t) ≤ W.col8 2 t by unfold col8; linarith only [lev_pair W.hd W.hs 2 t W.j,powers_nn W.ha 2 t W.j])
    hh hh' hD ?_ (W.ha v t) hz
  · have hnn : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
      have hρ : 0 < ρ := by linarith only [D.spec.rho]
      linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag hρ.le,mul_pos hρ hr,
        mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
    unfold detOut
    linarith only [mul_nonneg hnn (W.ha t t)]
  have hp := (lt_of_lt_of_le (by positivity : 0 < 87/100*R) (D.diag.trans hh))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (add_nonneg W.hs.le (W.ha _ _)) (show 0 < -W.col8 1 t from neg_pos.mpr (W.inN.mp hn)).le)) hp.le).trans hK

end FewBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace FewBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.FewBlock R ρ u v t)
include D

lemma third (hn : t ∈ W.N 1) (hv : v ∈ W.N 2) :
    0 < W.col8 2 u ∧ (W.N 2 ⊆ ({u,v,t} : Finset _) → 0 < W.col8 3 t ∧ 0 ≤ W.col8 3 u) := by
  have hs := W.hs
  have hr := D.spec.pos
  have hd : 0 < W.A u u+W.A v v-ρ := lt_of_lt_of_le (by positivity) D.diag
  have hp : 0 < ρ := by linarith only [D.spec.rho]
  have ht : 0 < -W.col8 1 t := neg_pos.mpr (W.inN.mp hn)
  have hpos : 0 < W.A t u*W.col8 2 u+W.A t v*W.col8 2 v :=
    pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos (add_pos D.positive (mul_pos (add_pos hp hs) (mul_pos hs hd))) ht)
      (D.spare hn)) (add_pos hp hs).le
  have hu : 0 < W.col8 2 u :=
    pos_of_mul_pos_right (by linarith only [hpos,
      mul_nonpos_of_nonneg_of_nonpos (W.ha t v) (show W.col8 2 v ≤ 0 from (W.inN.mp hv).le)] :
      0 < W.A t u*W.col8 2 u) (W.ha t u)
  refine ⟨hu,?_⟩
  intro hsub
  have ht' : 0 ≤ W.col8 2 t := le_of_not_gt fun h => W.near hn (W.inN.mpr h)
  have he (i) :
      W.A i u*W.col8 2 u+W.A i v*W.col8 2 v+W.A i t*W.col8 2 t ≤ W.col8 3 i := by
    have hh : (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A i j*W.col8 2 j) ≤ W.col8 3 i := by
      unfold col8
      conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
      exact hsub (W.inN.mpr hneg)
    rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
    rwa [add_assoc]
  refine ⟨by linarith only [he t,hpos,mul_nonneg (W.ha t t) ht'],?_⟩
  by_contra! hneg
  have hu1 : u ∈ W.N 1 := by
    by_contra h1
    have hh := W.fresh_lt (m:=1) (W.inN.mpr hneg) h1
    linarith only [hh,D.diag,D.spec.diag v,D.hs,hr]
  have hv' : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu1)
  have hh := D.pay hn hu1 hv
  dsimp only at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (he u) (W.ha t u),
    mul_nonpos_of_nonneg_of_nonpos (W.ha t u) hneg.le,
    mul_pos (mul_pos hs (pow_pos hd 2)) ht,
    mul_nonneg (mul_pos hs hd).le (mul_nonneg (W.ha t u) hv'.le)]

end FewBlock
variable (W : Eight)

lemma fewBlockThird {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    {u v t : Fin 6} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    (ht : W.A t t ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)/5)
    (hearly : ∀ k, k ≤ 1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hB : ∀ i ∉ ({u,v,t} : Finset (Fin 6)),
      (∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q) ∨
      (∃ q, 6 ≤ q ∧ i ∈ W.N q ∧ i ∉ W.N (q-2)))
    (hn : t ∈ W.N 1) (hv : v ∈ W.N 2) :
    0 < W.col8 2 u ∧ (W.N 2 ⊆ ({u,v,t} : Finset _) → 0 < W.col8 3 t ∧ 0 ≤ W.col8 3 u) := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  change W.s ≤ 6/100*R at hs
  have hs' : W.s ≤ R/5 := by linarith only [hr,hs]
  have low (i : Fin 6) (q : ℕ) (hq : 2 ≤ q) (hi : i ∈ W.N q) (h0 : i ∉ W.N (q-2)) :
      W.A i i ≤ 6/100*R := by
    have hi' : i ∈ W.N (q-2+2) := by rwa [Nat.sub_add_cancel hq]
    exact (W.fresh_lt hi' h0).le.trans hs
  have D : W.FewBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.fewSpectral hx (hz x) hx' rfl hr h.pos hT,
      hs',huv,hut,hvt,ht,hearly,?_⟩
    intro i hi
    rcases hB i hi with ⟨p,q,hp,hq,hi,hj⟩|⟨q,hq,hi,h0⟩
    · have h0 : i ∉ W.N (p-2) := fun hn => (W.inN.mp hn).not_ge
        (no_third W.ha W.hd W.hl W.hs (W.inN.mp hi) (W.inN.mp hj) hq.ne (p-2) (by omega) (by omega))
      refine ⟨low i p (by omega) hi h0,?_⟩
      obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
      have hh := cube_cost W.ha W.hd W.hl W.hs i W.j hp hq
        (W.inN.mp hi) (W.inN.mp hj) a b c d hab hac had hbc hbd hcd
      rw [← hR] at hh
      change 16*(W.A^3) i i ≤ R^3 at hh
      change _ ≤ R^3/8
      linarith only [hh,pow_pos hr 3]
    refine ⟨low i q (by omega) hi h0,?_⟩
    have hh := (W.freshCube hz hx hq hi h0 hs').trans (min_le_left _ _)
    change (W.A^3) i i ≤ (W.s+R/16)*R^2 at hh
    change _ ≤ R^3/8
    linarith only [hh,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  exact D.third hn hv

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma cutScalar {R r x m T : ℝ} (hr : T ≤ 2*r) (hxt : R/4 ≤ x) (hR : 0 < R) (hx : 0 ≤ x)
    (_hxr : x ≤ r) (hm : m = min x R) (ht : r+x+76/100*R ≤ T) :
    228/100*R^3 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  let L := r+x+76/100*R
  have hp : 0 < r := by linarith only [ht,hr,hR,hx]
  have hz : 0 ≤ r-x-76/100*R := by linarith only [ht,hr]
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 228/100*R^3 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      have hy := sub_nonneg.mpr hxt
      linarith only [mul_nonneg (sq_nonneg (x-R/4)) hR.le,
        mul_nonneg (mul_nonneg hy hz) hR.le,mul_nonneg hy (sq_nonneg R),
        mul_nonneg hz (sq_nonneg R),pow_pos hR 3]
    · rw [hm,min_eq_right h]
      have hy := sub_nonneg.mpr h
      linarith only [mul_nonneg (sq_nonneg (x-R)) hR.le,
        mul_nonneg (mul_nonneg hy hz) hR.le,mul_nonneg hy (sq_nonneg R),
        mul_nonneg hz (sq_nonneg R),pow_pos hR 3]
  have hT : L ≤ T := ht
  have hq : 0 ≤ T^2+T*L+L^2-3*(r^2+x^2+m*R) := by
    linarith only [he,pow_le_pow_left₀ hL hT 2,mul_le_mul_of_nonneg_right hT hL]
  linarith only [hlow,mul_nonneg (sub_nonneg.mpr hT) hq]

variable (W : Eight)
lemma cutSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : T ≤ 2*W.l z) (hR : 0 < R)
    (ht : 1-24/100*R ≤ T) :
    228/100*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+76/100*R ≤ T := by linarith only [ht,hn]
  have hm : m ≤ W.l u := min_le_left _ _
  have hs : ∑ i ∈ B, (3*T*W.l i^2-2*W.l i^3) ≤ (3*T*m-2*m^2)*R := by
    rw [← he,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl : W.l i ≤ m := by
      refine le_min (hx i (mem_erase.mp hi).2) ?_
      rw [← he]
      exact single_le_sum (f:=W.l) (fun j _ => (W.hl j).le) hi
    have hd : 0 ≤ 3*T-2*(m+W.l i) := by
      linarith only [ht',hz,hm,hl,hR,W.hl u]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) (W.hl i).le]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  have hxt : R/4 ≤ W.l u := by
    have hh : ∑ i ∈ B, W.l i ≤ ∑ _i ∈ B, W.l u :=
      sum_le_sum fun i hi => hx i (mem_erase.mp hi).2
    unfold B at hh
    rw [he,sum_const,card_erase_of_mem hu,card_erase_of_mem (mem_univ z),nsmul_eq_mul] at hh
    norm_num at hh
    linarith only [hh]
  linarith only [hs,cutScalar hr hxt hR (W.hl u).le hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

theorem columnCubeDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) (hdrop : (A^(m+6)) i j < s*(A^(m+5)) i j)
    (hs' : s ≤ (l a+l b+l c+l d)/5) :
    let R := l a+l b+l c+l d
    (A^3) j j ≤ min ((s+R/16)*R^2) (23/100*R^3) := by
  intro R
  let y := fun k => (A^k) i j
  let g := diff4 (l a) (l b) (l c) (l d) y
  have step (k) : 0 < g k → 0 < g (k+1) :=
    powerDiffStep8 ha hd hl i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu k
  have hsg : (g m ≤ 0 ∧ g (m+1) ≤ 0) ∨ (0 ≤ g (m+1) ∧ 0 ≤ g (m+2)) := by
    rcases le_or_gt (g (m+1)) 0 with h|h
    · exact .inl ⟨le_of_not_gt fun hh => h.not_gt (step m hh),h⟩
    exact .inr ⟨h.le,(step (m+1) h).le⟩
  simp only [g,diff4_apply] at hsg
  have h1 := hl a
  have h2 := hl b
  have h3 := hl c
  have h4 := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨he,hef⟩ := powerCubeCoeff h1 h2 h3 h4
  obtain ⟨hf,hg⟩ := sym_bounds _ _ _ _ h1 h2 h3 h4
  have non (n) : 0 ≤ y (m+n) := powers_nn ha _ _ _
  have push (k) : (A^3) j j * y (m+k) ≤ y (m+k+3) := by
    unfold y
    rw [pow_add A (m+k) 3,Matrix.mul_apply,mul_comm]
    exact single_le_sum (f:=fun r => (A^(m+k)) i r*(A^3) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ j)
  by_contra! hn
  have hB : s*R^2 ≤ (A^3) j j := by
    refine le_trans (le_min ?_ ?_) hn.le
    · linarith only [pow_pos hr 3]
    linarith only [mul_le_mul_of_nonneg_right (show s ≤ R/5 from hs') (sq_nonneg R),pow_pos hr 3]
  have hB' : R^3/16 ≤ (A^3) j j := by
    refine le_trans (le_min ?_ ?_) hn.le
    · linarith only [mul_nonneg hs.le (sq_nonneg R)]
    linarith only [pow_pos hr 3]
  refine cubeScalar8 hr hs hs' (by unfold pairSum; positivity) he
    (by unfold cubicSum; positivity) hf hef (by positivity) hg
    (non 0) (non 1) (non 2) (non 3) (non 4) (non 5) (non 6)
    (push 1) (push 2) (push 3) hdrop hsg hB hB' ?_
  rcases min_lt_iff.mp hn with h|h
  · left; linarith only [h]
  right; linarith only [h,pow_pos hr 3]

end NLA.Statements.MF15
namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma freshColumnCube {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    {i : Fin 6} {q : ℕ} (hq : 6 ≤ q) (hi : i ∈ W.N q) (h0 : i ∉ W.N (q-2))
    (hs : W.s ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)/5) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^3) W.j W.j ≤ min ((W.s+R/16)*R^2) (23/100*R^3) := by
  let B := (univ.erase z).erase x
  have hc : B.card = 4 := by unfold B; rw [card_erase_of_mem hx]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (i) (hi : i ∈ B) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hd := hn d (by rw [ht]; simp)
  let R := W.l a+W.l b+W.l c+W.l d
  have hEq : ∑ i ∈ B, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
  unfold B at hEq
  rw [hEq] at hs ⊢
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm 6 m] at hi h0
  have hprev : 0 ≤ lev W.S W.l W.s (m+5) i W.j :=
    le_of_not_gt fun hn => h0 (W.inN.mpr hn)
  refine columnCubeDrop W.ha W.hd W.hl W.hs i W.j a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz m ?_ hs
  linarith only [W.inN.mp hi,lev_pair W.hd W.hs (m+6) i W.j,
    congrArg (fun y => W.s*y) (lev_pair W.hd W.hs (m+5) i W.j),mul_nonneg (sq_nonneg W.s) hprev]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def cutRow (i : Fin 6) : Prop :=
  i = W.j ∨ (∃ q, 6 ≤ q ∧ i ∈ W.N q) ∨ ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q

lemma cutRowBound {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {i : Fin 6} (hi : W.cutRow i) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    W.A i i < W.s ∧ (W.A^3) i i ≤ R^3/8 := by
  intro R
  have h := (W.duoAt hz hx hx').1
  have hr : 0 < R := h.pos
  change W.s ≤ 6/100*R at hs
  have hs' : W.s ≤ R/5 := by linarith only [hs,hr]
  have hu : min ((W.s+R/16)*R^2) (23/100*R^3) ≤ R^3/8 := by
    refine (min_le_left _ _).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  have twice {p q : ℕ} (hp : 3 ≤ p) (hq : p < q) (hi : i ∈ W.N p) (hj : i ∈ W.N q) :
      W.A i i < W.s ∧ (W.A^3) i i ≤ R^3/8 := by
    have h0 : i ∉ W.N (p-2) := fun hn => (W.inN.mp hn).not_ge
      (no_third W.ha W.hd W.hl W.hs (W.inN.mp hi) (W.inN.mp hj) hq.ne (p-2) (by omega) (by omega))
    have hi' : i ∈ W.N (p-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ p)]
    refine ⟨W.fresh_lt hi' h0,?_⟩
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs i W.j hp hq
      (W.inN.mp hi) (W.inN.mp hj) a b c d hab hac had hbc hbd hcd
    change R = _ at hR
    rw [← hR] at hh
    linarith only [hh,pow_pos hr 3]
  rcases hi with rfl|⟨q,hq,hi⟩|⟨p,q,hp,hq,hi,hj⟩
  · have fresh : ∃ q, 6 ≤ q ∧ W.v 8 ∈ W.N q ∧ W.v 8 ∉ W.N (q-2) := by
      by_cases h6 : W.v 8 ∈ W.N 6
      · exact ⟨6,le_rfl,h6,fun h4 => (W.inN.mp h4).not_ge (no_third W.ha W.hd W.hl W.hs
          (W.inN.mp h6) (W.neg 8 le_rfl) (by decide) 4 (by decide) (by decide))⟩
      exact ⟨8,by decide,W.v_in 8 le_rfl,h6⟩
    obtain ⟨q,hq,hn,h0⟩ := fresh
    have hn' : W.v 8 ∈ W.N (q-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ q)]
    have hd := (fresh_endpoints W.ha W.hd W.hs (W.inN.mp hn')
      (le_of_not_gt fun h' => h0 (W.inN.mpr h'))).2
    exact ⟨hd,(W.freshColumnCube hz hx hq hn h0 hs').trans hu⟩
  · by_cases h0 : i ∈ W.N (q-2)
    · exact twice (by omega) (by omega) h0 hi
    have hi' : i ∈ W.N (q-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ q)]
    exact ⟨W.fresh_lt hi' h0,(W.freshCube hz hx hq hi h0 hs').trans hu⟩
  exact twice hp hq hi hj

lemma cutPair (u v r : Fin 6) (hu : u ≠ v) (hv : u ≠ r) (hr : v ≠ r) :
    let T := W.A u u+W.A v v
    T^3-3*T*(W.A^2).trace+2*W.triSum {u,v} {u,v} {u,v} ≤ 0 := by
  intro T
  have h : W.A u u^2+W.A v v^2+2*(W.A u v*W.A v u) ≤ (W.A^2).trace := by
    linarith only [W.triSquare u v r hu hv hr,sq_nonneg (W.A r r),
      mul_nonneg (W.ha u r) (W.ha r u),mul_nonneg (W.ha v r) (W.ha r v)]
  simp only [triSum,sum_pair hu]
  unfold T
  linarith only [mul_le_mul_of_nonneg_left h (add_nonneg (W.ha u u) (W.ha v v))]

lemma cutFour {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 4) (hall : ∀ i ∈ U, W.cutRow i)
    {r : Fin 6} (hr : r ∈ U) {p q : ℕ} (hp : 4 ≤ p) (hpq : p < q)
    (hn : r ∈ W.N p) (hm : r ∈ W.N q) : False := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have hR : 0 < R := h.pos
  change W.s ≤ 6/100*R at hs
  have hu (i) (hi : i ∈ U) : W.A i i < W.s ∧ (W.A^3) i i ≤ R^3/8 :=
    W.cutRowBound hz hx hx' hs (hall i hi)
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

end NLA.Statements.MF15.Eight
