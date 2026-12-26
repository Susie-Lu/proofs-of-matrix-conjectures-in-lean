import MF15Proof.SmallReturns

/-! Use the two-row determinant when one additional row dips early. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma smallCube (h : W.Spectral R ρ)  (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1) :
    6*(∑ i ∈ W.innerSet t, (W.A^3) i i) ≤ 22/10*R^3 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have h2 := W.v_in 2 (by decide)
  have hi : W.v 2 ∈ W.innerSet t :=
    mem_erase.mpr ⟨fun e => W.near hn (e ▸ h2), mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)⟩
  have hy : (∑ i ∈ (W.innerSet t).erase (W.v 2), (W.A^3) i i) ≤
      ∑ _i ∈ (W.innerSet t).erase (W.v 2), R^3/16 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hb ht hn hi
    have ha' : a ≠ 2 := by rintro rfl; exact hne ea.symm
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hR⟩ := h.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs i W.j (p:=a) (by omega) hab
      (W.inN.mp (ea ▸ W.v_in a (by omega))) (W.inN.mp (eb ▸ W.v_in b hb))
      x y z w hxy hxz hxw hyz hyw hzw
    rw [← hR] at hh
    linarith only [hh]
  have hb' : (W.innerSet t).card = 3 := by rw [innerSet,card_erase_of_mem ht,hb]
  rw [sum_const,card_erase_of_mem hi,hb',nsmul_eq_mul] at hy
  norm_num at hy
  rw [← add_sum_erase _ _ hi]
  linarith only [hy,hx,pow_nonneg h.pos.le 3]

lemma smallDet (h : W.Spectral R ρ)  (hd : W.InnerBound R ρ)
    (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2) :
    0 < W.detOut u v t ∧ 1-18/100*R ≤ W.A u u+W.A v v+W.A t t ∧ W.A t t ≤ 36/100*R := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  obtain ⟨hmass,hb'⟩ := W.innerMass h hq hm he ht hn
  rw [he'] at hmass
  simp [huv,hut,hvt,← add_assoc] at hmass
  rw [← sub_le_iff_le_add] at hmass
  refine ⟨?_,hmass,hb'⟩
  have hg := hd ((W.highOutside h le_rfl hq hm he hb hu).trans (h.diag u)) _ hmass
  have hl := W.triCut (W.innerSet t)
  rw [he'] at hl
  have ha := W.smallCube h hx hq hm he ht hn
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,ha,W.triFormula u v t huv hut hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t huv hut hvt) hp]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma spareBlock {a c b p q f k g l s U H V R ρ X Z : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hs : 0 < s) (hv : 0 < V)
    (hr : 0 < R) (hρ : 89/100*R ≤ ρ)
    (ha' : a ≤ ρ) (hc' : c ≤ ρ) (hdiag : 89/100*R ≤ a+c-ρ)
    (hd : ρ*(a+c-ρ) ≤ a*c-p*q-g*f-l*k)
    (_ht : 0 < a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g))
    (h0 : -s*U ≤ a*U+p*H+f*(-V)) (h1 : a*U+p*H+f*(-V) ≤ X)
    (h2 : -s*H ≤ q*U+c*H+k*(-V)) (h3 : q*U+c*H+k*(-V) ≤ Z)
    (h4 : -s*(-V) ≤ g*U+l*H+b*(-V)) :
    (a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g)+(ρ+s)*(s*(a+c-ρ)))*V ≤ (ρ+s)*(g*X+l*Z) := by
  have hr' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd' : 0 ≤ a*c-p*q := by
    linarith only [hd,mul_nonneg hg hf,mul_nonneg hl hk,mul_le_mul_of_nonneg_left hdiag hr'.le,mul_pos hr' hr]
  let T := a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g)
  have h5 : T*V+s*(a*c-p*q-g*f-l*k)*V + s*(g*a*U+l*c*H) ≤ g*(c+s)*X+l*(a+s)*Z := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left h4 hd',
      mul_le_mul_of_nonneg_left h0 (mul_nonneg hl hq),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hg hp),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hg (add_nonneg hc hs.le)),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hl (add_nonneg ha hs.le))]
  have h6 : T*V+s*(a*c-p*q-g*f-l*k)*V + s*(a+c-ρ)*(s*V) ≤ (ρ+s)*(g*X+l*Z) := by
    have hpos : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hdiag
    have hh : s*V ≤ g*U+l*H := by linarith only [h4,mul_nonneg hb hv.le]
    linarith only [h5,mul_le_mul_of_nonneg_left (h0.trans h1) (mul_nonneg hg (sub_nonneg.mpr hc')),
      mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hl (sub_nonneg.mpr ha')),
      mul_le_mul_of_nonneg_left hh (mul_nonneg hs.le hpos)]
  unfold T at h6
  linarith only [h6,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hs.le) hv.le]

variable (W : Eight) {R ρ : ℝ}

lemma spareGain (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
     (hd : W.InnerBound R ρ)
    (hx : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    : (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) ≤
      (ρ+W.s)*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  have hm' (i) := W.innerStep hb ht hn i
  simp only [he',sum_insert (show u ∉ ({v,t} : Finset _) by simp [huv,hut]),
    sum_pair hvt] at hm'
  have hdiag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
    have hout : (W.suffix 2)ᶜ = {u,v} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
        (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
      rw [card_compl,hb,card_pair huv]; decide
    have hsum := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
    rw [hout,sum_pair huv,W.tr] at hsum
    have hr := h.pos
    have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
      by_contra! hh
      linarith only [h.thin 2 q le_rfl hq hm he,
        pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
    linarith only [hsum,(W.suffix_cost 2).trans hl.le,h.small]
  have hpair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
    let r := 1-ρ
    have hr := h.pos
    have hr0 : 5*R ≤ 4*r := h.small
    have ht' : r-36/100*R ≤ W.A u u+W.A v v-ρ := by
      have hx := W.innerMass h hq hm he ht hn
      have hx' := W.triMass h hq hm he ht hn
      rw [he'] at hx'
      simp [huv,hut,hvt] at hx'
      unfold r
      linarith only [hx',hx.2]
    have hl : 0 ≤ r-36/100*R := by linarith only [hr0,hr]
    have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
      linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
    unfold SquareBound at hj
    unfold r at hh
    linarith only [W.triSquare u v t huv hut hvt,hj,hh,sq_nonneg (W.A t t)]
  refine spareBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u) (W.ha u t)
    (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (neg_pos.mpr (W.inN.mp hn))
    h.pos ((W.highOutside h le_rfl hq hm he hb hu).trans (h.diag u))
    (h.diag u) (h.diag v) hdiag hpair
    (W.smallDet h hd hx hq hm he ht hn huv hu hv).1 ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' u).2
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem spareLocal {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := fun m => lev S l s m i j
    let R := l a+l b+l c+l d
    3/10 * R ≤ s →
    6*f p ≤ R*(121/100*f (p-1)) ∧ 16*(-f (p+1)) ≤ R^2*(121/100*f (p-1)) ∧ 16*f (p+2) ≤ R^3*(121/100*f (p-1)) ∧ 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(121/100*f (p-1)) := by
  intro f R hshift
  apply relaxDrop ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (121/100)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 16*s)]
  linarith only [hshift,hs]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} (D : W.Small R ρ 4)
include D

lemma spareCost (hs : 3/10*R ≤ W.s) :
    (W.A^2) (W.v 2) (W.v 2) ≤ 26/100*R^2 ∧ (W.A^3) (W.v 2) (W.v 2) ≤ 76/1000*R^3 := by
  let i := W.v 2
  let f := fun m => lev W.S W.l W.s m i W.j
  have hh : f 5 < 0 := W.inN.mp (show W.v 2 ∈ W.N 4 from D.he ▸ W.v_in 4 (by decide))
  have hn : f 3 < 0 := W.neg 2 (by decide)
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := D.h.quart
  obtain ⟨h1,-,h3,-⟩ := spareLocal W.ha W.hd W.hl W.hs i W.j (p:=2) (q:=4) le_rfl (by decide)
    hn hh a b c d hab hac had hbc hbd hcd (hR ▸ hs)
  rw [← hR] at h1 h3
  change 6*f 2 ≤ R*(121/100*f 1) at h1
  change 16*f 4 ≤ R^3*(121/100*f 1) at h3
  have pair (m) : f (m+1)+W.s*f m = (W.A^m) i W.j := lev_pair W.hd W.hs m i W.j
  have h2 : 0 < f 2 := pos_of_mul_pos_right
    (by linarith only [hn,pair 2,powers_nn W.ha 2 i W.j] : 0 < W.s*f 2) W.hs.le
  have h0 : 0 < f 1 := pos_of_mul_pos_right
    (by linarith only [h1,h2] : 0 < R*f 1) D.h.pos.le
  have hp := single_le_sum (f:=fun r => (W.A^3) i r*(W.A^1) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add] at hp
  have hx : W.s*f 1 ≤ (W.A^1) i W.j := by linarith only [pair 1,h2]
  constructor
  · have hp' := single_le_sum (f:=fun r => (W.A^2) i r*(W.A^1) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
    rw [← Matrix.mul_apply,← pow_add] at hp'
    change (W.A^2) i i ≤ _
    apply le_of_mul_le_mul_right _ (mul_pos W.hs h0)
    linarith only [hp',mul_le_mul_of_nonneg_left hx (powers_nn W.ha 2 i i),hn,pair 3,
      mul_neg_of_pos_of_neg W.hs hn,h3,mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg R) h0.le),
      mul_pos (pow_pos D.h.pos 3) h0]
  change (W.A^3) i i ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos W.hs h0)
  linarith only [hp,mul_pos W.hs (mul_pos (pow_pos D.h.pos 3) h0),mul_le_mul_of_nonneg_left hx (powers_nn W.ha 3 i i),hh,pair 4,
    mul_le_mul_of_nonneg_left h3 W.hs.le]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

lemma spareFee {a c p w f k g l s Z V X Y U ρ T : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l) (hf : 0 ≤ f)
    (hs : 0 < s) (hv : 0 < V) (hZ : 0 < Z)
    (hd : s ≤ a+c-ρ) (hda : a+c-ρ ≤ a)
    (ht : 0 < T) (hgain : (T+(ρ+s)*(s*(a+c-ρ)))*V ≤ (ρ+s)*(g*X+l*(-Z)))
    (hB : (g*p*k+l*w*f)-c*(g*f)-a*(l*k) ≤ T)
    (hy : s*V ≤ Y)
    (hh : a+c-ρ ≤ c-p*w/(a+s)) (hh' : c-p*w/(a+s) ≤ ρ)
    (hD : ρ*(a+c-ρ)+l*k ≤ a*(c-p*w/(a+s)))
    (hK : (c-p*w/(a+s))*(g*U) ≤ l*k*V) (hk : 0 ≤ k)
    (hz : (c-p*w/(a+s)+s)*Z ≤ s*(k-w*f/(a+s))*V) :
    s*(a+c-ρ)^2*V+s*(a+c-ρ)*(g*U) ≤ g*(a*X+p*(-Z)+f*Y) := by
  let d := a+c-ρ
  let h := c-p*w/(a+s)
  let j := k-w*f/(a+s)
  have hd0 : 0 < d := hs.trans_le hd
  have hh0 : 0 < h := hd0.trans_le hh
  have hp := hh0.trans_le hh'
  have hs0 := add_pos hh0 hs
  have has := add_pos_of_nonneg_of_pos ha hs
  change (T+(ρ+s)*(s*d))*V ≤ _ at hgain
  change ρ*d+l*k ≤ a*h at hD
  change h*(g*U) ≤ l*k*V at hK
  change (h+s)*Z ≤ s*j*V at hz
  have hbound : (g*p-a*l)*j ≤ T+h*(g*f) := by
    have ht : (a+s)*(c-h)=p*w := by unfold h; field_simp; ring
    have ht' : (a+s)*(k-j)=w*f := by unfold j; field_simp; ring
    have hj : j ≤ k := sub_le_self _ (div_nonneg (mul_nonneg hw hf) has.le)
    have hq : p*(k-j) = (c-h)*f := by
      apply mul_left_cancel₀ has.ne'
      linarith only [congrArg (fun y => p*y) ht',congrArg (fun y => y*f) ht]
    linarith only [hB,congrArg (fun y => g*y) hq,congrArg (fun y => l*y) ht',
      mul_le_mul_of_nonneg_left hj (mul_nonneg hs.le hl)]
  have hfee : (h+s)*((g*p-a*l)*Z) ≤ s*(T+h*(g*f))*V := by
    rcases le_total (g*p-a*l) 0 with h'|h'
    · exact (mul_nonpos_of_nonneg_of_nonpos hs0.le (mul_nonpos_of_nonpos_of_nonneg h' hZ.le)).trans
        (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hz h',mul_le_mul_of_nonneg_right hbound (mul_pos hs hv).le]
  have hcomp : s*(ρ+s) ≤ a*(h+s) := by
    change d ≤ a at hda
    change s ≤ d at hd
    linarith only [hD,mul_nonneg hl hk,mul_le_mul_of_nonneg_right (hd.trans hda) hs.le,
      mul_le_mul_of_nonneg_left hd hp.le]
  have hbase : s*T*V ≤ (h+s)*a*(g*X-l*Z-s*d*V) := by
    apply le_of_mul_le_mul_left _ (add_pos hp hs)
    linarith only [mul_le_mul_of_nonneg_right hcomp (mul_pos ht hv).le,
      mul_le_mul_of_nonneg_left hgain (mul_nonneg ha hs0.le)]
  have hrest : d*V+g*U ≤ a*V := by
    apply le_of_mul_le_mul_left _ hh0
    linarith only [hK,mul_le_mul_of_nonneg_right hD hv.le,
      mul_le_mul_of_nonneg_right hh' (mul_pos hd0 hv).le]
  change s*d^2*V+s*d*(g*U) ≤ _
  apply le_of_mul_le_mul_left _ hs0
  linarith only [hfee,hbase,mul_le_mul_of_nonneg_left hrest (mul_pos hs0 (mul_pos hs hd0)).le,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hs0.le (mul_nonneg hg hf)),
    mul_nonneg (sq_nonneg s) (mul_nonneg (mul_nonneg hg hf) hv.le)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure Spare (W : Eight) (R ρ : ℝ) (q : ℕ) (t u v : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  det : W.InnerBound R ρ
  small : W.Small R ρ q
  cube : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  ht : t ∈ W.suffix 2
  hn : t ∈ W.N 1
  huv : u ≠ v
  hu : u ∉ W.suffix 2
  hv : v ∉ W.suffix 2
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
include D

lemma card : (W.suffix 2).card = 4 := (W.twoShape (W.suffix_card D.spec le_rfl D.hq D.hm D.he)).1

lemma hut : u ≠ t := fun e => D.hu (e.symm ▸ D.ht)
lemma hvt : v ≠ t := fun e => D.hv (e.symm ▸ D.ht)
lemma hi : W.v 2 ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
lemma hui : u ≠ W.v 2 := fun e => D.hu (e.symm ▸ D.hi)
lemma hvi : v ≠ W.v 2 := fun e => D.hv (e.symm ▸ D.hi)
lemma hit : W.v 2 ≠ t := fun e => W.near D.hn (e ▸ W.v_in 2 (by decide))
lemma hiq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
lemma vp : 0 < -W.col8 1 t := neg_pos.mpr (W.inN.mp D.hn)
lemma outside : (W.suffix 2)ᶜ = {u,v} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr D.hu)
    (singleton_subset_iff.mpr (mem_compl.mpr D.hv))) ?_
  rw [card_compl,D.card,card_pair D.huv]; decide

lemma inner : (W.innerSet t)ᶜ = {u,v,t} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,innerSet,D.hu,D.hv]
  rw [card_compl,innerSet,card_erase_of_mem D.ht,D.card]
  simp [D.huv,D.hut,D.hvt]

lemma mass : 1-ρ-36/100*R ≤ W.A u u+W.A v v-ρ := by
  have hx := W.innerMass D.spec D.hq D.hm D.he D.ht D.hn
  have hx' := W.triMass D.spec D.hq D.hm D.he D.ht D.hn
  rw [D.inner] at hx'
  simp [D.huv,D.hut,D.hvt] at hx'
  linarith only [hx',hx.2]

lemma diag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
  linarith only [D.mass,D.spec.small]

lemma pair : ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v-W.A u v*W.A v u-
      W.A t u*W.A u t-W.A t v*W.A v t := by
  let r := 1-ρ
  have hr := D.spec.pos
  have hr0 : 5*R ≤ 4*r := D.spec.small
  have hl : 0 ≤ r-36/100*R := by linarith only [hr0,hr]
  have hh : (r-R)*r ≤ (W.A u u+W.A v v-ρ)^2 := by
    have ht' : r-36/100*R ≤ W.A u u+W.A v v-ρ := D.mass
    linarith only [pow_le_pow_left₀ hl ht' 2,mul_le_mul_of_nonneg_right hr0 hr.le,sq_nonneg R]
  have hj := D.square
  unfold SquareBound at hj
  unfold r at hh
  linarith only [W.triSquare u v t D.huv D.hut D.hvt,hj,hh,sq_nonneg (W.A t t)]

lemma positive : 0 < W.detOut u v t :=
  (W.smallDet D.spec D.det D.cube D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv).1

lemma spare : (W.detOut u v t+(ρ+W.s)*(W.s*(W.A u u+W.A v v-ρ)))*(-W.col8 1 t) ≤
    (ρ+W.s)*(W.A t u*W.col8 2 u+W.A t v*W.col8 2 v) :=
  W.spareGain D.spec D.square D.det D.cube D.hq D.hm D.he D.ht D.hn D.huv D.hu D.hv

lemma gain : W.s*(89/100*R)*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
  have hr : 0 < ρ := by linarith only [D.spec.rho]
  apply le_of_mul_le_mul_left _ (add_pos hr W.hs)
  linarith only [D.spare,mul_pos D.positive D.vp,
    mul_le_mul_of_nonneg_right D.diag (mul_pos (add_pos hr W.hs) (mul_pos W.hs D.vp)).le]

lemma keep (j : Fin 6) (f : Fin 6 → ℝ) (hf : ∀ r, f r = W.A j r*W.col8 2 r) :
    f u+f v+f (W.v 2) ≤ ∑ r, f r := by
  rw [add_assoc,← sum_pair D.hvi,← sum_insert (by simp [D.huv,D.hui] : u ∉ ({v,W.v 2} : Finset _))]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hr => ?_
  rw [hf]
  refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr ?_)
  by_cases hi : r ∈ W.suffix 2
  · simp [D.small.inside (by decide) hi (W.inN.mpr h')]
  have hh := mem_compl.mpr hi
  rw [D.outside] at hh
  simp at hh ⊢
  tauto

lemma keepT :
    W.s*(89/100*R)*(-W.col8 1 t) - W.A t (W.v 2)*W.X 2 ≤ W.col8 3 t := by
  have hh := D.keep t (fun r => W.A t r*W.col8 2 r) (fun _ => rfl)
  have hsum : (∑ r, W.A t r*W.col8 2 r) = W.col8 3 t := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  unfold X
  unfold col8 at hh hsum ⊢
  have hg := D.gain
  unfold col8 at hg
  linarith only [hh,hsum,hg]

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
include D

lemma eff (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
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
  have hm' (i) := W.innerStep D.card D.ht D.hn i
  simp only [D.inner,sum_insert (show u ∉ ({v,t} : Finset _) by simp [D.huv,D.hut]),
    sum_pair D.hvt] at hm'
  have hr := D.spec.pos
  refine effective (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha v u) (W.ha u v)
    (W.ha u t) (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (show 0 < -W.col8 1 u from neg_pos.mpr (W.inN.mp hu1)) D.vp
    (D.spec.diag u) (D.spec.diag v) (lt_of_lt_of_le (by positivity) D.diag) D.pair ?_ ?_ (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

lemma pay (hu1 : u ∈ W.N 1) (hv2 : v ∈ W.N 2) :
    let d := W.A u u+W.A v v-ρ
    W.s*d^2*(-W.col8 1 t)+W.s*d*(W.A t u*(-W.col8 1 u)) ≤
    W.A t u*(W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t) := by
  intro d
  obtain ⟨hh,hh',hD,hK,-,hz,-⟩ := D.eff hu1 hv2
  have hr := D.spec.pos
  have hg := D.spare
  have he : -(-W.col8 2 v) = W.col8 2 v := neg_neg _
  rw [← he] at hg ⊢
  refine spareFee (W.ha u u) (W.ha v u) (W.ha t u) (W.ha t v) (W.ha u t)
    W.hs D.vp (show 0 < -W.col8 2 v from neg_pos.mpr (W.inN.mp hv2)) (D.small.under.trans D.diag)
    (by linarith only [D.spec.diag v]) D.positive hg ?_ (D.small.second t)
    hh hh' hD ?_ (W.ha v t) hz
  · have hnn : 0 ≤ W.A u u*W.A v v-W.A u v*W.A v u := by
      have hρ : 0 < ρ := by linarith only [D.spec.rho]
      linarith only [D.pair,mul_le_mul_of_nonneg_left D.diag hρ.le,mul_pos hρ hr,
        mul_nonneg (W.ha t u) (W.ha u t),mul_nonneg (W.ha t v) (W.ha v t)]
    unfold detOut
    linarith only [mul_nonneg hnn (W.ha t t)]
  have hp := (lt_of_lt_of_le (by positivity : 0 < 89/100*R) (D.diag.trans hh))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (add_nonneg W.hs.le (W.ha _ _)) D.vp.le)) hp.le).trans hK

lemma loss (hv2 : v ∈ W.N 2) :
    W.X 2 ≤ W.A (W.v 2) u*(-W.col8 1 u)+W.A (W.v 2) t*(-W.col8 1 t) := by
  have hh := (W.innerStep D.card D.ht D.hn (W.v 2)).2
  rw [D.inner,sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt] at hh
  have hv : 0 ≤ W.col8 1 v := le_of_not_gt fun h => W.near (W.inN.mpr h) hv2
  change -W.col8 2 (W.v 2) ≤ _
  linarith only [hh,mul_nonneg (W.ha (W.v 2) v) hv]

lemma keepU :
    let i := W.v 2
    W.A u u*W.col8 2 u+W.A u v*W.col8 2 v+W.A u t*W.col8 2 t-
      W.A u i*W.X 2 ≤ W.col8 3 u := by
  intro i
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
    (subset_univ ({u,t,v,i} : Finset _)) (fun r _ hr => by
      refine mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr ?_)
      by_cases hi : r ∈ W.suffix 2
      · simp [D.small.inside (by decide) hi (W.inN.mpr h'),i]
      have he := mem_compl.mpr hi
      rw [D.outside] at he
      simp at he ⊢
      tauto)
  have hui : u ≠ i := D.hui
  have hit : i ≠ t := D.hit
  rw [sum_insert (by simp [D.hut,D.huv,hui] : u ∉ ({t,v,i} : Finset _)),
    sum_insert (by simp [D.hvt.symm,hit.symm] : t ∉ ({v,i} : Finset _)),sum_pair D.hvi] at hh
  change _ - W.A u i*(-W.col8 2 i) ≤ _
  unfold col8 at hh ⊢
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  linarith only [hh]

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
include D

lemma cycle (r x : Fin 6) :
    W.A (W.v 2) r*W.A r x*W.A x (W.v 2) ≤ (W.A^3) (W.v 2) (W.v 2) := by
  refine le_trans (mul_le_mul_of_nonneg_right (square_edge W.ha _ r x) (W.ha _ _)) ?_
  rw [pow_succ W.A 2,Matrix.mul_apply]
  exact single_le_sum (f:=fun z => (W.A^2) (W.v 2) z*W.A z (W.v 2))
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x)

lemma third (hu1 : u ∈ W.N 1)
    (hc : W.A (W.v 2) t*W.A t u*W.A u (W.v 2) ≤ W.s*(89/100*R)^2) :
    (W.s*(89/100*R)-W.A (W.v 2) u*W.A u (W.v 2))*(-W.col8 1 u) ≤ W.col8 3 u := by
  have hup : 0 < -W.col8 1 u := neg_pos.mpr (W.inN.mp hu1)
  by_cases hv2 : v ∈ W.N 2
  · have hr := D.spec.pos
    have hVp := D.vp
    have hs := W.hs
    have hX := D.small.second u
    have hgp : 0 < W.A t u := by
      refine pos_of_mul_pos_left ?_ ((mul_pos W.hs hup).le.trans hX)
      linarith only [D.gain,mul_nonpos_of_nonneg_of_nonpos (W.ha t v) (show W.col8 2 v < 0 from W.inN.mp hv2).le,
        show 0 < W.s*(89/100*R)*(-W.col8 1 t) by positivity]
    have hdiag := pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) D.diag 2
    apply le_of_mul_le_mul_left _ hgp
    linarith only [D.pay hu1 hv2,mul_le_mul_of_nonneg_left D.keepU hgp.le,
      mul_le_mul_of_nonneg_left (D.loss hv2) (mul_nonneg hgp.le (W.ha u (W.v 2))),
      mul_le_mul_of_nonneg_right hc D.vp.le,
      mul_le_mul_of_nonneg_right hdiag (mul_pos W.hs D.vp).le,
      mul_le_mul_of_nonneg_right D.diag (mul_pos W.hs (mul_pos hgp hup)).le]
  have h2 : (W.N 2).card ≤ 1 := by
    have hi (r) (hr : r ∈ W.N 2) : r = W.v 2 := by
      by_cases h : r ∈ W.suffix 2
      · exact D.small.inside (by decide) h hr
      have he := mem_compl.mpr h
      rw [D.outside,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact (W.near hu1 hr).elim
      contradiction
    exact card_le_one.mpr fun x hx y hy => (hi _ hx).trans (hi _ hy).symm
  linarith only [D.small.loneGain h2 D.hu hu1,
    mul_le_mul_of_nonneg_right (D.small.high D.hu) (mul_pos W.hs hup).le,
    mul_nonneg (mul_nonneg (W.ha (W.v 2) u) (W.ha u (W.v 2))) hup.le]

lemma swap : W.Spare R ρ q t v u :=
  ⟨D.spec,D.square,D.det,D.small,D.cube,D.hq,D.hm,D.he,D.ht,D.hn,D.huv.symm,D.hv,D.hu⟩

lemma outsideThird {L : ℝ} (hl : 0 ≤ L)
    (hc : W.A (W.v 2) t*W.A t u*W.A u (W.v 2) ≤ W.s*(89/100*R)^2)
    (hf : L+W.A (W.v 2) u*W.A u (W.v 2) ≤ W.s*(89/100*R)) :
    0 ≤ W.col8 3 u+L*W.col8 1 u := by
  by_cases hu : u ∈ W.N 1
  · linarith only [D.third hu hc,mul_le_mul_of_nonneg_right hf (show 0 < -W.col8 1 u from neg_pos.mpr (W.inN.mp hu)).le]
  have h1 : 0 ≤ W.col8 1 u := le_of_not_gt fun h => hu (W.inN.mpr h)
  have h3 : 0 ≤ W.col8 3 u := le_of_not_gt fun h => hu (D.small.back (k:=1) D.hu (W.inN.mpr h))
  exact add_nonneg h3 (mul_nonneg hl h1)

lemma insideThird {L : ℝ} (hl : R^2/16 ≤ L)
    {j : Fin 6} (hj : j ∈ W.suffix 2) (hne : j ≠ t) :
    0 ≤ W.col8 3 j+L*W.col8 1 j := by
  have h1 : 0 ≤ W.col8 1 j := by
    apply le_of_not_gt
    intro h
    rcases (W.innerFill D.card D.ht D.hn j hj).1 1 (W.inN.mpr h) with ⟨hh,-⟩|⟨_,e⟩
    · omega
    contradiction
  by_cases hn : j ∈ W.N 3
  · obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice D.card D.ht D.hn (mem_erase.mpr ⟨hne,hj⟩)
    have ha' : a ≠ 2 := by
      rintro rfl
      exact W.near (show j ∈ W.N 2 from ea ▸ W.v_in 2 (by decide)) hn
    have hr : 3 < b := by omega
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hR⟩ := D.spec.quart
    have hh := (tight_local W.ha W.hd W.hl W.hs j W.j (by decide : 3 ≤ 3) hr
      (W.inN.mp hn) (W.inN.mp (show j ∈ W.N b from eb ▸ W.v_in b hb))
      x y z w hxy hxz hxw hyz hyw hzw).2.1
    rw [← hR] at hh
    change 16*(-W.col8 3 j) ≤ R^2*W.col8 1 j at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hl h1]
  have h3 : 0 ≤ W.col8 3 j := le_of_not_gt fun h => hn (W.inN.mpr h)
  exact add_nonneg h3 (mul_nonneg ((by positivity : 0 ≤ R^2/16).trans hl) h1)

end Spare
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Spare
variable {W : Eight} {R ρ : ℝ} {q : ℕ} {t u v : Fin 6} (D : W.Spare R ρ q t u v)
include D

lemma outsideLimit (hs : 3/10*R ≤ W.s)
    (h2 : (W.A^2) (W.v 2) (W.v 2) ≤ 26/100*R^2)
    (h3 : (W.A^3) (W.v 2) (W.v 2) ≤ 76/1000*R^3) :
    let i := W.v 2
    let L := max (W.A i t*W.A t i) (R^2/16)
    0 ≤ W.col8 3 u+L*W.col8 1 u := by
  intro i L
  have hr := D.spec.pos
  have hp : 0 ≤ L := le_trans (by positivity : 0 ≤ R^2/16) (le_max_right _ _)
  refine D.outsideThird hp ?_ ?_
  · linarith only [D.cycle t u,h3,mul_le_mul_of_nonneg_right hs (sq_nonneg R),pow_pos hr 3]
  have hb : 26/100*R^2 ≤ W.s*(89/100*R) := by
    linarith only [mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R]
  refine le_trans ?_ hb
  unfold L
  rcases le_total (W.A i t*W.A t i) (R^2/16) with hl|hl
  · rw [max_eq_right hl]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 89/100*R)
    have hc : W.A i u*W.A u u*W.A u i ≤ (W.A^3) i i := D.cycle u u
    linarith only [hc,h3,pow_pos hr 3,mul_le_mul_of_nonneg_right (D.small.high D.hu)
      (mul_nonneg (W.ha i u) (W.ha u i))]
  rw [max_eq_left hl]
  refine le_trans ?_ h2
  rw [sq,Matrix.mul_apply]
  exact pair_lower (fun r => W.A i r * W.A r i) t u D.hut.symm
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
lemma fourth (hs : 3/10*R ≤ W.s)
    (h2 : (W.A^2) (W.v 2) (W.v 2) ≤ 26/100*R^2)
    (h3 : (W.A^3) (W.v 2) (W.v 2) ≤ 76/1000*R^3) :
    0 ≤ W.col8 4 (W.v 2) := by
  let i := W.v 2
  let E := W.A i t*W.A t i
  let L := max E (R^2/16)
  have hr := D.spec.pos
  have hL : L ≤ W.s*(89/100*R) := by
    have he : E ≤ 26/100*R^2 := (square_edge W.ha i t i).trans h2
    exact max_le (by linarith only [he,mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R])
      (by linarith only [mul_le_mul_of_nonneg_right hs hr.le,sq_nonneg R])
  have hh (j) (hne : j ≠ t) : 0 ≤ W.col8 3 j+L*W.col8 1 j := by
    by_cases hj : j ∈ W.suffix 2
    · exact D.insideThird (le_max_right _ _) hj hne
    have hj' := mem_compl.mpr hj
    rw [D.outside,mem_insert,mem_singleton] at hj'
    rcases hj' with rfl|rfl
    · exact D.outsideLimit hs h2 h3
    exact D.swap.outsideLimit hs h2 h3
  have hsum (m) : ∑ j, W.A i j*W.col8 m j = W.col8 (m+1) i := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have hl : W.A i t*(W.col8 3 t+L*W.col8 1 t) ≤
      ∑ j, W.A i j*(W.col8 3 j+L*W.col8 1 j) := by
    rw [← add_sum_erase _ _ (mem_univ t)]
    exact le_add_of_nonneg_right (sum_nonneg fun j hj =>
      mul_nonneg (W.ha _ _) (hh _ (mem_erase.mp hj).1))
  simp_rw [mul_add,mul_left_comm (W.A i _) L,sum_add_distrib,← mul_sum,hsum] at hl
  have hT : W.s*(89/100*R)*(-W.col8 1 t) - W.A t i*W.X 2 ≤ W.col8 3 t := D.keepT
  have hE : W.A i t*W.A t i ≤ L := le_max_left _ _
  have hi : W.X 2 = -W.col8 2 i := rfl
  change 0 ≤ W.col8 4 i
  linarith only [hl,mul_le_mul_of_nonneg_left hT (W.ha i t),
    mul_le_mul_of_nonneg_right hL (mul_nonneg (W.ha i t) D.vp.le),
    mul_le_mul_of_nonneg_right hE (W.xp 2 (by decide)).le,congrArg (fun y => L*y) hi]

end Spare

lemma fourSmall (W : Eight) {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u) (he : W.v 4 = W.v 2) :
    W.s < 3/10 * ∑ i ∈ (univ.erase z).erase u, W.l i := by
  by_contra! hs
  let R := ∑ i ∈ (univ.erase z).erase u, W.l i
  obtain ⟨h,ha,hj,-,-,-,-,-,hd⟩ := W.duoAt hz hu hu'
  have D : W.Small R (W.l z) 4 :=
    ⟨h,by decide,by decide,he,W.repeatSmall hz hu hu' (by decide : 2 < 4) (by decide) he⟩
  obtain ⟨t,hn,ht⟩ := D.meet ha hj
  obtain ⟨h2,h3⟩ := D.spareCost hs
  have hout : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1 < (W.suffix 2)ᶜ.card by omega)
  have hc : (W.A^3) (W.v 2) (W.v 2) ≤ 24/100*R^3 := by
    linarith only [h3,pow_pos D.h.pos 3]
  have F : W.Spare R (W.l z) 4 t x y :=
    ⟨h,hj,hd,D,hc,D.hq,D.hm,he,ht,hn,hxy,mem_compl.mp hx,mem_compl.mp hy⟩
  exact (W.inN.mp F.hiq).not_ge (F.fourth hs h2 h3)

end NLA.Statements.MF15.Eight
