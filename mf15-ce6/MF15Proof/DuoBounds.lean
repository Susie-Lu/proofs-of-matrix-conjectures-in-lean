import MF15Proof.TripleEstimates

/-! Set up estimates for a return with a pair of large outside diagonals. -/

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 700000 in
theorem fourUnit {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hshift : 4/5 ≤ s) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (hsum : l a+l b+l c+l d=1) :
    125*(A^4) i i ≤ 38 := by
  let f := fun m => lev S l s m i j
  let R := l a+l b+l c+l d
  have hpos (m) (hm : f (m+1) < 0) : 0 < f m := by
    apply pos_of_mul_pos_right _ hs.le
    unfold f at *
    linarith only [hm,powers_nn ha m i j,lev_pair hd hs m i j]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have hy : 0 < f (p+2) := by
    unfold f at *
    linarith only [mul_neg_of_pos_of_neg hs hnp,lev_pair hd hs (p+1) i j,powers_nn ha (p+1) i j]
  have ha' := hl a
  have hb' := hl b
  have hc' := hl c
  have hd' := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨h1,h2,h3,hj0⟩ := midLocal ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd (by rwa [hsum,mul_one])
  change 6*f p ≤ R*(108/100*f (p-1)) at h1
  change 16*(-f (p+1)) ≤ R^2*(108/100*f (p-1)) at h2
  change 16*f (p+2) ≤ R^3*(108/100*f (p-1)) at h3
  have hb0 : 0 < 108/100*f (p-1) := pos_of_mul_pos_right ((by linarith only [hpos p hnp] : 0 < 6*f p).trans_le h1) hr.le

  change R=1 at hsum
  change 16*(f (p+2)+R*(-f (p+1))) ≤ R^3*(108/100*f (p-1)) at hj0
  rw [hsum,one_mul] at h1
  rw [hsum,one_mul,one_pow,one_mul] at hj0
  have h0 : 0 < f (p-1) := by linarith only [hb0]
  have hw : 8*f (p+3) ≤ 108/100*f (p-1) ∧ 8*f (p+4) ≤ 108/100*f (p-1) := by
    obtain ⟨hz,hw,hq1,hq2⟩ := recoveryWindow ha hd hl hs i j (by omega : 2 ≤ p) hq ⟨by omega,by omega⟩ hnp hnq
      a b c d u hab hac had hbc hbd hcd hua hub huc hud hu hsum _ hb0 h0.le h1 hj0
    constructor <;> linarith only [hz,hw,hq1,hq2,hb0]
  have pair (m) : f (m+1)+s*f m = (A^m) i j := lev_pair hd hs m i j
  have he₂ := pair (p-1)
  have he₄ := pair (p+3)
  rw [show p-1+1=p by omega] at he₂
  rw [show p+3+1=p+4 by omega] at he₄
  have push : (A^4) i i * (A^(p-1)) i j ≤ (A^(p+3)) i j := by
    rw [show p+3=4+(p-1) by omega,pow_add,Matrix.mul_apply]
    exact single_le_sum (f := fun r => (A^4) i r*(A^(p-1)) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
  have hy' : s*f (p-1) ≤ (A^(p-1)) i j := by linarith only [he₂,hpos p hnp]
  apply le_of_mul_le_mul_right _ (mul_pos hs h0)
  linarith only [mul_le_mul_of_nonneg_left hy' (powers_nn ha 4 i i),push,
    he₄,hw.2,mul_le_mul_of_nonneg_left hw.1 hs.le,mul_le_mul_of_nonneg_right hshift h0.le,h0]

theorem fourCost {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (huq : p+3 ≤ q ∧ q ≤ p+6) (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u) :
    4/5*(l a+l b+l c+l d) ≤ s →
    125*(A^4) i i ≤ 38*(l a+l b+l c+l d)^4 := by
  intro hshift
  let R := l a+l b+l c+l d
  have hr : 0 < R := add_pos (add_pos (add_pos (hl _) (hl _)) (hl _)) (hl _)
  let r := R⁻¹
  have hc : 0 < r := inv_pos.mpr hr
  have hd' : IsNonnegDiagonalization (r • A) S (fun k => r*l k) := by
    refine ⟨hd.1,fun k => mul_nonneg hc.le (hd.2.1 k),?_⟩
    have he : diagonal (fun k => r * l k) = r • diagonal l := by
      ext x y
      simp [diagonal_apply]
    rw [hd.2.2,he, Matrix.mul_smul, Matrix.smul_mul]
  have hn' : ∀ x y, 0 ≤ (r • A) x y := fun x y => mul_nonneg hc.le (ha x y)
  have hn (m : ℕ) (hh : lev S l s (m+1) i j < 0) :
      lev S (fun k => r*l k) (r*s) (m+1) i j < 0 := by
    have heq : lev S (fun k => r*l k) (r*s) (m+1) i j = r^m * lev S l s (m+1) i j := by
      rw [lev,lev,spec_apply,spec_apply,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add,mul_pow,pow_succ r, mul_assoc (r^m), mul_div_assoc (r^m), mul_div_mul_left _ _ hc.ne']
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) hh
  have he : r*l a+r*l b+r*l c+r*l d=1 := by
    rw [← mul_add,← mul_add,← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hsh : 4/5 ≤ r*s := by
    change 4/5*R ≤ s at hshift
    unfold r
    rw [← div_eq_inv_mul,le_div_iff₀ hr]
    exact hshift
  have hw := fourUnit hn' hd' (fun k => mul_pos hc (hl k)) (mul_pos hc hs) i j
    hp hq huq hsh (hn p hnp) (hn q hnq) a b c d u hab hac had hbc hbd hcd hua hub huc hud
    (fun k => mul_le_mul_of_nonneg_left (hu k) hc.le) he
  change 125*((r • A)^4) i i ≤ 38 at hw
  rw [smul_pow, Matrix.smul_apply,smul_eq_mul] at hw
  unfold r at hw
  rw [inv_pow,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (pow_pos hr 4)] at hw
  change 125*(A^4) i i ≤ 38*R^4
  linarith only [hw,pow_pos hr 4]
end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

def FourCost (R : ℝ) : Prop :=
  4/5*R ≤ W.s → ∀ i p q, 2 ≤ p → p+3 ≤ q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
    125*(W.A^4) i i ≤ 38*R^4

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma duoExcess {R ρ d I s m : ℝ}
    (hr : 0 < R) (hp : d ≤ ρ)
    (h : (995/1000*R ≤ d ∧ I=267/1000*R^2 ∧ m=32/100*R^2 ∧ 4/5*R ≤ s) ∨
         (89/100*R ≤ d ∧ I=32/100*R^2 ∧ m=23/100*R^2 ∧ 4/5*R ≤ s)) :
    ρ*(d^2/2+I-5/32*R^2)+d^3/6+d*I ≤ (d^2-m)*(ρ+s) := by
  rcases h with ⟨hd,rfl,rfl,hs⟩|⟨hd,rfl,rfl,hs⟩
  · have hh := sub_nonneg.mpr hd
    have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 995/1000*R) hd 2
    have hu : 0 ≤ d^2/2-(267/1000*R^2)-32/100*R^2+5/32*R^2 := by
      linarith only [hj,sq_nonneg R]
    have hv : 0 ≤ d^2-32/100*R^2 := by linarith only [hj,sq_nonneg R]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hu,mul_nonneg (sub_nonneg.mpr hs) hv,
      pow_nonneg hh 3,mul_nonneg (pow_nonneg hh 2) hr.le,mul_nonneg hh (sq_nonneg R),pow_pos hr 3]
  · have hh := sub_nonneg.mpr hd
    have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 89/100*R) hd 2
    have hu : 0 ≤ d^2/2-(32/100*R^2)-23/100*R^2+5/32*R^2 := by
      linarith only [hj,sq_nonneg R]
    have hv : 0 ≤ d^2-23/100*R^2 := by linarith only [hj,sq_nonneg R]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hu,mul_nonneg (sub_nonneg.mpr hs) hv,
      pow_nonneg hh 3,mul_nonneg (pow_nonneg hh 2) hr.le,mul_nonneg hh (sq_nonneg R),pow_pos hr 3]

lemma duoEstimate {R ρ a c P F K B J M I s m : ℝ}
    (hr : 0 < R) (_hs : 0 < s) (ha : a ≤ ρ) (hc : c ≤ ρ)
    (hd : 89/100*R ≤ a+c-ρ) (ht : 1-(a+c) ≤ 36/100*R)
    (_hm : 0 ≤ m)
    (hx : ρ*((a+c-ρ)^2/2+I-5/32*R^2)+(a+c-ρ)^3/6+(a+c-ρ)*I ≤
      ((a+c-ρ)^2-m)*(ρ+s))
    (hl : 5/16*R^2 ≤ J-ρ^2) (hh : M-ρ^3 ≤ (1-ρ)*(J-ρ^2))
    (hJ : J ≤ a^2+c^2+2*(P+F+K)+2*I)
    (hM : a^3+c^3+3*((a+c)*P+a*F+c*K+B) ≤ M) :
    B-c*F-a*K ≤ ((a+c-ρ)^2-m)*(ρ+s) := by
  have hd' : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hd
  have hp : 0 ≤ ρ := by linarith only [ha,hc,hd']
  have hpos : 0 ≤ a+c := by linarith only [hp,hd']
  have hj : 0 ≤ J-ρ^2 := (by positivity : 0 ≤ 5/16*R^2).trans hl
  have hcoef : 0 ≤ 3*(a+c-ρ)-2*(1-ρ) := by linarith only [hd,ht,hr]
  have hu : B-c*F-a*K ≤ ρ*((a+c-ρ)^2/2+I-5/32*R^2)+(a+c-ρ)^3/6+(a+c-ρ)*I := by
    linarith only [hM,mul_le_mul_of_nonneg_left hJ hpos,hh,mul_nonneg hcoef hj,
      mul_le_mul_of_nonneg_left hl hp]
  exact hu.trans hx

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma duoThree (u v t : Fin 6) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    W.A u u^3+W.A v v^3+3*((W.A u u+W.A v v)*(W.A u v*W.A v u)+
      W.A u u*(W.A t u*W.A u t)+W.A v v*(W.A t v*W.A v t)+(W.A t u*W.A u v*W.A v t+W.A t v*W.A v u*W.A u t)) ≤
      (W.A^3).trace := by
  have hh := W.cutCube {u,v,t}
  simp [triSum,huv,hut,hvt] at hh
  linarith only [hh,pow_nonneg (W.ha t t) 3,
    mul_nonneg (W.ha t t) (mul_nonneg (W.ha u t) (W.ha t u)),
    mul_nonneg (W.ha t t) (mul_nonneg (W.ha v t) (W.ha t v)),
    mul_nonneg (W.ha t v) (mul_nonneg (W.ha v u) (W.ha u t))]

def duoCase (R m : ℝ) (t : Fin 6) :=
  (W.A t t ≤ 15/100*R ∧ m=32/100*R^2) ∨ (4/5*R ≤ W.s ∧ m=23/100*R^2)

lemma duoData (h : W.Spectral R ρ) (hc : W.MidCost R) (_hf : W.FineCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    {m : ℝ} (hx : W.duoCase R m t) :
    let a := W.A u u
    let c := W.A v v
    (W.A t u*W.A u v*W.A v t+W.A t v*W.A v u*W.A u t)-c*(W.A t u*W.A u t)-a*(W.A t v*W.A v t) ≤
      ((a+c-ρ)^2-m)*(ρ+W.s) := by
  intro a c
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  have hr := h.pos
  have ha : a ≤ ρ := h.diag u
  have hv' : c ≤ ρ := h.diag v
  have ht' := (W.innerMass h hq hm he ht hn).2
  have ht'' := W.triMass h hq hm he ht hn
  rw [he'] at ht''
  simp [huv,hut,hvt] at ht''
  have hm' : 1-18/100*R-W.A t t/2 ≤ a+c := by unfold a c; linarith only [ht'']
  have hd : 89/100*R ≤ a+c-ρ := by linarith only [hm',ht',h.small]
  have hp : a+c-ρ ≤ ρ := by linarith only [ha,hv']
  have hsum (B : ℝ) (hB : ∀ i p q, 2 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
       (W.A^2) i i ≤ B) :
       (∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 3*B := by
    have hl : (∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ ∑ _i ∈ W.innerSet t, B := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hb ht hn hi
      exact hB i a b ha hab hb (ea ▸ W.v_in a (by omega)) (eb ▸ W.v_in b hb)
    rw [sum_const,innerSet,card_erase_of_mem ht,hb,nsmul_eq_mul] at hl
    norm_num at hl
    exact hl
  obtain ⟨hl,hh⟩ := W.fineTrace h
  have hnn : 0 ≤ m := by rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> positivity
  have hS : 1-(a+c) ≤ 36/100*R := by linarith only [hm',ht']
  rcases hx with ⟨h1,rfl⟩|⟨h1,rfl⟩
  · have hI : W.A t t^2/2+(∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 267/1000*R^2 := by
      have hu' := hsum (85/1000*R^2) (fun i p q hp hq hm hi hj => (hc hs i p q hp hq hm hi hj).1)
      linarith only [hu',pow_le_pow_left₀ (W.ha _ _) h1 2,sq_nonneg R]
    have hd' : 995/1000*R ≤ a+c-ρ := by linarith only [hm',h1,h.small]
    exact duoEstimate hr W.hs ha hv' hd hS hnn
      (duoExcess hr hp (.inl ⟨hd',rfl,rfl,hs⟩)) hl hh
      (W.cutTwo huv hut hvt he' hI) (W.duoThree u v t huv hut hvt)
  have hI : W.A t t^2/2+(∑ i ∈ W.innerSet t, (W.A^2) i i) ≤ 32/100*R^2 := by
    have hu' := hsum (85/1000*R^2) (fun i p q hp hq hm hi hj => (hc h1 i p q hp hq hm hi hj).1)
    linarith only [hu',pow_le_pow_left₀ (W.ha _ _) ht' 2,sq_nonneg R]
  exact duoEstimate hr W.hs ha hv' hd hS hnn
    (duoExcess hr hp (.inr ⟨hd,rfl,rfl,h1⟩)) hl hh
    (W.cutTwo huv hut hvt he' hI) (W.duoThree u v t huv hut hvt)
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

lemma effective {a c b p w f k g l s U H V ρ : ℝ}
    (_ha : 0 ≤ a) (hc : 0 ≤ c) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hf : 0 ≤ f) (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (_hb : 0 ≤ b) (hs : 0 < s) (hu : 0 < U) (hv : 0 < V)
    (ha' : a ≤ ρ) (hc' : c ≤ ρ) (hd : 0 < a+c-ρ)
    (hD : ρ*(a+c-ρ) ≤ a*c-p*w-g*f-l*k)
    (h0 : -s*(-U) ≤ a*(-U)+p*H+f*(-V))
    (h1 : -s*H ≤ w*(-U)+c*H+k*(-V))
    {Z : ℝ} (hz : 0 < Z) (h2 : w*(-U)+c*H+k*(-V) ≤ -Z)
    (h3 : -s*(-V) ≤ g*(-U)+l*H+b*(-V)) :
    let d := a+c-ρ
    let h := c-p*w/(a+s)
    let j := k-w*f/(a+s)
    d ≤ h ∧ h ≤ ρ ∧ ρ*d+l*k ≤ a*h ∧
    h*((s+b)*V+g*U) ≤ l*k*V ∧ d+s+b ≤ a ∧
    (h+s)*Z ≤ s*j*V ∧ (a*c-p*w+s*c)*U ≤ p*k*V := by
  intro d h j
  have ha0 : 0 < a := by linarith only [hd,hc']
  have has := add_pos ha0 hs
  have ht : (a+s)*(c-h)=p*w := by unfold h; field_simp; ring
  have hj : (a+s)*(k-j)=w*f := by unfold j; field_simp; ring
  have hs1 : h ≤ c := sub_le_self _ (div_nonneg (mul_nonneg hp hw) has.le)
  have hs2 : j ≤ k := sub_le_self _ (div_nonneg (mul_nonneg hw hf) has.le)
  have hD' : ρ*d+l*k ≤ a*h := by
    unfold d
    linarith only [ht,hD,mul_nonneg hg hf,mul_le_mul_of_nonneg_left hs1 hs.le]
  have hh : d ≤ h := by
    apply le_of_mul_le_mul_left _ ha0
    linarith only [hD',mul_nonneg hl hk,mul_le_mul_of_nonneg_right ha' (show 0 < d from hd).le]
  have hh' : 0 < h := lt_of_lt_of_le hd hh
  have hH : 0 < H := pos_of_mul_pos_right (by
    linarith only [h1,h2,hz] : 0 < s*H) hs.le
  have hj' : h*H+Z ≤ j*V := by
    apply le_of_mul_le_mul_left _ has
    linarith only [mul_le_mul_of_nonneg_left h0 hw,
      mul_le_mul_of_nonneg_left h2 has.le,congrArg (fun y => y*H) ht,congrArg (fun y => y*V) hj]
  have hK : h*((s+b)*V+g*U) ≤ l*k*V := by
    linarith only [mul_le_mul_of_nonneg_left h3 hh'.le,mul_le_mul_of_nonneg_left hj' hl,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hv.le) hl,mul_nonneg hl hz.le]
  have has' : d+s+b ≤ a := by
    have hlow : h*(s+b) ≤ l*k := by
      apply le_of_mul_le_mul_right _ hv
      linarith only [hK,mul_nonneg hh'.le (mul_nonneg hg hu.le)]
    apply le_of_mul_le_mul_right _ hh'
    linarith only [hD',hlow,mul_le_mul_of_nonneg_right (hs1.trans hc') (show 0 < d from hd).le]
  refine ⟨hh,hs1.trans hc',hD',hK,has',?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hj' hs.le,mul_le_mul_of_nonneg_left
      (h1.trans h2) hh'.le]
  linarith only [mul_le_mul_of_nonneg_left h0 hc,mul_le_mul_of_nonneg_left h2 hp,
    mul_nonneg (mul_nonneg hc hf) hv.le,mul_nonneg hp hz.le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

lemma reserveScale {R d h s : ℝ} (hr : 0 < R) (hd : 89/100*R ≤ d)
    (hh : d ≤ h) (hs : 4/5*R ≤ s) :
    (h+s)*(374/1000*R^2) ≤ s*d*h := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ 89/100*R).trans hd
  have hh' := hd.trans hh
  have hh0 := hd0.trans hh
  have hs0 : 0 ≤ s := (by positivity : 0 ≤ 4/5*R).trans hs
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hs0 hh0),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hh')) hr.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg R),mul_le_mul_of_nonneg_right hh' (sq_nonneg R),pow_pos hr 3]

lemma reserveFee {a c p w f k g l s Z V X Y U R ρ m : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l) (hf : 0 ≤ f)
    (hs : 0 < s) (hv : 0 < V) (hu : 0 < U) (hZ : 0 < Z)
    (hr : 0 < R) (hs' : 4/5*R ≤ s) (hd : 89/100*R ≤ a+c-ρ)
    (hda : a+c-ρ ≤ a) (hm0 : 0 ≤ m) (hm : m ≤ (a+c-ρ)^2)
    (hgain : s*(a+c-ρ)*V ≤ g*X+l*(-Z))
    (hB : (g*p*k+l*w*f)-c*(g*f)-a*(l*k) ≤ ((a+c-ρ)^2-m)*(ρ+s))
    (hy : s*V ≤ Y)
    (hh : a+c-ρ ≤ c-p*w/(a+s)) (hh' : c-p*w/(a+s) ≤ ρ)
    (hD : ρ*(a+c-ρ)+l*k ≤ a*(c-p*w/(a+s)))
    (hK : (c-p*w/(a+s))*(g*U) ≤ l*k*V)
    (hz : (c-p*w/(a+s)+s)*Z ≤ s*(k-w*f/(a+s))*V) :
    s*m*V+374/1000*R^2*(g*U) ≤ g*(a*X+p*(-Z)+f*Y) := by
  let d := a+c-ρ
  let h := c-p*w/(a+s)
  let j := k-w*f/(a+s)
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hh0 : 0 < h := hd0.trans_le hh
  have hp := hh0.trans_le hh'
  have hs0 := add_pos hh0 hs
  have has := add_pos_of_nonneg_of_pos ha hs
  change s*d*V ≤ _ at hgain
  change _ ≤ (d^2-m)*(ρ+s) at hB
  change ρ*d+l*k ≤ a*h at hD
  change h*(g*U) ≤ l*k*V at hK
  change (h+s)*Z ≤ s*j*V at hz
  have hbound : (g*p-a*l)*j ≤ (d^2-m)*(ρ+s)+h*(g*f) := by
    have ht : (a+s)*(c-h)=p*w := by unfold h; field_simp; ring
    have ht' : (a+s)*(k-j)=w*f := by unfold j; field_simp; ring
    have hj : j ≤ k := sub_le_self _ (div_nonneg (mul_nonneg hw hf) has.le)
    have hq : p*(k-j) = (c-h)*f := by
      apply mul_left_cancel₀ has.ne'
      linarith only [congrArg (fun y => p*y) ht',congrArg (fun y => y*f) ht]
    linarith only [hB,congrArg (fun y => g*y) hq,congrArg (fun y => l*y) ht',
      mul_le_mul_of_nonneg_left hj (mul_nonneg hs.le hl)]
  have hfee : (h+s)*((g*p-a*l)*Z) ≤ s*((d^2-m)*(ρ+s)+h*(g*f))*V := by
    rcases le_total (g*p-a*l) 0 with h'|h'
    · have hnn := sub_nonneg.mpr hm
      change 0 ≤ d^2-m at hnn
      exact (mul_nonpos_of_nonneg_of_nonpos hs0.le (mul_nonpos_of_nonpos_of_nonneg h' hZ.le)).trans
        (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hz h',mul_le_mul_of_nonneg_right hbound (mul_pos hs hv).le]
  have hcomp : (d^2-m)*(ρ+s)+d*(l*k) ≤ (a*d-m)*(h+s) := by
    change d ≤ a at hda
    linarith only [mul_le_mul_of_nonneg_left hD hd0.le,
      mul_le_mul_of_nonneg_left hda (mul_pos hs hd0).le,mul_le_mul_of_nonneg_left hh' hm0]
  apply le_of_mul_le_mul_left _ hs0
  have hscale := reserveScale hr hd hh hs'
  change (h+s)*_ ≤ s*d*h at hscale
  linarith only [hfee,mul_le_mul_of_nonneg_right hcomp (mul_pos hs hv).le,
    mul_le_mul_of_nonneg_left hgain (mul_nonneg ha hs0.le),
    mul_le_mul_of_nonneg_left hy (mul_nonneg hs0.le (mul_nonneg hg hf)),
    mul_le_mul_of_nonneg_left hK (mul_pos hs hd0).le,
    mul_le_mul_of_nonneg_right hscale (mul_nonneg hg hu.le),
    mul_nonneg (sq_nonneg s) (mul_nonneg (mul_nonneg hg hf) hv.le)]

end NLA.Statements.MF15.Eight
