import MF15Proof.SpectralBounds

/-! Bound the diagonal mass and cardinality of a suffix starting with a return. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
def SquareLow (R : ℝ) : Prop :=
  ∀ i p q, 3 ≤ p → p < q → i ∈ W.N p → i ∈ W.N q → 9*(W.A^2) i i ≤ R^2

def SquareBound (R ρ : ℝ) : Prop :=
  (W.A^2).trace ≤ ρ^2+(1-ρ-R)*(1-ρ)

def AllCost (R : ℝ) : Prop :=
  ∀ i p q, 3 ≤ p → p < q → q ≤ 8 → i ∈ W.N p → i ∈ W.N q →
    4*(W.A^(q-p)) i i ≤ R^(q-p)

lemma twoAt {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u) :
    let R := ∑ i ∈ (univ.erase z).erase u, W.l i
    let ρ := W.l z
    W.Spectral R ρ ∧ W.AllCost R ∧ W.SquareBound R ρ ∧ W.SquareLow R := by
  let t := (univ.erase z).erase u
  have hc : t.card = 4 := by unfold t; rw [card_erase_of_mem hu]; simp
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (i) (hi : i ∈ t) : z ≠ i := (mem_erase.mp (mem_erase.mp hi).2).1.symm
  have ha := hn a (by rw [ht]; simp)
  have hb := hn b (by rw [ht]; simp)
  have hc' := hn c (by rw [ht]; simp)
  have hd := hn d (by rw [ht]; simp)
  let R := W.l a+W.l b+W.l c+W.l d
  have hEq : ∑ i ∈ t, W.l i = R := by
    rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
  dsimp only
  rw [show ∑ i ∈ (univ.erase z).erase u, W.l i = R from hEq]
  have hj : W.SquareBound R (W.l z) := by
    have e : ∑ i ∈ t, W.l i = R := by
      rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
    have hs : ∑ i ∈ univ.erase z, W.l i = 1-W.l z := by
      linarith only [add_sum_erase univ W.l (mem_univ z), W.norm]
    have hs' : W.l u = 1-W.l z-R := by
      unfold t at e
      linarith only [add_sum_erase _ W.l hu,hs,e]
    have hsq : (∑ i ∈ univ.erase z, W.l i^2) ≤ W.l u*(1-W.l z) := by
      rw [← hs,mul_sum]
      exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu' i hi) (W.hl i).le
    have htr : (W.A^2).trace = ∑ i, W.l i^2 := by
      have hinv := nonsing_inv_mul W.S ((isUnit_iff_isUnit_det W.S).mp W.hd.1)
      rw [W.hd.2.2, conj_pow_aux W.S _ W.hd.1, diagonal_pow, trace_mul_comm, ← Matrix.mul_assoc,
        hinv, Matrix.one_mul, trace_diagonal]
      rfl
    unfold SquareBound
    rw [htr,← add_sum_erase _ _ (mem_univ z),← hs']
    exact add_le_add_right hsq _
  refine ⟨⟨⟨z,rfl,hz⟩,?_,diag_le_max W.ha W.hd W.hl z hz,?_,?_,?_,?_,?_⟩,?_,hj,?_⟩
  · have hh : ∑ i, W.l i ≤ ∑ _ : Fin 6, W.l z := sum_le_sum fun i _ => hz i
    rw [W.norm] at hh
    simp at hh
    linarith
  · exact add_pos (add_pos (add_pos (W.hl _) (W.hl _)) (W.hl _)) (W.hl _)
  · have hh : ∑ i ∈ t, W.l i ≤ ∑ _ ∈ t, W.l u :=
      sum_le_sum fun i hi => hu' i (mem_erase.mp hi).2
    have e : ∑ i ∈ t, W.l i = R := by
      rw [ht]; simp [hab,hac,had,hbc,hbd,hcd,R,add_assoc]
    rw [e,sum_const,hc,nsmul_eq_mul] at hh
    norm_num at hh
    unfold t at e
    linarith only [hh,e,add_sum_erase _ W.l hu,add_sum_erase univ W.l (mem_univ z),W.norm]
  · exact ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
  · by_cases hh : W.l a+W.l b ≤ R/2
    · exact ⟨a,b,hab,hh⟩
    exact ⟨c,d,hcd,by unfold R at hh ⊢; linarith only [hh]⟩
  · intro p q hp hq hm he
    exact heavy_return W.ha W.hd W.hl W.hs hp hq hm W.v he
      (W.heavy p (by omega) (by omega)) (W.neg q hm) a b c d hab hac had hbc hbd hcd
  · intro i p q hp hq hm hi hj
    have hq' := W.inN.mp hj
    have hp3 : 3 ≤ p := hp
    have hev := even_cost W.ha W.hd W.hl W.hs _ _ hp3 hq (W.inN.mp hi) hq'
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz
    have hcu := cube_cost W.ha W.hd W.hl W.hs _ _ hp3 hq (W.inN.mp hi) hq'
      a b c d hab hac had hbc hbd hcd
    have hne : q ≠ p+1 := by rintro rfl; exact W.near hi hj
    rcases (show q-p=2 ∨ q-p=3 ∨ q-p=4 ∨ q=p+5 ∨ q=p+6 by omega) with e|e|e|e
    · rw [e]; unfold R; linarith only [hev.1,powers_nn W.ha 2 i i]
    · rw [e]; unfold R; linarith only [hcu,powers_nn W.ha 3 i i]
    · rw [e]; unfold R; linarith only [hev.2 (by omega),powers_nn W.ha 4 i i]
    exact far_cost W.ha W.hd W.hl W.hs _ _ hp3 hq e (W.inN.mp hi) hq'
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz

  · intro i p q hp hq hn hm
    exact (even_cost W.ha W.hd W.hl W.hs _ _ hp hq (W.inN.mp hn) (W.inN.mp hm)
      a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz).1

lemma twoWitness : ∃ R ρ, W.Spectral R ρ ∧ W.AllCost R ∧ W.SquareBound R ρ ∧ W.SquareLow R := by
  obtain ⟨z,_,hz'⟩ := exists_max_image univ W.l univ_nonempty
  have hz (i) := hz' i (mem_univ i)
  obtain ⟨u,hu,hu'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  exact ⟨_,_,W.twoAt hz hu hu'⟩

noncomputable def col8 (k : ℕ) (i : Fin 6) := lev W.S W.l W.s (k+1) i W.j
lemma returnZ {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ} (hm : m+2 ≤ 8)
    (h0 : (W.N m).card ≤ 1) (h1 : (W.N (m+1)).card ≤ 1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z < W.s)
    (hf' : W.col8 (m+2) (W.v m) + z*W.col8 (m+1) (W.v m) < 0) :
    W.D m+W.D (m+1)+z ≤ ρ := by
  have hu := W.v_in m (by omega)
  have hv := W.v_in (m+1) (by omega)
  let u := W.v m
  let v := W.v (m+1)
  let X := -lev W.S W.l W.s (m+1) u W.j
  let Y := -lev W.S W.l W.s (m+2) v W.j
  have hn : v ≠ u := W.different m (by omega)
  have hx : 0 < X := neg_pos.mpr (W.inN.mp hu)
  have hy : 0 < Y := neg_pos.mpr (W.inN.mp hv)
  have h3 : (W.s+W.A v v)*Y ≤ W.s*W.A v u*X := by
    unfold X Y
    linarith only [mul_le_mul_of_nonneg_left (W.only_lower hu h0 hn) W.hs.le,
      congrArg (fun z => W.A v v*z) (lev_pair W.hd W.hs (m+1) v W.j),
      mul_nonneg (W.ha v v) (powers_nn W.ha (m+1) v W.j)]
  have h4 : (W.A u u + z)*(W.s*X) ≤ W.A u v*Y := by
    have h5 : W.s*X ≤ lev W.S W.l W.s (m+2) u W.j := by
      unfold X
      linarith only [lev_pair W.hd W.hs (m+1) u W.j,powers_nn W.ha (m+1) u W.j]
    unfold Y
    change lev W.S W.l W.s (m+3) u W.j + z*lev W.S W.l W.s (m+2) u W.j < 0 at hf'
    linarith only [hf',W.only_lower hv h1 hn.symm,
      mul_le_mul_of_nonneg_left h5 (add_nonneg (W.ha u u) hz0)]
  have hc : (W.A u u+z)*(W.A v v+z) ≤ W.A u v*W.A v u := by
    apply le_of_mul_le_mul_right _ (mul_pos W.hs hx)
    have h6 : W.A v v+z ≤ W.s+W.A v v := by linarith only [show z < W.s from hz]
    linarith only [mul_le_mul_of_nonneg_left h3 (W.ha u v),
      mul_le_mul_of_nonneg_left h4 (add_nonneg W.hs.le (W.ha v v)),
      mul_le_mul_of_nonneg_left h6 (mul_nonneg (add_nonneg (W.ha u u) hz0) (mul_pos W.hs hx).le)]
  change W.A u u+W.A v v+z ≤ ρ
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg
    (by linarith only [h.rho] : 0 < ρ) hz0)
  linarith only [hc,W.two_sum h hn.symm]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma wideMass {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hm : q ≤ 8) (he : W.v q = W.v p) (hb : (W.suffix p).card = 4)
    (hu : W.v 0 ∉ W.suffix p) (hv : W.v 1 ∉ W.suffix p) :
    1-36/100*R ≤ W.D 0 + W.D 1 := by
  have nd : W.v 0 ≠ W.v 1 := (W.different 0 (by decide)).symm
  have hc : (W.suffix p)ᶜ = {W.v 0,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair nd]; decide
  have hs := sum_add_sum_compl (W.suffix p) (fun i => W.A i i)
  rw [hc,sum_pair nd,W.tr] at hs
  have ht : (∑ m ∈ Icc p 8, W.D m) ≤ 36/100*R := by
    by_contra! hn
    have hr := h.pos
    linarith only [h.thin p q hp hq hm he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hn.le 2]
  unfold D
  linarith only [hs,(W.suffix_cost p).trans ht]

lemma wideTrace {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1) :
    let u := W.v 0
    let v := W.v 1
    89/100*ρ*R ≤ W.A u u*W.A v v - W.A u v*W.A v u -
      side9 W.A ((univ.erase v).erase u) v := by
  intro u v
  let B := (univ.erase v).erase u
  have nd : u ≠ v := (W.different 0 (by decide)).symm
  have hs := (pairtrace9 W.ha u v nd (B:=B) rfl).2.2.1
  have hu (i) : 0 ≤ side9 W.A B i := sum_nonneg fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hb : 0 ≤ inside9 W.A B := sum_nonneg fun i _ => hu i
  change 1-36/100*R ≤ W.A u u + W.A v v at ht
  have hsq := pow_le_pow_left₀ (by linarith only [h.small,h.rho,h.pos] : (0:ℝ) ≤ 1-36/100*R) ht 2
  have hp : 0 ≤ 1-ρ-5/4*R := by linarith only [h.small]
  unfold SquareBound at hj
  change _ ≤ _ - side9 W.A B v
  linarith only [hs,hj,hsq,hu u,hb,mul_nonneg hp (by linarith only [h.rho] : 0 ≤ ρ),
    mul_nonneg hp h.pos.le,sq_nonneg R]

lemma lev_long (m k : ℕ) :
    lev W.S W.l W.s (m+k) = W.A^k * lev W.S W.l W.s m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,lev_next W.hd,ih,pow_succ' W.A, Matrix.mul_assoc]

lemma simpleSum {m : ℕ} (hm : m ≤ 8) (hu : (W.N m).card ≤ 1) (k : ℕ) (i : Fin 6) :
    -(W.A^k) i (W.v m) * W.X m ≤ W.col8 (m+k) i := by
  have hh := sum_nonneg (s:=univ.erase (W.v m)) (f:=fun r => (W.A^k) i r * W.col8 m r)
    (fun r hr => mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hn =>
      (mem_erase.mp hr).1 (card_le_one.mp hu r (W.inN.mpr hn) _ (W.v_in m hm))))
  have he : W.col8 (m+k) i = (W.A^k) i (W.v m)*W.col8 m (W.v m) +
      ∑ r ∈ univ.erase (W.v m), (W.A^k) i r * W.col8 m r := by
    unfold col8
    rw [show m+k+1=m+1+k by omega,W.lev_long,Matrix.mul_apply,
      ← add_sum_erase _ _ (mem_univ (W.v m))]
  rw [he,neg_mul,show W.X m = -W.col8 m (W.v m) from rfl,mul_neg,neg_neg]
  exact le_add_of_nonneg_right hh

lemma wideGainDetails {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    W.v 0 ∉ W.N 2 ∧ W.v 1 ∉ W.N 3 ∧ 89/100*ρ*R*W.X 1 + W.D 1 * W.col8 2 (W.v 1) ≤ W.col8 3 (W.v 1) := by
  let u := W.v 0
  let v := W.v 1
  let B := (univ.erase v).erase u
  have nd : u ≠ v := (W.different 0 (by decide)).symm
  have hn : W.v 0 ∉ W.N 2 := by
    intro hx
    have hh := W.returnZ h (m:=0) (by decide) h0 h1 le_rfl W.hs
      (by rw [zero_mul,add_zero]; exact W.inN.mp hx)
    linarith only [hh,ht,h.pos,h.small]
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
  have ht' : 89/100*ρ*R ≤ W.A u u*W.A v v - W.A u v*W.A v u - side9 W.A B v :=
    W.wideTrace h hj ht
  have hy : W.s*W.X 1 ≤ W.col8 2 v := W.after_dip 1
  have gain : 89/100*ρ*R*W.X 1 ≤ W.col8 3 v := by
    linarith only [hv,hb,hg,mul_le_mul_of_nonneg_right ht' hx.le,
      mul_nonneg (W.ha v v) ((mul_pos W.hs hx).le.trans hy)]
  have hr := h.pos
  have hr' : 0 < ρ := by linarith only [h.rho]
  refine ⟨hn,fun hi => (W.inN.mp hi).not_ge ((by positivity : 0 ≤ 89/100*ρ*R*W.X 1).trans gain),?_⟩
  change _ + W.A v v * W.col8 2 v ≤ W.col8 3 v
  linarith only [hv,hb,hg,mul_le_mul_of_nonneg_right ht' hx.le]

lemma wideGain {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    W.v 0 ∉ W.N 2 ∧ W.v 1 ∉ W.N 3 ∧ 89/100*ρ*R*W.X 1 ≤ W.col8 3 (W.v 1) := by
  obtain ⟨ha,hb,hc⟩ := W.wideGainDetails h hj ht h0 h1
  have hh : W.s * W.X 1 ≤ W.col8 2 (W.v 1) := W.after_dip 1
  exact ⟨ha,hb,(le_add_of_nonneg_right (mul_nonneg (W.d_nn 1)
    ((mul_pos W.hs (W.xp 1 (by decide))).le.trans hh))).trans hc⟩

lemma wideThird {R ρ : ℝ} (h : W.Spectral R ρ) (hj : W.SquareBound R ρ) (hc : W.AllCost R)
    (ht : 1-36/100*R ≤ W.D 0 + W.D 1)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1)
    {q : ℕ} (hq : 3 < q) (hm : q ≤ 8) (he : W.v 3 ∈ W.N q) :
    1 < (W.N 3).card := by
  by_contra! hu
  obtain ⟨-,hn,hg⟩ := W.wideGain h hj ht h0 h1
  let v := W.v 1
  let z := W.v 3
  let L := q-3
  let d := 89/100*R
  have hr := h.pos
  have hd : 0 < d := by unfold d; positivity
  have hq' : q ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) he
  have hl : 2 ≤ L := by unfold L; omega
  have hl' : L ≤ 5 := by unfold L; omega
  have hv : d ≤ W.A v v := by
    change 89/100*R ≤ W.D 1
    linarith only [ht,h.small,show W.D 0 ≤ ρ from h.diag _]
  have hρ := hv.trans (h.diag v)
  have hx := W.xp 1 (by decide)
  have hz := W.xp 3 (by decide)
  have hpay : d^2 * W.X 1 ≤ W.col8 3 v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hx.le) hg
    have := mul_le_mul_of_nonneg_left hρ hd.le
    unfold d at this ⊢
    linarith only [this]
  have hcost : (W.A^L) z z ≤ d^L := by
    have hpow : R^L ≤ 4*d^L := by
      unfold d
      rw [mul_pow,← mul_assoc]
      have hh : (1:ℝ) ≤ 4*(89/100:ℝ)^L := by
        interval_cases L <;> norm_num
      exact le_mul_of_one_le_left (pow_nonneg hr.le _) hh
    exact le_of_mul_le_mul_left ((hc z 3 q le_rfl hq hm (W.v_in 3 (by decide)) he).trans hpow)
      (by norm_num : (0:ℝ) < 4)
  have hvz : v ≠ z := fun e => hn (by change v ∈ W.N 3; rw [e]; exact W.v_in 3 (by decide))
  have hbad : (W.A^L) z v*W.col8 3 v + (W.A^L) z z * (-W.X 3) < 0 := by
    rw [show -W.X 3 = W.col8 3 z from neg_neg _]
    have hh := pair_lower (fun r => (W.A^L) z r * W.col8 3 r) v z hvz (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hh => hr
        (card_le_one.mp hu r (W.inN.mpr hh) z (W.v_in 3 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long,show 3+1+L=q+1 by unfold L; omega]
    exact W.inN.mp he
  have hpush (k : ℕ) : d^k*(W.A^2) z v ≤ (W.A^(2+k)) z v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (2+k),Matrix.mul_apply]
      refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(2+k)) z r*W.A r v)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ v))
      rw [mul_comm _ (W.A v v)]
      exact mul_le_mul hv ih (mul_nonneg (pow_nonneg hd.le _) (powers_nn W.ha _ _ _)) (W.ha v v)
  have ha : W.X 3 ≤ (W.A^2) z v*W.X 1 := by
    have hh := W.simpleSum (by decide) h1 2 z
    change -(W.A^2) z v * W.X 1 ≤ W.col8 3 z at hh
    change -W.col8 3 z ≤ _
    linarith only [hh]
  have he' := hpush (L-2)
  rw [show 2+(L-2)=L by omega] at he'
  have hfinal : d^L*W.X 3 ≤ (W.A^L) z v*W.col8 3 v := by
    refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hd.le _)).trans ?_
    refine le_trans ?_ (mul_le_mul he' hpay (mul_nonneg (sq_nonneg d) hx.le) (powers_nn W.ha _ _ _))
    rw [show d^L = d^(L-2)*d^2 by rw [← pow_add,Nat.sub_add_cancel hl]]
    exact le_of_eq (by ring)
  linarith only [hfinal,hbad,mul_le_mul_of_nonneg_right hcost hz.le]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset
theorem next_loss8 {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let R := l a+l b+l c+l d
    R ≤ 2*s → 12*lev S l s (p+2) i j ≤ R^3*lev S l s (p-1) i j := by
  intro R hr
  classical
  let f := fun m => lev S l s m i j
  let G := dropTerm (l a) f
  have pair (m : ℕ) : f (m+1) + s*f m = (A^m) i j := lev_pair hd hs m i j
  have flags (k : ℕ) (hk : f (k+1) < 0) : 0 < f k ∧ G k < 0 ∧ 0 < G (k+1) := by
    have hleft : 0 < f k := pos_of_mul_pos_right
      (by linarith only [pair k,hk,powers_nn ha k i j] : 0 < s*f k) hs.le
    refine ⟨hleft,?_,?_⟩ <;> unfold G dropTerm
    · linarith only [hk,mul_pos (hl a) hleft]
    · linarith only [mul_neg_of_pos_of_neg hs hk, pair (k+1),powers_nn ha (k+1) i j,
        mul_neg_of_pos_of_neg (hl a) hk]
  obtain ⟨hfp,hpn,hpp⟩ := flags p hnp
  obtain ⟨_,hqn,hqp⟩ := flags q hnq
  let z := fun i' => S i i' * S⁻¹ i' j / (s+l i')
  have hf (m : ℕ) : f m = ∑ i' ∈ univ, z i' * l i'^m := by
    rw [show f m = _ from spec_apply S (fun k => l k^m/(s+l k)) i j]
    exact sum_congr rfl fun k _ => by unfold z; ring
  have ht := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  have hz := drop_pattern G (l b) (l c) (l d) (hl b) (hl c) (hl d)
    hp hq hpn hpp hqn hqp (by
      refine ⟨(((univ.erase a).erase b).erase c).erase d,
        (fun k => z k*(l k-l a)*(l k-l b)*(l k-l c)*(l k-l d)),fun k => Real.log (l k),?_,?_⟩
      · simp [card_erase_of_mem,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
      · intro m
        rw [show dropTerm (l d) (dropTerm (l c) (dropTerm (l b) G)) m = _ from ht m]
        refine sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_def_of_pos (hl k), Real.rpow_natCast])
  have hpos : -s*f (p+1) ≤ f (p+2) := by linarith only [pair (p+1),powers_nn ha (p+1) i j]
  have hpre : 0 ≤ f (p-1) + s*f (p-2) := by
    have he := pair (p-2)
    rw [show p-2+1=p-1 by omega] at he
    exact (powers_nn ha _ _ _).trans he.ge
  have ha0 := hl a
  have hb0 := hl b
  have hc0 := hl c
  have hd0 := hl d
  unfold G dropTerm at hz
  simp only [show p-2+1=p-1 by omega,show p-1+1=p by omega] at hz
  have hn : 0 ≤ f (p-1) := by
    rw [show p-1=p-2+1 by omega]
    exact no_third ha hd hl hs hnp hnq hq.ne _ (by omega) (by omega)
  obtain ⟨hF,hP⟩ := sym_bounds _ _ _ _ ha0 hb0 hc0 hd0
  change 16*cubicSum (l a) (l b) (l c) (l d) ≤ R^3 at hF
  change 256*(l a*l b*l c*l d) ≤ R^4 at hP
  have hR : 0 < R := by unfold R; positivity
  have hP' : 48*(l a*l b*l c*l d) ≤ s*R^3 := by
    linarith only [hP,mul_le_mul_of_nonneg_right hr (pow_pos hR 3).le,pow_pos hR 4]
  have hx : 0 < -f (p+1) := neg_pos.mpr hnp
  have h1 := mul_le_mul_of_nonneg_right hF hn
  unfold cubicSum at h1
  change 12*f (p+2) ≤ R^3*f (p-1)
  rcases hz with he|he
  · linarith only [he,h1,show 0 ≤ (l a+l b+l c)*(-f (p+1)) by positivity,
      show 0 ≤ (l a*l b+l a*l c+l b*l c)*f p by positivity,
      show 0 ≤ (l a*l b*l d+l a*l c*l d+l b*l c*l d)*f (p-1) by positivity,
      mul_nonneg (pow_pos hR 3).le hn]
  have h2 : -(48*(l a*l b*l c*l d))*f (p-2) ≤ R^3*f (p-1) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_right hP' hn,mul_nonneg
      (by positivity : 0 ≤ 48*(l a*l b*l c*l d)) hpre]
  linarith only [he,h1,h2,show 0 ≤ (l a+l b+l c+l d)*(-f (p+1)) by positivity,
    show 0 ≤ (l a*l b+l a*l c+l a*l d+l b*l c+l b*l d+l c*l d)*f p by positivity]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

theorem trace_bounds9 {R ρ : ℝ} (h : W.Spectral R ρ) :
    ρ^2 ≤ (W.A^2).trace ∧ (W.A^2).trace ≤ ρ ∧ (W.A^3).trace ≤ ρ*(W.A^2).trace := by
  have ht (n : ℕ) : (W.A^n).trace = ∑ i, W.l i^n := by
    have hinv := nonsing_inv_mul W.S ((isUnit_iff_isUnit_det W.S).mp W.hd.1)
    rw [W.hd.2.2, conj_pow_aux W.S _ W.hd.1, diagonal_pow, trace_mul_comm, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul, trace_diagonal]
    rfl
  obtain ⟨z,rfl,hz⟩ := h.top
  rw [ht,ht]
  refine ⟨single_le_sum (f:=fun i => W.l i^2) (fun i _ => sq_nonneg _) (mem_univ z),?_,?_⟩
  · have hh := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right (hz i) (W.hl i).le)
    rw [← mul_sum,W.norm,mul_one] at hh
    simpa only [sq] using hh
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

theorem compare9 {R ρ : ℝ} (h : W.Spectral R ρ)
    {u v : Fin 6} (hne : u ≠ v) {B : Finset (Fin 6)} (hB : B = (univ.erase v).erase u)
    (ht : 1-(W.A u u+W.A v v) ≤ 354/1000*R) (hL : inside9 W.A B ≤ 4/5*R^2) :
    W.A v u*(W.A^2) u v ≤ W.A v v*(W.A^2) u u ∧
    R^2/2 ≤ W.A u u*W.A v v-W.A u v*W.A v u-side9 W.A B v := by
  obtain ⟨h1,h2,h3,h4⟩ := pairtrace9 W.ha u v hne hB
  obtain ⟨hj0,hj1,hm1⟩ := W.trace_bounds9 h
  have hn (i) : 0 ≤ side9 W.A B i := sum_nonneg fun k _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  rw [h1]
  exact trace_scalar9 h.pos (by linarith only [h.rho]) h.small (h.diag u) (h.diag v)
    ht hL (show 0 ≤ inside9 W.A B from sum_nonneg fun i _ => hn i) (hn u) h3 h4 hj0 hj1 hm1

theorem low_pair9 {R ρ : ℝ} (h : W.Spectral R ρ)
    {u v : Fin 6} (hne : u ≠ v) {B : Finset (Fin 6)} (hB : Bᶜ = {u,v})
    (ht : ∑ i ∈ B, W.A i i ≤ 354/1000*R)
    {w : Fin 6} (hw : w ∈ B) (hs : ∀ i ∈ B.erase w, 9*(W.A^2) i i ≤ R^2) :
    W.A v u*(W.A^2) u v ≤ W.A v v*(W.A^2) u u ∧
    W.A v u*((W.A^2) v v+R^2/2) ≤ W.A v v*(W.A^2) v u ∧
    R^2/2 ≤ W.A u u*W.A v v-W.A u v*W.A v u-side9 W.A B v := by
  have hb : B = (univ.erase v).erase u := by
    rw [← compl_compl B,hB]
    ext i
    simp
  have hc : B.card = 4 := by
    rw [hb,card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ _⟩)]
    simp
  have hh := sum_add_sum_compl B (fun i => W.A i i)
  rw [W.tr,hB,sum_pair hne] at hh
  obtain ⟨h1,h2⟩ := W.compare9 h hne hb (by linarith only [ht,hh]) (inside_le9 W.ha h.pos hc hw ht hs)
  refine ⟨h1,?_,h2⟩
  have hx := pair_lower (fun k => W.A v k*W.A k u) u v hne (fun k _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  rw [← Matrix.mul_apply,← sq W.A] at hx
  rw [(pairtrace9 W.ha u v hne hb).2.1]
  linarith only [mul_le_mul_of_nonneg_left hx (W.ha v v),mul_le_mul_of_nonneg_left h2 (W.ha v u)]

theorem jump9 (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1)
    (i : Fin 6) (G : ℝ)
    (hg : W.A (W.v 1) (W.v 0)*((W.A^2) i (W.v 1)+G) ≤ W.D 1*(W.A^2) i (W.v 0)) :
    G*W.X 1 ≤ lev W.S W.l W.s 4 i W.j := by
  let u := W.v 0
  let v := W.v 1
  have hn := W.different 0 (by decide)
  have hh := W.only_lower (W.v_in 0 (by decide)) h0 hn
  have hd : W.D 1 * W.X 1 ≤ W.A v u*(W.s*W.X 0) := by
    unfold X D u v
    linarith only [mul_le_mul_of_nonneg_left hh W.hs.le,
      congrArg (fun y => W.A (W.v 1) (W.v 1)*y) (lev_pair W.hd W.hs 1 (W.v 1) W.j),
      mul_nonneg (W.ha (W.v 1) (W.v 1)) (powers_nn W.ha 1 (W.v 1) W.j),
      mul_neg_of_pos_of_neg W.hs (W.neg 1 (by decide))]
  have hy : W.D 1 * W.X 1 ≤ W.A v u*lev W.S W.l W.s 2 u W.j :=
    hd.trans (mul_le_mul_of_nonneg_left (W.after_dip 0) (W.ha v u))
  have hk := pair_lower (fun k => (W.A^2) i k * lev W.S W.l W.s 2 k W.j) u v hn.symm (by
    intro k _ hk
    exact mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h =>
      hk (card_le_one.mp h1 k ((W.inN (m:=1)).mpr h) _ (W.v_in 1 (by decide)))))
  rw [← Matrix.mul_apply,← W.lev_long] at hk
  change W.A v u*((W.A^2) i v+G) ≤ W.D 1*(W.A^2) i u at hg
  rw [show lev W.S W.l W.s 2 v W.j = -W.X 1 by simp [v,X]] at hk
  apply le_of_mul_le_mul_left _ (show 0 < W.A v u from W.edge 0 (by decide))
  change _ ≤ W.A v u*lev W.S W.l W.s (2+2) i W.j
  linarith only [mul_le_mul_of_nonneg_left hk (W.ha v u),
    mul_le_mul_of_nonneg_left hy (powers_nn W.ha 2 i u),mul_le_mul_of_nonneg_right hg (W.xp 1 (by decide)).le]

lemma highSquare {R ρ : ℝ} (h : W.Spectral R ρ) (hs : 89/100*R ≤ W.s)
    {i : Fin 6} {p q : ℕ} (hp : 2 ≤ p) (hq : p < q) (hi : i ∈ W.N p) (hj : i ∈ W.N q) :
    9*(W.A^2) i i ≤ R^2 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hn := W.inN.mp hi
  have hm := W.inN.mp hj
  have hh := next_loss8 W.ha W.hd W.hl W.hs i W.j hp hq hn hm a b c d hab hac had hbc hbd hcd
  rw [← hR] at hh
  have hr := h.pos
  have hf := hh (by linarith only [hs,hr])
  have h0 := no_third W.ha W.hd W.hl W.hs hn hm hq.ne (p-2) (by omega) (by omega)
  rw [show p-2+1=p-1 by omega] at h0
  have h1 := lev_pair W.hd W.hs (p-1) i W.j
  rw [show p-1+1=p by omega] at h1
  have h2 : 0 < lev W.S W.l W.s p i W.j := pos_of_mul_pos_right
    (by linarith only [lev_pair W.hd W.hs p i W.j,hn,powers_nn W.ha p i W.j] :
      0 < W.s*lev W.S W.l W.s p i W.j) W.hs.le
  have hy : W.s*lev W.S W.l W.s (p-1) i W.j < (W.A^(p-1)) i W.j := by linarith only [h1,h2]
  have hp' := (mul_nonneg W.hs.le h0).trans_lt hy
  have ht := single_le_sum (s:=univ) (f:=fun r => (W.A^2) i r*(W.A^(p-1)) r W.j)
    (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  rw [← Matrix.mul_apply,← pow_add,show 2+(p-1)=p+1 by omega] at ht
  apply le_of_mul_le_mul_right _ (mul_pos hr hp')
  linarith only [mul_le_mul_of_nonneg_left ht W.hs.le,mul_le_mul_of_nonneg_left hf W.hs.le,
    mul_lt_mul_of_pos_left hy (pow_pos hr 3),
    mul_le_mul_of_nonneg_right (show 9*R ≤ 12*W.s by linarith only [hs,hr])
      (mul_nonneg (powers_nn W.ha 2 i i) hp'.le),
    mul_le_mul_of_nonneg_left (show (W.A^(p+1)) i W.j ≤ lev W.S W.l W.s (p+2) i W.j by
      linarith only [lev_pair W.hd W.hs (p+1) i W.j,mul_neg_of_pos_of_neg W.hs hn]) W.hs.le]

noncomputable def hits (i : Fin 6) := ((Icc 2 8).filter (fun m => W.v m = i)).card

lemma twoShape (hc : (W.suffix 2).card ≤ 4) :
    (W.suffix 2).card = 4 ∧ ∃ w ∈ W.suffix 2, ∀ i ∈ (W.suffix 2).erase w, 1 < W.hits i := by
  let B := W.suffix 2
  have hs : 7 = ∑ i ∈ B, W.hits i := by
    have hh := card_eq_sum_card_fiberwise (s:=Icc 2 8) (f:=W.v) (t:=B)
      (fun m hm => mem_image_of_mem W.v hm)
    rw [Nat.card_Icc] at hh
    exact hh
  have hu (i) : W.hits i ≤ 2 := by
    refine le_trans (card_le_card (filter_subset_filter _ ?_)) (W.counts i)
    intro k hk
    exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
  have hb : B.card = 4 := by
    have hh := sum_le_sum (s:=B) (fun i _ => hu i)
    rw [sum_const,smul_eq_mul] at hh
    change B.card ≤ 4 at hc
    omega
  have hw : ∃ w ∈ B, W.hits w ≤ 1 := by
    by_contra! hn
    have hh := sum_le_sum (s:=B) (fun i hi => (show 2 ≤ W.hits i from hn i hi))
    rw [sum_const,smul_eq_mul,hb] at hh
    omega
  obtain ⟨w,hw,hw'⟩ := hw
  refine ⟨hb,w,hw,?_⟩
  intro i hi
  change i ∈ B.erase w at hi
  have hh := sum_le_sum (s:=(B.erase w).erase i) (fun j _ => hu j)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi,card_erase_of_mem hw,hb] at hh
  rw [← add_sum_erase _ _ hw,← add_sum_erase _ _ hi] at hs
  omega

lemma noZeroThird {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (hu : W.v 0 ∉ W.suffix 2) (hv : W.v 1 ∉ W.suffix 2)
    (h0 : (W.N 0).card ≤ 1) (h1 : (W.N 1).card ≤ 1) :
    W.v 0 ∉ W.N 3 := by
  intro hn
  obtain ⟨R,ρ,h,-,-,-⟩ := W.twoWitness
  obtain ⟨hb,w,hw,ht⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hs : 89/100*R ≤ W.s := by
    have hx : W.D 0 < W.s := W.fresh_lt (m:=1) hn (W.near (W.v_in 0 (by decide)))
    linarith only [hx,W.wideMass h le_rfl hq hm he hb hu hv,h.small,show W.D 1 ≤ ρ from h.diag _]
  have hd : ∑ i ∈ W.suffix 2, W.A i i ≤ 354/1000*R := by
    refine (W.suffix_cost 2).trans ?_
    by_contra! hh
    have hr := h.pos
    linarith only [h.thin 2 q le_rfl hq hm he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 354/1000*R) hh.le 2]
  have hn' : W.v 0 ≠ W.v 1 := (W.different 0 (by decide)).symm
  have hc : (W.suffix 2)ᶜ = {W.v 0,W.v 1} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,hb,card_pair hn']; decide
  have hf (i) (hi : i ∈ (W.suffix 2).erase w) : 9*(W.A^2) i i ≤ R^2 := by
    obtain ⟨p,r,hp,hr,hne⟩ := one_lt_card_iff.mp (ht i hi)
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hr,er⟩ := mem_filter.mp hr
    obtain ⟨hp,hp'⟩ := mem_Icc.mp hp
    obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
    have hip : i ∈ W.N p := ep ▸ W.v_in p hp'
    have hir : i ∈ W.N r := er ▸ W.v_in r hr'
    rcases lt_or_gt_of_ne hne with e|e
    · exact W.highSquare h hs hp e hip hir
    exact W.highSquare h hs hr e hir hip
  have hg := (W.low_pair9 h hn' hc hd hw hf).1
  have ha := W.jump9 h0 h1 (W.v 0) 0 (by rw [add_zero]; exact hg)
  rw [zero_mul] at ha
  exact (W.inN.mp hn).not_ge ha

lemma combinePair {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ W.s) (m : ℕ) (i : Fin 6)
    (hi : 0 ≤ W.col8 (m+1) i) : 0 ≤ W.col8 (m+1) i + z*W.col8 m i := by
  rcases le_total 0 (W.col8 m i) with h|h
  · exact add_nonneg hi (mul_nonneg hz h)
  have he : 0 ≤ W.col8 (m+1) i + W.s*W.col8 m i := by
    unfold col8
    rw [lev_pair W.hd W.hs]
    exact powers_nn W.ha _ _ _
  linarith only [he,mul_le_mul_of_nonpos_right hs h]

lemma tripleNN {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ}
    (hall : ∀ x ∈ W.N (m+2), ∃ q, m+2 < q ∧ x ∈ W.N q)
    {z : ℝ} (hz : R/4 ≤ z) (hs : z ≤ W.s) (i : Fin 6) :
    0 ≤ W.col8 (m+2) i + z*W.col8 (m+1) i + z^2*W.col8 m i := by
  have h0 := h.pos
  have hz0 : 0 ≤ z := by linarith only [hz,h0]
  by_cases hi : i ∈ W.N (m+2)
  · obtain ⟨q,hq,hi'⟩ := hall i hi
    have hu : 0 ≤ W.col8 (m+1) i :=
      le_of_not_gt fun h' => W.near (W.inN.mpr h') hi
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hr⟩ := h.quart
    have hl := small_loss W.ha W.hd W.hl W.hs i W.j (by omega : 2 ≤ m+2)
      hq (W.inN.mp hi) (W.inN.mp hi') a b c d hab hac had hbc hbd hcd
    rw [← hr,show m+2-1=m+1 by omega] at hl
    have hsq : R^2 ≤ 16*z^2 := by
      linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ R/4) hz 2]
    apply le_of_mul_le_mul_left _ W.hs
    unfold col8 at hu ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right hsq (powers_nn W.ha (m+1) i W.j),
      congrArg (fun x => z^2*x) (lev_pair W.hd W.hs (m+1) i W.j),
      mul_le_mul_of_nonneg_right hs (mul_nonneg hz0 hu)]
  have ht : 0 ≤ W.col8 (m+2) i := le_of_not_gt fun h' => hi (W.inN.mpr h')
  rcases le_total 0 (W.col8 m i) with hu|hu
  · exact add_nonneg (W.combinePair hz0 hs (m+1) i ht) (mul_nonneg (sq_nonneg z) hu)
  have hp : 0 ≤ W.col8 (m+1) i + W.s*W.col8 m i := by
    unfold col8
    rw [lev_pair W.hd W.hs]
    exact powers_nn W.ha _ _ _
  linarith only [ht,mul_nonneg hz0 hp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hs hu) hz0]

theorem tripleFuture {R ρ : ℝ} (h : W.Spectral R ρ) {m : ℕ}
    (hall : ∀ x ∈ W.N (m+2), ∃ q, m+2 < q ∧ x ∈ W.N q)
    {k : ℕ} (hk : m ≤ k) {w : Fin 6} (hw : w ∈ W.N (k+3))
    (hf : w ∉ W.N (k+1)) (hf' : w ∉ W.N k) : W.A w w < R/4 := by
  by_contra! hz
  let z := W.A w w
  let G := fun n i => W.col8 (n+2) i + z*W.col8 (n+1) i + z^2*W.col8 n i
  have hg (n : ℕ) (i) : G (n+1) i = ∑ j, W.A i j*G n j := by
    unfold G col8
    simp_rw [mul_add,mul_left_comm (W.A i _) z,mul_left_comm (W.A i _) (z^2),
      sum_add_distrib,← mul_sum,← Matrix.mul_apply,← lev_next W.hd]
  have hn (r : ℕ) (hr : m ≤ r) (i) : 0 ≤ G r i := by
    induction r,hr using Nat.le_induction generalizing i with
    | base => exact W.tripleNN h hall hz (W.fresh_lt hw hf).le i
    | succ r hr ih =>
      rw [hg]
      exact sum_nonneg fun j _ => mul_nonneg (W.ha _ _) (ih j)
  have hh : z*G k w ≤ G (k+1) w := by
    rw [hg]
    exact single_le_sum (f:=fun i => W.A w i*G k i)
      (fun _ _ => mul_nonneg (W.ha _ _) (hn k hk _)) (mem_univ w)
  have hpos : 0 ≤ W.col8 k w := le_of_not_gt fun h' => hf' (W.inN.mpr h')
  have hneg : W.col8 (k+3) w < 0 := W.inN.mp hw
  have hz0 : 0 ≤ z := W.ha _ _
  unfold G at hh
  linarith only [hh,mul_nonneg (pow_nonneg hz0 3) hpos,hneg]

end NLA.Statements.MF15.Eight
