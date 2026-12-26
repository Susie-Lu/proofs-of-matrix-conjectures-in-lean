import MF15Proof.LargeReturns

/-! Propagate recovery through high rows and compare rotated paths. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
structure Small (W : Eight) (R ρ : ℝ) (q : ℕ) : Prop where
  h : W.Spectral R ρ
  hq : 2 < q
  hm : q ≤ 8
  he : W.v q = W.v 2
  hs : W.s < 4/5*R

namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma card : (W.suffix 2).card = 4 := (W.twoShape (W.suffix_card D.h le_rfl D.hq D.hm D.he)).1

lemma under : W.s ≤ 89/100*R := by linarith only [D.hs,D.h.pos]

lemma high {x} (hx : x ∉ W.suffix 2) : 89/100*R ≤ W.A x x :=
  W.highOutside D.h le_rfl D.hq D.hm D.he D.card hx

lemma back {k : ℕ} {x} (hx : x ∉ W.suffix 2) (hn : x ∈ W.N (k+2)) : x ∈ W.N k :=
  Classical.byContradiction fun hh => (W.fresh_lt hn hh).not_ge (D.under.trans (D.high hx))

lemma inside {k : ℕ} (hk : 2 ≤ k) {x} (hx : x ∈ W.suffix 2) (hn : x ∈ W.N k) :
    x = W.v k := by
  by_cases h1 : ∀ y ∈ W.N 1, y ∉ W.suffix 2
  · obtain ⟨t,ht,ht'⟩ := W.earlyMeet D.hq D.hm D.he h1
    rcases (W.earlyFill D.card ht' ht x hx).1 k hn with ⟨_,_,e⟩|⟨e,_⟩
    · exact e.symm
    omega
  push Not at h1
  obtain ⟨t,ht,ht'⟩ := h1
  rcases (W.innerFill D.card ht' ht x hx).1 k hn with ⟨_,_,e⟩|⟨e,_⟩
  · exact e.symm
  omega

lemma unique {k : ℕ} (hk : 4 ≤ k) : (W.N k).card ≤ 1 := by
  have h (x) (hn : x ∈ W.N k) : x = W.v k := by
    by_cases hx : x ∈ W.suffix 2
    · exact D.inside (by omega) hx hn
    have h2 : x ∈ W.N (k-2) := D.back hx (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)])
    have h4 : x ∈ W.N (k-4) := D.back hx (by rwa [show k-4+2=k-2 by omega])
    exact ((W.inN.mp hn).not_ge (no_third W.ha W.hd W.hl W.hs
      (W.inN.mp h2) (W.inN.mp h4) (by omega) k (by omega) (by omega))).elim
  exact card_le_one.mpr fun i hi j hj => (h i hi).trans (h j hj).symm

lemma only : (∀ k x, x ∉ W.suffix 2 → x ∈ W.N (k+2) → x ∈ W.N k) ∧
    ∀ k, 4 ≤ k → k ≤ 8 → W.N k = {W.v k} := by
  refine ⟨fun _ _ => D.back,fun k hk hm => ?_⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨W.v_in k hm,
    fun _ hi => card_le_one.mp (D.unique hk) _ hi _ (W.v_in k hm)⟩

lemma highPair {x v} (hx : x ∉ W.suffix 2) (hv : v ∉ W.suffix 2) (hne : x ≠ v) :
    W.A v x*W.A x v ≤ W.A x x*(W.A v v-89/100*R) := by
  have ht : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,D.card,card_pair hne]; decide
  have hs := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
  rw [ht,sum_pair hne,W.tr] at hs
  have hr := D.h.pos
  have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
    by_contra! hh
    linarith only [D.h.thin 2 q le_rfl D.hq D.hm D.he,
      pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
  have hh : 89/100*R ≤ W.A x x+W.A v v-ρ := by
    linarith only [hs,(W.suffix_cost 2).trans hl.le,D.h.small]
  linarith only [W.two_sum D.h hne,mul_le_mul (D.h.diag x) hh (by positivity)
    (by linarith only [D.h.rho])]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma second (j : Fin 6) : W.s*(-W.col8 1 j) ≤ W.col8 2 j := by
  unfold col8
  linarith only [lev_pair W.hd W.hs 2 j W.j,powers_nn W.ha 2 j W.j]

lemma iLoss (v : Fin 6) :
    -(W.s*(W.A^2) v W.j) ≤ W.A v (W.v 2)*W.col8 2 (W.v 2) := by
  let i := W.v 2
  have hiq : W.v 2 ∈ W.N q := D.he ▸ W.v_in q D.hm
  have h0 : 0 ≤ W.col8 0 i := no_third W.ha W.hd W.hl W.hs (W.neg 2 (by decide))
    (W.inN.mp hiq) D.hq.ne 0 (by decide) (by have := D.hq; omega)
  have h1 : W.col8 1 i ≤ W.A i W.j := by
    have hh : W.col8 1 i+W.s*W.col8 0 i = (W.A^1) i W.j := lev_pair W.hd W.hs 1 i W.j
    rw [pow_one] at hh
    linarith only [hh,mul_nonneg W.hs.le h0]
  have h2 := D.second i
  change _ ≤ W.A v i*W.col8 2 i
  linarith only [mul_le_mul_of_nonneg_left (square_edge W.ha v i W.j) W.hs.le,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg W.hs.le (W.ha v i)),
    mul_le_mul_of_nonneg_left h2 (W.ha v i)]

lemma adjust (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v x : Fin 6}
    (hv : v ∈ W.N 1) (hx : x ∉ W.suffix 2) (hne : x ≠ v) :
    -(W.A v v-89/100*R)*W.s*(-W.col8 1 v) ≤ W.A v x*W.col8 2 x := by
  have hp := D.high (hd v hv)
  have hv' : 0 < -W.col8 1 v := neg_pos.mpr (W.inN.mp hv)
  by_cases hn : x ∈ W.N 2
  · have ht : (W.suffix 2)ᶜ = {x,v} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
        (singleton_subset_iff.mpr (mem_compl.mpr (hd v hv)))) ?_
      rw [card_compl,D.card,card_pair hne]; decide
    have h (y) (hy : y ∈ W.N 1) : y = v := by
      have hh := mem_compl.mpr (hd _ hy)
      rw [ht,mem_insert,mem_singleton] at hh
      exact hh.resolve_left fun e => W.near hy (e.symm ▸ hn)
    have hu : (W.N 1).card ≤ 1 := card_le_one.mpr fun i hi j hj => (h i hi).trans (h j hj).symm
    have hlow := W.only_lower hv hu hne
    change W.A x x*W.col8 1 x+W.A x v*W.col8 1 v ≤ W.col8 2 x at hlow
    have ha := lt_of_lt_of_le (by have := D.h.pos; positivity : 0 < 89/100*R) (D.high hx)
    have hneg : W.col8 2 x < 0 := W.inN.mp hn
    apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left (D.second x) (mul_nonneg ha.le (W.ha v x)),
      mul_le_mul_of_nonneg_left hlow (mul_nonneg W.hs.le (W.ha v x)),
      mul_le_mul_of_nonneg_right (D.highPair hx (hd _ hv) hne) (mul_pos W.hs hv').le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg W.hs.le (W.ha v x)) hneg.le]
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hp)) W.hs.le) hv'.le).trans
      (mul_nonneg (W.ha v x) (le_of_not_gt fun hh => hn (W.inN.mpr hh)))

lemma gain (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v} (hv : v ∈ W.N 1) :
    89/100*R*W.s*(-W.col8 1 v) ≤ W.col8 3 v := by
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,D.card]; decide
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have ht : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hx
      (singleton_subset_iff.mpr (mem_compl.mpr (hd v hv)))) ?_
    rw [hcard,card_pair hne]
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hvi : v ≠ i := fun e => hd _ hv (e.symm ▸ hi)
  have hxi : x ≠ i := fun e => mem_compl.mp hx (e.symm ▸ hi)
  have hsub : W.N 2 ⊆ {x,v,i} := by
    intro j hj
    by_cases hs : j ∈ W.suffix 2
    · simp [D.inside (by decide) hs hj,i]
    have hh := mem_compl.mpr hs
    rw [ht,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl <;> simp
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A v r*W.col8 2 r)
    (subset_univ ({x,v,i} : Finset _)) (fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr (hsub (W.inN.mpr h'))))
  rw [sum_insert (by simp [hne,hxi] : x ∉ ({v,i} : Finset _)),sum_pair hvi] at keep
  have hs : (∑ r, W.A v r*W.col8 2 r) = W.col8 3 v := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  have hp : W.col8 2 v+W.s*W.col8 1 v = (W.A^2) v W.j := lev_pair W.hd W.hs 2 v W.j
  have hl : -(W.s*(W.A^2) v W.j) ≤ W.A v i*W.col8 2 i := D.iLoss v
  linarith only [keep,hs,hl,D.adjust hd hv (mem_compl.mp hx) hne,
    congrArg (fun y => W.A v v*y) hp,
    mul_le_mul_of_nonneg_right (D.under.trans (D.high (hd _ hv))) (powers_nn W.ha 2 v W.j)]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma steady (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v} (hv : v ∈ W.N 1) (k : ℕ) :
    (89/100*R)^k*(W.s*(-W.col8 1 v)) ≤ W.col8 (2+k) v := by
  let d := 89/100*R
  have he := D.high (hd v hv)
  have hs : W.s ≤ d := D.under
  have hh (m : ℕ) : (d-W.s)*W.col8 (m+1) v+d*W.s*W.col8 m v ≤ W.col8 (m+2) v := by
    have h' : d*(W.A^(m+1)) v W.j ≤ (W.A^(m+2)) v W.j := by
      refine le_trans (mul_le_mul_of_nonneg_right he (powers_nn W.ha _ _ _)) ?_
      rw [pow_succ' W.A (m+1),Matrix.mul_apply]
      exact single_le_sum (f:=fun i => W.A v i * (W.A^(m+1)) i W.j)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
    unfold col8
    linarith only [h',lev_pair W.hd W.hs (m+2) v W.j,
      congrArg (fun x => d*x) (lev_pair W.hd W.hs (m+1) v W.j)]
  let C := W.s*(-W.col8 1 v)
  suffices h : d^k*C ≤ W.col8 (2+k) v ∧ d^(k+1)*C ≤ W.col8 (2+k+1) v from h.1
  induction k with
  | zero =>
    simp only [pow_zero,one_mul,pow_one,Nat.add_zero,Nat.zero_add]
    exact ⟨D.second v,by unfold d C; rw [← mul_assoc]; exact D.gain hd hv⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h1 := mul_le_mul_of_nonneg_left ih.1 (mul_nonneg (W.hs.le.trans hs) W.hs.le)
    have h2 := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hs)
    rw [pow_succ d k] at h2
    rw [pow_succ,pow_succ,← Nat.add_assoc 2 k 1]
    linarith only [h1,h2,hh (2+k)]

lemma single (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {m : ℕ} (hm : 3 ≤ m) :
    (W.N m).card ≤ 1 := by
  by_cases h : 4 ≤ m
  · exact D.unique h
  have e : m = 3 := by omega
  subst m
  have he (x) (hx : x ∈ W.N 3) : x = W.v 3 := by
    by_cases hy : x ∈ W.suffix 2
    · exact D.inside (by decide) hy hx
    have hn := D.back (k:=1) hy hx
    have hp : 0 < -W.col8 1 x := neg_pos.mpr (W.inN.mp hn)
    have hr := D.h.pos
    have hs := W.hs
    exact ((W.inN.mp hx).not_ge ((by positivity : 0 ≤ 89/100*R*W.s*(-W.col8 1 x)).trans
      (D.gain hd hn))).elim
  exact card_le_one.mpr fun i hi j hj => (he i hi).trans (he j hj).symm

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix
theorem pre_ratio {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {i j : Fin 6}
    {p q : ℕ} (_hp : 3 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b : Fin 6) (hab : a ≠ b)
    {m : ℕ} (hm : 2 ≤ m) (hmp : m < p) :
    lev S l s (m+1) i j ≤ (l a+l b)*lev S l s m i j := by
  classical
  let f := fun m => lev S l s m i j
  let G := fun m => f (m+1) - l a*f m
  have pair (m : ℕ) : f (m+1) + s*f m = (A^m) i j := lev_pair hd hs m i j
  have flags (k : ℕ) (hk : f (k+1) < 0) : G k < 0 ∧ 0 < G (k+1) := by
    have hleft : 0 < f k := pos_of_mul_pos_right (by linarith only [pair k,hk, powers_nn ha k i j] : 0 < s*f k) hs.le
    unfold G
    constructor
    · linarith only [hk,mul_pos (hl a) hleft]
    · linarith only [mul_neg_of_pos_of_neg hs hk, pair (k+1),powers_nn ha (k+1) i j,
        mul_neg_of_pos_of_neg (hl a) hk]
  obtain ⟨hpn,hpp⟩ := flags p hnp
  obtain ⟨hqn,hqp⟩ := flags q hnq
  let u := (univ.erase a).erase b
  let c := fun k => S i k*S⁻¹ k j / (s+l k)*(l k-l a)*(l k-l b)
  let F := fun x => ∑ k ∈ u, c k*Real.exp (Real.log (l k)*x)
  have hf (m : ℕ) : F m = G (m+1) - l b * G m := by
    unfold F G f
    rw [sum_subset (subset_univ u) (by
      intro k _ hk
      simp [u] at hk
      by_cases e : k=b
      · simp [e,c]
      · simp [hk e,c])]
    simp only [lev,spec_apply,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_def_of_pos (hl k),Real.rpow_natCast,pow_succ,pow_succ]
    unfold c
    ring
  have hw : 0 < F p := by rw [hf]; linarith [mul_neg_of_pos_of_neg (hl b) hpn]
  obtain ⟨z,hz,hz'⟩ := expZeros u c (fun k => Real.log (l k)) p hw.ne'
  have hu : u.card = 4 := by simp [u,card_erase_of_mem,hab.symm]
  have nn (n : ℕ) (hn : 1 ≤ n) (hnp' : n ≤ p) : 0 ≤ f n := by
    rw [← Nat.sub_add_cancel hn]
    exact no_third ha hd hl hs hnp hnq hq.ne _ (by omega) (by omega)
  have hc : Continuous F := by unfold F; fun_prop
  by_contra! he
  change (l a+l b)*f m < f (m+1) at he
  have hk : 0 ≤ F (↑(m-1 : ℕ)) := by
    rw [hf,show m-1+1=m by omega]
    unfold G
    rw [show m-1+1=m by omega]
    linarith only [he,mul_nonneg (mul_pos (hl a) (hl b)).le (nn (m-1) (by omega) (by omega))]
  have hg : 0 ≤ G m := by
    unfold G
    linarith only [he,mul_nonneg (hl b).le (nn m (by omega) hmp.le)]
  obtain ⟨r,hr,hr',hrn⟩ := neg_diff G (hl b).le hg hmp.le hpn
  obtain ⟨t,ht,ht',htn⟩ := neg_diff G (hl b).le hpp.le hq hqn
  have h4 : 4 ≤ z.card := by
    refine four_cross hc z hz' (a := ↑(m-1 : ℕ)) (b := r) (c := p) (d := t) (e := q)
      (by exact_mod_cast (by omega : m-1 < r)) (by exact_mod_cast hr') (by exact_mod_cast (show p < t from ht)) (by exact_mod_cast ht')
      hk (by rw [hf]; exact hrn) hw (by rw [hf]; exact htn) ?_
    rw [hf]
    linarith only [mul_neg_of_pos_of_neg (hl b) hqn,hqp]
  omega

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}
theorem pathW_split (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathW A v a c = pathW A v a b * pathW A v b c := by
  unfold pathW
  rw [prod_Ico_consecutive _ hab hbc]

theorem pathW_succ (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6)
    {a b : ℕ} (hab : a ≤ b) :
    pathW A v a (b+1) = pathW A v a b * A (v (b+1)) (v b) := by
  unfold pathW
  rw [prod_Ico_succ_top hab]

theorem pathW_nn (ha : ∀ i j, 0 ≤ A i j) (v : ℕ → Fin 6) (a b : ℕ) : 0 ≤ pathW A v a b :=
  prod_nonneg fun _ _ => ha _ _

theorem pathW_power (ha : ∀ i j, 0 ≤ A i j) (v : ℕ → Fin 6)
    {a b : ℕ} (hab : a ≤ b) : pathW A v a b ≤ (A^(b-a)) (v b) (v a) := by
  induction b,hab using Nat.le_induction with
  | base => simp [pathW]
  | succ b hb ih =>
    rw [pathW_succ A v hb, mul_comm,show b+1-a=b-a+1 by omega,pow_succ',Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_left ih (ha _ _)).trans (single_le_sum
      (f := fun k => A (v (b+1)) k * (A^(b-a)) k (v a))
      (fun k _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ (v b)))

theorem pathW_push (ha : ∀ i j, 0 ≤ A i j) (v : ℕ → Fin 6)
    {a b : ℕ} (hab : a ≤ b) (g : ℕ) (j : Fin 6) :
    pathW A v a b * (A^g) (v a) j ≤ (A^(b-a+g)) (v b) j := by
  rw [pow_add, Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_right (pathW_power ha v hab) (powers_nn ha _ _ _)).trans
    (single_le_sum (f := fun k => (A^(b-a)) (v b) k * (A^g) k j)
    (fun k _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ (v a)))

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma relayCost {R ρ : ℝ} (h : W.Spectral R ρ)
    {p q L : ℕ} (hL : 2 ≤ L) (hlp : L < p) (hpq : p < q)
    (hm : q ≤ 8) (he : W.v q = W.v p) :
    6 * (W.A^L) (W.v p) (W.v p) ≤ W.s*R^(L-1) := by
  let i := W.v p
  let f := fun n => lev W.S W.l W.s n i W.j
  let y := fun n => (W.A^n) i W.j
  have hn := W.neg p (by omega)
  have hn' := W.neg q hm
  rw [he] at hn'
  have hf (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ p) : 0 ≤ f k := by
    rw [← Nat.sub_add_cancel hk]
    exact no_third W.ha W.hd W.hl W.hs hn hn' hpq.ne _ (by omega) (by omega)
  have pair (k : ℕ) : f (k+1)+W.s*f k = y k := lev_pair W.hd W.hs _ _ _
  have ha : y p < W.s*f p := by linarith only [pair p,show f (p+1) < 0 from hn]
  have ht : 0 < f p := pos_of_mul_pos_right ((powers_nn W.ha p i W.j).trans_lt ha) W.hs.le
  have hr := h.pos
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
  have hx := (tight_local W.ha W.hd W.hl W.hs _ _ (by omega : 3 ≤ p) hpq hn hn' a b c d
    hab hac had hbc hbd hcd).1
  rw [← hR] at hx
  change 6*f p ≤ R*f (p-1) at hx
  obtain ⟨u,v,hne,hu⟩ := h.duo
  have step (k : ℕ) (hk : 2 ≤ k) (hk' : k < p) : 2*f (k+1) ≤ R*f k := by
    have hb : f (k+1) ≤ (W.l u+W.l v)*f k := pre_ratio W.ha W.hd W.hl W.hs
      (by omega : 3 ≤ p) hpq hn hn' u v hne hk hk'
    linarith only [hb,mul_le_mul_of_nonneg_right hu (hf k (by omega) hk'.le)]
  let n := p-L
  have hn : 1 ≤ n := by unfold n; omega
  have en : L+n = p := by unfold n; omega
  have hb (k : ℕ) (hk : n+1+k ≤ p) :
      f (n+1+k) ≤ R^k * f (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      have hh := step (n+1+k) (by omega) (by omega)
      exact (show f (n+1+k+1) ≤ R*f (n+1+k) by
        linarith only [hh,hf (n+1+k+1) (by omega) (by omega)]).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) hr.le)
  have hu' := hb (L-2) (by omega)
  rw [show n+1+(L-2)=p-1 by omega] at hu'
  have hz : 6*f p ≤ R^(L-1)*f (n+1) := by
    rw [show L-1=L-2+1 by omega,pow_succ',mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left hu' hr.le)
  have hpush : (W.A^L) i i * f (n+1) ≤ y p := by
    have hk : f (n+1) ≤ y n := by
      linarith only [pair n,mul_nonneg W.hs.le (hf n hn (by omega))]
    refine le_trans (mul_le_mul_of_nonneg_left hk (powers_nn W.ha _ _ _)) ?_
    unfold y
    rw [← en,pow_add,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^L) i r*(W.A^n) r W.j)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i)
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right
    ((by positivity : 0 < 6*f p).trans_le hz) (pow_pos hr _).le)
  change 6*(W.A^L) i i*f (n+1) ≤ _
  linarith only [hpush,ha,mul_le_mul_of_nonneg_left hz W.hs.le]

lemma relayRotate {i k b : ℕ} (hi : i ≤ k) (hk : k ≤ b) :
    W.A (W.v i) (W.v b) * pathW W.A W.v i b ≤
      (W.A^(b+1-i)) (W.v k) (W.v k) := by
  have edge : W.A (W.v i) (W.v b) * pathW W.A W.v k b ≤
      (W.A^(b-k+1)) (W.v i) (W.v k) := by
    refine (mul_le_mul_of_nonneg_left (pathW_power W.ha W.v hk) (W.ha _ _)).trans ?_
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f:=fun r => W.A (W.v i) r * (W.A^(b-k)) r (W.v k))
      (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ (W.v b))
  have hp := pathW_push W.ha W.v hi (b-k+1) (W.v k)
  rw [show k-i+(b-k+1)=b+1-i by omega] at hp
  rw [pathW_split W.A W.v hi hk]
  linarith only [hp,mul_le_mul_of_nonneg_left edge (pathW_nn W.ha W.v i k)]

lemma oneLoss {m : ℕ} (hu : (W.N m).card ≤ 1) (hm : m ≤ 8)
    (B : Finset (Fin 6)) (hB : W.v m ∉ B)
    (g : Fin 6 → ℝ) (hg : ∀ r, 0 ≤ g r) :
    (∑ r ∈ B, g r * W.col8 m r) - g (W.v m)*W.X m ≤
      ∑ r, g r * W.col8 m r := by
  have hh : (∑ r ∈ insert (W.v m) B, g r * W.col8 m r) ≤
      ∑ r, g r * W.col8 m r := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn =>
      mul_nonneg (hg r) (le_of_not_gt fun hx => ?_)
    exact hn (mem_insert.mpr (.inl (card_le_one.mp hu r
      (W.inN.mpr hx) _ (W.v_in m hm))))
  rw [sum_insert hB] at hh
  rw [show W.X m = -W.col8 m (W.v m) from rfl,mul_neg,sub_neg_eq_add,add_comm]
  exact hh

def lateIn (i L : ℕ) : Prop :=
  ∃ k ∈ Ico i (i+L), ∃ p q, L < p ∧ p < q ∧ q ≤ 8 ∧ W.v q = W.v p ∧ W.v k = W.v p

lemma relayDebit {R ρ : ℝ} (h : W.Spectral R ρ)
    (hu : ∀ k, 2 ≤ k → k ≤ 7 → (W.N k).card ≤ 1)
    {i L : ℕ} (hi : 2 ≤ i) (hL : 2 ≤ L) (hm : i+L ≤ 8)
    (hj : W.lateIn i L) :
    W.A (W.v i) (W.v (i+L-1))*W.X (i+L-1) ≤ 1/6*(W.s*R^(L-1))*W.X i := by
  obtain ⟨k,hk,p,q,hp,hq,hq',he,he'⟩ := hj
  obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
  have rot := W.relayRotate hk1 (show k ≤ i+L-1 by omega)
  rw [show i+L-1+1-i=L by omega,he'] at rot
  have hcost := W.relayCost h hL hp hq hq' he
  have hh (b : ℕ) (hb : i ≤ b) (hb' : b ≤ 7) :
      W.X b ≤ pathW W.A W.v i b * W.X i := by
    induction b,hb using Nat.le_induction with
    | base => simp [pathW]
    | succ b hb ih =>
      have hg := W.simple_drop (by omega : b < 8) (hu b (by omega) (by omega))
      rw [pathW_succ W.A W.v hb]
      linarith only [hg,mul_le_mul_of_nonneg_left (ih (by omega)) (W.ha (W.v (b+1)) (W.v b))]
  have bound : W.A (W.v i) (W.v (i+L-1))*pathW W.A W.v i (i+L-1) ≤
      1/6*(W.s*R^(L-1)) := by linarith only [rot,hcost]
  exact le_trans (mul_le_mul_of_nonneg_left (hh (i+L-1) (by omega) (by omega)) (W.ha _ _))
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bound (W.xp i (by omega)).le)

lemma relayStep {i L : ℕ} (hm : i+L ≤ 8) (hl : 2 ≤ L)
    (hu : (W.N (i+L-1)).card ≤ 1) (B : Finset (Fin 6)) (hn : W.v (i+L-1) ∉ B) :
    (∑ r ∈ B, W.A (W.v i) r * W.col8 (i+L-1) r) -
      W.A (W.v i) (W.v (i+L-1))*W.X (i+L-1) ≤ W.col8 (i+L) (W.v i) := by
  refine (W.oneLoss hu (by omega) B hn _ (W.ha (W.v i))).trans_eq ?_
  unfold col8
  rw [← Matrix.mul_apply,← lev_next W.hd,Nat.sub_add_cancel (by omega : 1 ≤ i+L)]

lemma relayCoeff {i L : ℕ} (hi : 2 ≤ i) (hl : 2 ≤ L) (hm : i+L ≤ 8) :
    0 ≤ (89/100:ℝ)^(L-1) - (i-1:ℝ)/6 := by
  have h1 : L ≤ 6 := by omega
  have h2 : i ≤ 6 := by omega
  interval_cases L <;> interval_cases i <;> (try omega) <;> norm_num

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma feed (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ} (hl : 2 ≤ L) :
    (89/100:ℝ)^(L-1)*(W.s*R^(L-1))*W.X 2 ≤
      ∑ r ∈ W.N 1, W.A (W.v 2) r * W.col8 (1+L) r := by
  have hh : (∑ r ∈ W.N 1, W.A (W.v 2) r * W.col8 1 r) ≤
      ∑ r, W.A (W.v 2) r * W.col8 1 r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hx => hn (W.inN.mpr hx))
  have hsum : (∑ r, W.A (W.v 2) r * W.col8 1 r) = -W.X 2 := by
    unfold col8 X
    rw [← Matrix.mul_apply,← lev_next W.hd W.s (1+1),neg_neg]
  rw [hsum] at hh
  have hr := D.h.pos
  have hs := W.hs
  have hh' : W.X 2 ≤ -(∑ r ∈ W.N 1, W.A (W.v 2) r * W.col8 1 r) := by linarith only [hh]
  refine le_trans (mul_le_mul_of_nonneg_left hh' (by positivity)) ?_
  rw [← sum_neg_distrib,mul_sum]
  refine sum_le_sum fun r h => ?_
  have h' := D.steady hd h (L-1)
  rw [mul_pow,show 2+(L-1)=1+L by omega] at h'
  linarith only [mul_le_mul_of_nonneg_left h' (W.ha (W.v 2) r)]

lemma exclude (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) (h2 : (W.N 2).card ≤ 1)
    {p L : ℕ} (hp : 2 ≤ p) (hl : 2 ≤ L) (hpl : p+L ≤ 8) (heq : W.v (p+L) = W.v p)
    (hj : ∀ i, 2 ≤ i → i ≤ p → W.lateIn i L) : False := by
  have hu (k) (hk : 2 ≤ k) (_ : k ≤ 7) : (W.N k).card ≤ 1 := by
    rcases hk.eq_or_lt with e|e
    · rwa [← e]
    exact D.single hd e
  have hr := D.h.pos
  have hsp := W.hs
  let c := fun i : ℕ => (89/100:ℝ)^(L-1) - (i-1:ℝ)/6
  let t := W.s*R^(L-1)
  have ht : 0 ≤ t := by unfold t; positivity
  have gain (i : ℕ) (hi : 2 ≤ i) (him : i ≤ p) :
      c i*t*W.X i ≤ W.col8 (i+L) (W.v i) := by
    induction i,hi using Nat.le_induction with
    | base =>
      have hiL : 2+L ≤ 8 := by omega
      have hd' := W.relayDebit D.h hu le_rfl hl hiL (hj _ le_rfl him)
      have hn : W.v (2+L-1) ∉ W.N 1 := fun hh => hd _ hh
        (mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩))
      have ha := W.relayStep hiL hl (hu _ (by omega) (by omega)) _ hn
      rw [show 2+L-1=1+L by omega] at ha hd'
      have hf := D.feed hd hl
      unfold c t
      push_cast
      linarith only [ha,hf,hd']
    | succ i hi ih =>
      have hiL : i+1+L ≤ 8 := by omega
      have hd' := W.relayDebit D.h hu (by omega : 2 ≤ i+1) hl hiL (hj _ (by omega) him)
      have ih' := ih (by omega)
      have hcoef : 0 ≤ c i := relayCoeff hi hl (by omega)
      have hne : W.v (i+1+L-1) ∉ ({W.v i} : Finset (Fin 6)) := by
        rw [show i+1+L-1=i+L by omega,mem_singleton]
        intro hh
        have hx : 0 ≤ W.col8 (i+L) (W.v i) :=
          (mul_nonneg (mul_nonneg hcoef ht) (W.xp i (by omega)).le).trans ih'
        rw [← hh] at hx
        exact (W.neg (i+L) (by omega)).not_ge hx
      have ha := W.relayStep hiL hl (hu _ (by omega) (by omega)) _ hne
      rw [sum_singleton] at ha
      rw [show i+1+L-1=i+L by omega] at ha hd'
      have hmul := mul_le_mul_of_nonneg_left ih' (W.ha (W.v (i+1)) (W.v i))
      have hX := mul_le_mul_of_nonneg_left (W.simple_drop (by omega : i < 8) (hu i hi (by omega)))
        (mul_nonneg hcoef ht)
      have hstep : c (i+1) = c i - 1/6 := by unfold c; push_cast; ring
      rw [hstep]
      change _ ≤ 1/6*t*W.X (i+1) at hd'
      linarith only [hX,hmul,ha,hd']
  have hh := gain p hp le_rfl
  rw [← heq] at hh
  exact (W.neg (p+L) (by omega)).not_ge
    ((mul_nonneg (mul_nonneg (show 0 ≤ c p from relayCoeff hp hl hpl) ht)
      (W.xp p (by omega)).le).trans hh)

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma support (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {x} (hx : x ∉ W.suffix 2)
    (hn : x ∈ W.N 2) :
    89/100*R*(W.s*(-W.col8 2 x)) ≤ W.col8 4 x := by
  let v := W.v 1
  have hv : v ∈ W.N 1 := W.v_in 1 (by decide)
  have hne : x ≠ v := fun e => W.near hv (e ▸ hn)
  have ht : (W.suffix 2)ᶜ = {x,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hx)
      (singleton_subset_iff.mpr (mem_compl.mpr (hd v hv)))) ?_
    rw [card_compl,D.card,card_pair hne]; decide
  have h (y) (hy : y ∈ W.N 1) : y = v := by
    have hh := mem_compl.mpr (hd _ hy)
    rw [ht,mem_insert,mem_singleton] at hh
    exact hh.resolve_left fun e => W.near hy (e.symm ▸ hn)
  have hu : (W.N 1).card ≤ 1 := card_le_one.mpr fun i hi j hj => (h i hi).trans (h j hj).symm
  have hlow := W.only_lower hv hu hne
  change W.A x x*W.col8 1 x+W.A x v*W.col8 1 v ≤ W.col8 2 x at hlow
  have hZ : 0 < -W.col8 2 x := neg_pos.mpr (W.inN.mp hn)
  have hV : 0 < -W.col8 1 v := neg_pos.mpr (W.inN.mp hv)
  have hp : (W.A x x+W.s)*(-W.col8 2 x) ≤ W.s*W.A x v*(-W.col8 1 v) := by
    linarith only [mul_le_mul_of_nonneg_left hlow W.hs.le,
      mul_le_mul_of_nonneg_left (D.second x) (W.ha x x)]
  have hsum : W.A x x*(W.A^3) x W.j+W.A x v*(W.A^3) v W.j ≤ (W.A^4) x W.j := by
    rw [pow_succ' W.A 3,Matrix.mul_apply]
    exact pair_lower (fun r => W.A x r*(W.A^3) r W.j) x v hne
      (fun _ _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
  have pair (k j) : W.col8 (k+1) j+W.s*W.col8 k j = (W.A^(k+1)) j W.j :=
    lev_pair W.hd W.hs (k+1) j W.j
  have h3 : W.s*(-W.col8 2 x) ≤ W.col8 3 x := by
    linarith only [pair 2 x,powers_nn W.ha 3 x W.j]
  have h3v : W.s*(W.s*(-W.col8 1 v)) ≤ (W.A^3) v W.j := by
    have hr := D.h.pos
    have hs := W.hs
    linarith only [D.gain hd hv,pair 2 v,mul_le_mul_of_nonneg_left (D.second v) W.hs.le,
      show 0 ≤ 89/100*R*W.s*(-W.col8 1 v) by positivity]
  linarith only [hsum,pair 3 x,congrArg (fun y => W.A x x*y) (pair 2 x),
    mul_le_mul_of_nonneg_left hp W.hs.le,mul_le_mul_of_nonneg_left h3v (W.ha x v),
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (D.under.trans (D.high hx))),
    mul_le_mul_of_nonneg_right (D.high hx) (mul_pos W.hs hZ).le]

lemma outsideGrowth (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {v} (hx : v ∉ W.suffix 2)
    (hv : v ∈ W.N 2) (k : ℕ) :
    (89/100*R)^k*(W.s*(-W.col8 2 v)) ≤ W.col8 (3+k) v := by
  let d := 89/100*R
  have he := D.high hx
  have hs : W.s ≤ d := D.under
  have hh (m : ℕ) : (d-W.s)*W.col8 (m+1) v+d*W.s*W.col8 m v ≤ W.col8 (m+2) v := by
    have h' : d*(W.A^(m+1)) v W.j ≤ (W.A^(m+2)) v W.j := by
      refine le_trans (mul_le_mul_of_nonneg_right he (powers_nn W.ha _ _ _)) ?_
      rw [pow_succ' W.A (m+1),Matrix.mul_apply]
      exact single_le_sum (f:=fun i => W.A v i * (W.A^(m+1)) i W.j)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
    unfold col8
    linarith only [h',lev_pair W.hd W.hs (m+2) v W.j,
      congrArg (fun x => d*x) (lev_pair W.hd W.hs (m+1) v W.j)]
  let C := W.s*(-W.col8 2 v)
  suffices h : d^k*C ≤ W.col8 (3+k) v ∧ d^(k+1)*C ≤ W.col8 (3+k+1) v from h.1
  induction k with
  | zero =>
    simp only [pow_zero,one_mul,pow_one,Nat.add_zero,Nat.zero_add]
    refine ⟨?_,D.support hd hx hv⟩
    unfold C col8
    linarith only [lev_pair W.hd W.hs 3 v W.j,powers_nn W.ha 3 v W.j]
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h1 := mul_le_mul_of_nonneg_left ih.1 (mul_nonneg (W.hs.le.trans hs) W.hs.le)
    have h2 := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hs)
    rw [pow_succ d k] at h2
    rw [pow_succ,pow_succ,← Nat.add_assoc 3 k 1]
    linarith only [h1,h2,hh (3+k)]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)
include D

lemma debit (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ} (hl : 2 ≤ L) (hm : 2+L ≤ 8)
    (hj : W.lateIn 2 L) :
    W.A (W.v 3) (W.v 2)*(W.A (W.v 2) (W.v (1+L))*W.X (1+L)) ≤
      1/6*(W.s*R^(L-1))*W.X 3 := by
  obtain ⟨k,hk,p,r,hp,hpr,hr,he,he'⟩ := hj
  obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
  have rot := W.relayRotate hk1 (show k ≤ 1+L by omega)
  rw [show 1+L+1-2=L by omega,he'] at rot
  have hcost := W.relayCost D.h hl hp hpr hr he
  have hh (b : ℕ) (hb : 3 ≤ b) (hb' : b ≤ 7) :
      W.X b ≤ pathW W.A W.v 3 b * W.X 3 := by
    induction b,hb using Nat.le_induction with
    | base => simp [pathW]
    | succ b hb ih =>
      have hg := W.simple_drop (by omega : b < 8) (D.single hd hb)
      rw [pathW_succ W.A W.v hb]
      linarith only [hg,mul_le_mul_of_nonneg_left (ih (by omega)) (W.ha (W.v (b+1)) (W.v b))]
  have hw : pathW W.A W.v 2 3 = W.A (W.v 3) (W.v 2) := by
    rw [pathW_succ W.A W.v (le_refl 2)]
    simp [pathW]
  rw [pathW_split W.A W.v (by decide : 2 ≤ 3) (by omega : 3 ≤ 1+L),hw] at rot
  have bound : W.A (W.v 3) (W.v 2)*W.A (W.v 2) (W.v (1+L))*pathW W.A W.v 3 (1+L) ≤
      1/6*(W.s*R^(L-1)) := by linarith only [rot,hcost]
  linarith only [mul_le_mul_of_nonneg_right bound (W.xp 3 (by decide)).le,
    mul_le_mul_of_nonneg_left (hh (1+L) (by omega) (by omega))
      (mul_nonneg (W.ha (W.v 3) (W.v 2)) (W.ha (W.v 2) (W.v (1+L))))]

lemma initial (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2) {L : ℕ}
    (hl : 2 ≤ L) (hm : 2+L ≤ 8) (hj : W.lateIn 2 L) :
    let t := W.s*R^(L-1)
    ((89/100:ℝ)^(L-1) - 1/6)*t*W.X 3 ≤ ∑ r ∈ W.N 2, W.A (W.v 3) r*W.col8 (2+L) r := by
  intro t
  let c := (89/100:ℝ)^(L-1)*t
  let e := W.v 3
  let i := W.v 2
  have hr := D.h.pos
  have hs := W.hs
  have hc : 0 ≤ c := by unfold c t; positivity
  have hn : W.v (2+L-1) ∉ W.N 1 := fun hh => hd _ hh
    (mem_image_of_mem W.v (mem_Icc.mpr ⟨by omega,by omega⟩))
  have ha := W.relayStep hm hl (D.single hd (by omega)) _ hn
  rw [show 2+L-1=1+L by omega] at ha
  have h0 : c*W.X 2 ≤ ∑ r ∈ W.N 1, W.A i r*W.col8 (1+L) r := D.feed hd hl
  have h1 : c*(W.A e i*(-W.col8 2 i)) - 1/6*t*W.X 3 ≤ W.A e i*W.col8 (2+L) i := by
    have h' : c*W.X 2 - W.A i (W.v (1+L))*W.X (1+L) ≤ W.col8 (2+L) i :=
      (sub_le_sub h0 le_rfl).trans ha
    have hl' : W.A e i*(W.A i (W.v (1+L))*W.X (1+L)) ≤ 1/6*t*W.X 3 := D.debit hd hl hm hj
    change c*(W.A e i*W.X 2) - _ ≤ _
    linarith only [hl',mul_le_mul_of_nonneg_left h' (W.ha e i)]
  have h2 : c*(∑ r ∈ (W.N 2).erase i, W.A e r*(-W.col8 2 r)) ≤
      ∑ r ∈ (W.N 2).erase i, W.A e r*W.col8 (2+L) r := by
    rw [mul_sum]
    refine sum_le_sum fun r h => ?_
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    have ho : r ∉ W.suffix 2 := fun he => hne (D.inside (by decide) he hx)
    have hh := D.outsideGrowth hd ho hx (L-1)
    rw [mul_pow,show 3+(L-1)=2+L by omega] at hh
    unfold c t
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha e r)]
  have h3 : W.X 3 ≤ ∑ r ∈ W.N 2, W.A e r*(-W.col8 2 r) := by
    simp_rw [mul_neg,sum_neg_distrib]
    have hh : (∑ r ∈ W.N 2, W.A e r * W.col8 2 r) ≤ ∑ r, W.A e r * W.col8 2 r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hn =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun hx => hn (W.inN.mpr hx))
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd W.s (2+1)] at hh
    exact neg_le_neg hh
  have hi : i ∈ W.N 2 := W.v_in 2 (by decide)
  rw [← add_sum_erase _ _ hi] at h3 ⊢
  change _ ≤ W.A e i*W.col8 (2+L) i + ∑ r ∈ (W.N 2).erase i, W.A e r*W.col8 (2+L) r
  have hh := mul_le_mul_of_nonneg_left h3 hc
  unfold c at hh h1 h2
  linarith only [hh,h1,h2]

end Small
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
lemma laterDebit (W : Eight) {R ρ : ℝ} (h : W.Spectral R ρ)
    (hu : ∀ k, 3 ≤ k → k ≤ 7 → (W.N k).card ≤ 1)
    {i L : ℕ} (hi : 3 ≤ i) (hL : 2 ≤ L) (hm : i+L ≤ 8)
    (hj : W.lateIn i L) :
    W.A (W.v i) (W.v (i+L-1))*W.X (i+L-1) ≤ 1/6*(W.s*R^(L-1))*W.X i := by
  obtain ⟨k,hk,p,q,hp,hq,hq',he,he'⟩ := hj
  obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
  have rot := W.relayRotate hk1 (show k ≤ i+L-1 by omega)
  rw [show i+L-1+1-i=L by omega,he'] at rot
  have hcost := W.relayCost h hL hp hq hq' he
  have hh (b : ℕ) (hb : i ≤ b) (hb' : b ≤ 7) :
      W.X b ≤ pathW W.A W.v i b * W.X i := by
    induction b,hb using Nat.le_induction with
    | base => simp [pathW]
    | succ b hb ih =>
      have hg := W.simple_drop (by omega : b < 8) (hu b (by omega) (by omega))
      rw [pathW_succ W.A W.v hb]
      linarith only [hg,mul_le_mul_of_nonneg_left (ih (by omega)) (W.ha (W.v (b+1)) (W.v b))]
  have bound : W.A (W.v i) (W.v (i+L-1))*pathW W.A W.v i (i+L-1) ≤
      1/6*(W.s*R^(L-1)) := by linarith only [rot,hcost]
  exact le_trans (mul_le_mul_of_nonneg_left (hh (i+L-1) (by omega) (by omega)) (W.ha _ _))
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bound (W.xp i (by omega)).le)

namespace Small
variable {W : Eight} {R ρ : ℝ} {q : ℕ} (D : W.Small R ρ q)

lemma paySecond {m : ℕ} (hm : m ≤ 8) (hu : (W.N m).card ≤ 1) (e : Fin 6) :
    (∑ r ∈ W.N 2, W.A e r * W.col8 m r) - W.A e (W.v m)*W.X m ≤ W.col8 (m+1) e := by
  have he : ∑ r, W.A e r * W.col8 m r = W.col8 (m+1) e := by
    unfold col8
    rw [← Matrix.mul_apply,← lev_next W.hd]
  rw [← he]
  by_cases hn : W.v m ∈ W.N 2
  · refine le_trans (sub_le_self _ (mul_nonneg (W.ha _ _) (W.xp _ hm).le)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ hr =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr
        ((card_le_one.mp hu r (W.inN.mpr h') _ (W.v_in m hm)).symm ▸ hn))
  exact W.oneLoss hu hm _ hn _ (W.ha e)

include D

lemma later (hd : ∀ y ∈ W.N 1, y ∉ W.suffix 2)
    {p L : ℕ} (hp : 3 ≤ p) (hl : 2 ≤ L) (hpl : p+L ≤ 8) (heq : W.v (p+L) = W.v p)
    (hj : ∀ i, 2 ≤ i → i ≤ p → W.lateIn i L) : False := by
  have hr := D.h.pos
  have hsp := W.hs
  let c := fun i : ℕ => (89/100:ℝ)^(L-1) - (i-1:ℝ)/6
  let t := W.s*R^(L-1)
  have ht : 0 ≤ t := by unfold t; positivity
  have gain (i : ℕ) (hi : 3 ≤ i) (him : i ≤ p) :
      c i*t*W.X i ≤ W.col8 (i+L) (W.v i) := by
    induction i,hi using Nat.le_induction with
    | base =>
      have hiL : 3+L ≤ 8 := by omega
      have hd' := W.laterDebit D.h (fun k hk _ => D.single hd hk) le_rfl hl hiL
        (hj _ (by decide) him)
      have ha := paySecond (W:=W) (m:=2+L) (by omega) (D.single hd (by omega)) (W.v 3)
      rw [show 2+L+1=3+L by omega] at ha
      rw [show 3+L-1=2+L by omega] at hd'
      have hf := D.initial hd hl (by omega) (hj 2 le_rfl (by omega))
      unfold c t
      push_cast
      linarith only [ha,hf,hd']
    | succ i hi ih =>
      have hiL : i+1+L ≤ 8 := by omega
      have hd' := W.laterDebit D.h (fun k hk _ => D.single hd hk) (by omega : 3 ≤ i+1) hl hiL (hj _ (by omega) him)
      have ih' := ih (by omega)
      have hcoef : 0 ≤ c i := relayCoeff (by omega : 2 ≤ i) hl (by omega)
      have hne : W.v (i+1+L-1) ∉ ({W.v i} : Finset (Fin 6)) := by
        rw [show i+1+L-1=i+L by omega,mem_singleton]
        intro hh
        have hx : 0 ≤ W.col8 (i+L) (W.v i) :=
          (mul_nonneg (mul_nonneg hcoef ht) (W.xp i (by omega)).le).trans ih'
        rw [← hh] at hx
        exact (W.neg (i+L) (by omega)).not_ge hx
      have ha := W.relayStep hiL hl (D.single hd (by omega)) _ hne
      rw [sum_singleton] at ha
      rw [show i+1+L-1=i+L by omega] at ha hd'
      have hmul := mul_le_mul_of_nonneg_left ih' (W.ha (W.v (i+1)) (W.v i))
      have hX := mul_le_mul_of_nonneg_left (W.simple_drop (by omega : i < 8) (D.single hd hi))
        (mul_nonneg hcoef ht)
      have hstep : c (i+1) = c i - 1/6 := by unfold c; push_cast; ring
      rw [hstep]
      change _ ≤ 1/6*t*W.X (i+1) at hd'
      linarith only [hX,hmul,ha,hd']
  have hh := gain p hp le_rfl
  rw [← heq] at hh
  exact (W.neg (p+L) (by omega)).not_ge
    ((mul_nonneg (mul_nonneg (show 0 ≤ c p from relayCoeff (by omega : 2 ≤ p) hl hpl) ht)
      (W.xp p (by omega)).le).trans hh)

end Small
end NLA.Statements.MF15.Eight
