import MF15Proof.Backward

/-! Force large outside diagonals for four-row return frames. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma returnPair8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {a b c d z : Fin 6} (hz : ∀ i, W.l i ≤ W.l z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    {R : ℝ} (_hr : 0 < R) (hsum : R/2 ≤ W.l a+W.l b) :
    R/2*W.col8 (q+1) r ≤ W.col8 (q+2) r := by
  let X := -W.col8 q r
  let M := W.l a+W.l b
  let B := W.l a*W.l b
  have hs := W.hs
  have hx : 0 < X := neg_pos.mpr (W.inN.mp h2)
  have hm : 0 < M := add_pos (W.hl a) (W.hl b)
  have hb : 0 < B := mul_pos (W.hl _) (W.hl _)
  have h := W.backwardSecond8 hk h1 h2 hz hab hac had hbc hbd hcd hza hzb hzc hzd
  have h3 : W.s*X ≤ W.col8 (q+1) r := by
    unfold X col8
    linarith only [lev_pair W.hd hs (q+1) r W.j,powers_nn W.ha (q+1) r W.j]
  have h4 : M*W.col8 (q+1) r+B*X ≤ W.col8 (q+2) r := by
    have he := h (q+1) (by omega)
    unfold dropTerm at he
    unfold M B X col8
    linarith! only [he]
  change R/2 ≤ M at hsum
  linarith only [mul_le_mul_of_nonneg_right hsum ((mul_pos hs hx).le.trans h3),h4,mul_pos hb hx]

lemma returnGrow8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) :
    R/2*W.col8 (q+1) r ≤ W.col8 (q+2) r := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hza,hzb,hzc,hzd,he,_⟩ := W.backwardQuart8 hy hR
  have hr : 0 < R := he.symm ▸ add_pos (add_pos (add_pos (W.hl a) (W.hl b)) (W.hl c)) (W.hl d)
  rcases le_total (W.l a+W.l b) (W.l c+W.l d) with h|h
  · exact W.returnPair8 hk h1 h2 hz hcd hac.symm hbc.symm had.symm hbd.symm hab
      hzc hzd hza hzb hr (by linarith only [he,h])
  exact W.returnPair8 hk h1 h2 hz hab hac had hbc hbd hcd hza hzb hzc hzd hr
    (by linarith only [he,h])

set_option maxHeartbeats 900000 in
lemma returnEntry8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (_hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) {q : ℕ} (hq : n+5 ≤ q) (hq' : q ≤ n+7) (h5n : x ∈ W.N q) :
    12*W.col8 (n+5) x ≤ R^4*W.col8 (n+1) x ∧
    12*W.col8 (n+4) x ≤ R^3*W.col8 (n+1) x := by
  let T := (univ.erase z).erase y
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have ha : a ∈ T := by rw [ht]; simp
  have hb : b ∈ T := by rw [ht]; simp
  have hc' : c ∈ T := by rw [ht]; simp
  have hd : d ∈ T := by rw [ht]; simp
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    rw [hR,show (univ.erase z).erase y=T from rfl,ht]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  have hsigma : R/4 ≤ W.l y := by
    linarith only [heq,hy' a (mem_erase.mp ha).2,hy' b (mem_erase.mp hb).2,
      hy' c (mem_erase.mp hc').2,hy' d (mem_erase.mp hd).2]
  have he : ((((univ.erase a).erase b).erase c).erase d).erase z = {y} := by
    ext r
    have h := show (r ≠ y ∧ r ≠ z) ↔ r = a ∨ r = b ∨ r = c ∨ r = d by
      simpa [T] using (show r ∈ T ↔ r ∈ ({a,b,c,d} : Finset (Fin 6)) by rw [ht])
    have hyz := (mem_erase.mp hy).1
    simp only [mem_erase,mem_univ,mem_singleton]
    grind
  have h5 := dipLoopDiff8 W.ha W.hd W.hl W.hs x W.j a b c d z hab hac had hbc hbd hcd
    (hn _ ha) (hn _ hb) (hn _ hc') (hn _ hd) hz y he
  have hf (k : ℕ) (hk : k < n+3) : 0 ≤ W.col8 k x :=
    no_third W.ha W.hd W.hl W.hs (W.inN.mp h3) (W.inN.mp h5n) (by omega) k (by omega) (by omega)

  have h4 : 0 ≤ W.col8 (n+4) x :=
    le_of_not_gt fun h => W.near h3 (W.inN.mpr h)
  have hret : W.col8 (n+5) x < 0 ∨ W.col8 (n+6) x < 0 ∨ W.col8 (n+7) x < 0 := by
    rcases (show q=n+5 ∨ q=n+6 ∨ q=n+7 by omega) with rfl|rfl|rfl
    · exact Or.inl (W.inN.mp h5n)
    · exact Or.inr (Or.inl (W.inN.mp h5n))
    · exact Or.inr (Or.inr (W.inN.mp h5n))
  exact returnCombined8 (f:=fun k => W.col8 k x)
    (W.hl a) (W.hl b) (W.hl c) (W.hl d) heq hsigma n h5
    (hf n (by omega)) (hf (n+1) (by omega)) (hf (n+2) (by omega)) (W.inN.mp h3) h4 hret
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)
set_option maxHeartbeats 1000000 in
lemma returnLoop8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {x : Fin 6} {n : ℕ} (hn : 1 ≤ n)
    (h3 : x ∈ W.N (n+3)) {q : ℕ} (hq : n+5 ≤ q) (hq' : q ≤ n+7) (h5n : x ∈ W.N q) :
    12*(R+2*W.s)*(W.A^4) x x ≤ (R+W.s)*R^4 ∧
    (R/2 ≤ W.s → (W.A^4) x x ≤ R^4/16) := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  obtain ⟨hu,hw⟩ := W.returnEntry8 hz hy hy' hR hn h3 hq hq' h5n
  have hr := h.pos
  have hs := W.hs
  have h1 : 0 < W.col8 (n+1) x := by
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have h2 : 6*W.col8 (n+2) x ≤ R*W.col8 (n+1) x := by
      rw [he]
      exact (charge_local W.ha W.hd W.hl hs x W.j (by omega : 3 ≤ n+3)
        (by omega : n+3 < q) (W.inN.mp h3) (W.inN.mp h5n) a b c d hab hac had hbc hbd hcd).1
    have hp : W.col8 (n+3) x+W.s*W.col8 (n+2) x = (W.A^(n+3)) x W.j :=
      lev_pair W.hd hs (n+3) x W.j
    have hx : W.col8 (n+3) x < 0 := W.inN.mp h3
    have ht : 0 < W.col8 (n+2) x := pos_of_mul_pos_right
      (show 0 < W.s*W.col8 (n+2) x by linarith only [hx,hp,powers_nn W.ha (n+3) x W.j]) hs.le
    exact pos_of_mul_pos_right ((show 0 < 6*W.col8 (n+2) x by positivity).trans_le h2) hr.le
  obtain ⟨u,v,hne,hd⟩ := h.duo
  have hratio : W.col8 (n+1) x ≤ (W.l u+W.l v)*W.col8 n x :=
    pre_ratio W.ha W.hd W.hl hs (by omega : 3 ≤ n+3) (by omega : n+3 < q)
      (W.inN.mp h3) (W.inN.mp h5n) u v hne (by omega : 2 ≤ n+1) (by omega)
  have hx := pos_of_mul_pos_right (h1.trans_le hratio) (add_pos (W.hl u) (W.hl v)).le
  have hg : (R+2*W.s)*W.col8 (n+1) x ≤ R*(W.A^(n+1)) x W.j := by
    have heq : W.col8 (n+1) x+W.s*W.col8 n x = (W.A^(n+1)) x W.j :=
      lev_pair W.hd hs (n+1) x W.j
    linarith only [mul_le_mul_of_nonneg_left (hratio.trans
      (mul_le_mul_of_nonneg_right hd hx.le)) hs.le,congrArg (fun z => R*z) heq]
  have hb := single_le_sum (s:=univ) (f:=fun i => (W.A^4) x i*(W.A^(n+1)) i W.j)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ x)
  rw [← Matrix.mul_apply,← pow_add,show 4+(n+1)=n+5 by omega] at hb
  have h5 : W.col8 (n+5) x+W.s*W.col8 (n+4) x = (W.A^(n+5)) x W.j :=
    lev_pair W.hd hs (n+5) x W.j
  have ht : 12*(W.A^4) x x*(W.A^(n+1)) x W.j ≤ (R+W.s)*R^3*W.col8 (n+1) x := by
    linarith only [hb,h5,hu,mul_le_mul_of_nonneg_left hw hs.le]
  have he : 12*(R+2*W.s)*(W.A^4) x x ≤ (R+W.s)*R^4 := by
    apply le_of_mul_le_mul_right _ h1
    linarith only [mul_le_mul_of_nonneg_left ht hr.le,
      mul_le_mul_of_nonneg_left hg (powers_nn W.ha 4 x x)]
  refine ⟨he,fun hshift => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < R+2*W.s by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hshift (pow_nonneg hr.le 4)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma returnHigh8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hshift : R/2 ≤ W.s) {r : Fin 6} {n : ℕ} (hr : r ∈ W.N n)
    (hnext : r ∈ W.N (n+2) ∨ r ∈ W.N (n+3)) (hd : R/2 ≤ W.A r r) :
    R^4/16*(-W.col8 n r) ≤ W.col8 (n+4) r := by
  have hpos : 0 < R := by
    rw [hR]
    exact sum_pos (fun i _ => W.hl i)
      (card_pos.mp (by rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ z)]; decide))
  have hs := W.hs
  have half : 0 ≤ R/2 := by positivity
  have hn : W.col8 n r < 0 := W.inN.mp hr
  have pair (k : ℕ) (hk : 1 ≤ k) :
      W.col8 k r+W.s*W.col8 (k-1) r = (W.A^k) r W.j := by
    unfold col8
    rw [Nat.sub_add_cancel hk]
    exact lev_pair W.hd W.hs k r W.j
  have loop (k : ℕ) : R/2*(W.A^k) r W.j ≤ (W.A^(k+1)) r W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right hd (powers_nn W.ha _ _ _)).trans
      (single_le_sum (f:=fun i => W.A r i*(W.A^k) i W.j)
        (fun i _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ r))
  have h1 : R/2*(-W.col8 n r) ≤ W.col8 (n+1) r := by
    have h := pair (n+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    linarith only [h,powers_nn W.ha (n+1) r W.j,mul_le_mul_of_nonpos_right hshift hn.le]
  have h2 : R^2/4*(-W.col8 n r) ≤ (W.A^(n+2)) r W.j - W.col8 (n+2) r := by
    have h := pair (n+2) (by omega)
    rw [show n+2-1=n+1 by omega] at h
    linarith only [h,mul_le_mul hshift h1 (mul_nonneg half (neg_nonneg.mpr hn.le)) hs.le]
  have h3 := pair (n+3) (by omega)
  rw [show n+3-1=n+2 by omega] at h3
  rcases hnext with h|h
  · have hn2 : W.col8 (n+2) r < 0 := W.inN.mp h
    have hrec : R^3/8*(-W.col8 n r) ≤ W.col8 (n+3) r := by
      linarith only [mul_le_mul_of_nonneg_left h2 half,h3,loop (n+2),
        mul_le_mul_of_nonpos_right hshift hn2.le]
    linarith only [mul_le_mul_of_nonneg_left hrec half,
      W.returnGrow8 (by omega : n < n+2) hr h hz hy hR]
  have h4 := pair (n+4) (by omega)
  rw [show n+4-1=n+3 by omega] at h4
  have hne : 0 ≤ W.col8 (n+2) r := le_of_not_gt fun hl => W.near (W.inN.mpr hl) h
  have hn3 : W.col8 (n+3) r < 0 := W.inN.mp h
  have hy2 : R^2/4*(-W.col8 n r) ≤ (W.A^(n+2)) r W.j := by linarith only [h2,hne]
  have hy3 := (mul_le_mul_of_nonneg_left hy2 half).trans (loop (n+2))
  linarith only [mul_le_mul_of_nonneg_left hy3 half,loop (n+3),h4,mul_neg_of_pos_of_neg hs hn3]

lemma returnTransfer8 {p k L q : ℕ} {t : Fin 6} (hk : k ≤ q) (hp : p ≤ k+L)
    (hm : W.N p = {t}) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ r ∈ W.N k, δ*(-W.col8 k r) ≤ W.col8 (k+L) r)
    (i : Fin 6) :
    (W.A^(q+L-p)) i t * W.col8 p t ≤ W.col8 (q+L) i + δ*W.col8 q i := by
  have base (r : Fin 6) :
      (W.A^(k+L-p)) r t * W.col8 p t ≤ W.col8 (k+L) r + δ*W.col8 k r := by
    by_cases hn : r ∈ W.N k
    · have ht : t ∈ W.N p := by simp [hm]
      have ht' : W.col8 p t < 0 := W.inN.mp ht
      exact (mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha _ _ _) ht'.le).trans
        (by linarith only [hb r hn])
    have hh := sum_le_sum_of_subset_of_nonneg
      (f:=fun j => (W.A^(k+L-p)) r j * W.col8 p j)
      (subset_univ {t}) (fun j _ hj => mul_nonneg (powers_nn W.ha _ _ _)
        (le_of_not_gt fun h => hj (hm ▸ (W.inN.mpr h : j ∈ W.N p))))
    rw [sum_singleton,W.mixSum,Nat.add_sub_of_le hp] at hh
    exact hh.trans (le_add_of_nonneg_right
      (mul_nonneg hd.le (le_of_not_gt fun h => hn (W.inN.mpr h))))
  have h := sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (base r) (powers_nn W.ha (q-k) i r)
  simp only [mul_add,← mul_assoc] at h
  rw [← sum_mul,← Matrix.mul_apply,← pow_add,show q-k+(k+L-p)=q+L-p by omega,
    sum_add_distrib,W.mixSum,show k+L+(q-k)=q+L by omega] at h
  have he : ∑ r, (W.A^(q-k)) i r * δ * W.col8 k r = δ*W.col8 q i := by
    conv => rhs; rw [← Nat.add_sub_of_le hk,← W.mixSum,mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rwa [he] at h

lemma returnCut8 {p k L q : ℕ} {t : Fin 6} (hk : k ≤ q) (hq : q ≤ p) (hp : p ≤ k+L)
    (hm : W.N p = {t}) {δ : ℝ} (hd : 0 < δ) (hc : (W.A^L) t t ≤ δ)
    (hb : ∀ r ∈ W.N k, δ*(-W.col8 k r) ≤ W.col8 (k+L) r) :
    ¬ W.N q ⊆ W.N (q+L) := by
  intro hn
  have ht : t ∈ W.N p := by simp [hm]
  have ht' : W.col8 p t < 0 := W.inN.mp ht
  have aux (i : Fin 6) (hi : i ∈ W.N q) :
      0 < δ * W.col8 q i - (W.A^(q+L-p)) i t * W.col8 p t := by
    have h1 : W.col8 (q+L) i < 0 := W.inN.mp (hn hi)
    linarith only [W.returnTransfer8 hk hp hm hd hb i,h1]
  obtain ⟨i,hi,hpos⟩ : ∃ i ∈ W.N q, 0 < (W.A^(p-q)) t i := by
    by_contra! hh
    have h : 0 ≤ ∑ i, (W.A^(p-q)) t i * W.col8 q i := by
      refine sum_nonneg fun i _ => ?_
      by_cases hi : i ∈ W.N q
      · exact mul_nonneg_of_nonpos_of_nonpos (hh i hi) (W.inN.mp hi).le
      exact mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => hi (W.inN.mpr h))
    rw [W.mixSum,Nat.add_sub_of_le hq] at h
    exact ht'.not_ge h
  have hs : 0 < ∑ i, (W.A^(p-q)) t i *
      (δ * W.col8 q i - (W.A^(q+L-p)) i t * W.col8 p t) := by
    refine sum_pos' (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) ?_)
      ⟨i,mem_univ _,mul_pos hpos (aux i hi)⟩
    by_cases hr : r ∈ W.N q
    · exact (aux r hr).le
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (powers_nn W.ha _ _ _) ht'.le).trans
      (mul_nonneg hd.le (le_of_not_gt fun h => hr (W.inN.mpr h))))
  simp only [mul_sub,← mul_assoc] at hs
  rw [sum_sub_distrib,← sum_mul,← Matrix.mul_apply,← pow_add,show p-q+(q+L-p)=L by omega] at hs
  have he : ∑ r, (W.A^(p-q)) t r * δ * W.col8 q r = δ*W.col8 p t := by
    conv => rhs; rw [← Nat.add_sub_of_le hq,← W.mixSum,mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [he] at hs
  exact (sub_pos.mp hs).not_ge (mul_le_mul_of_nonpos_right hc ht'.le)

lemma returnCutFour8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hshift : R/2 ≤ W.s) {n q j : ℕ} {t : Fin 6}
    (hm : W.N (n+4) = {t}) (ht : t ∈ W.N j) (hj : n+6 ≤ j) (hj' : j ≤ n+8)
    (hh : ∀ r ∈ W.N n, (r ∈ W.N (n+2) ∨ r ∈ W.N (n+3)) ∧ R/2 ≤ W.A r r)
    (hq : n ≤ q) (hp : q ≤ n+4) : ¬ W.N q ⊆ W.N (q+4) := by
  have hn : t ∈ W.N (n+4) := by simp [hm]
  have he := (W.returnLoop8 hz hy hy' hR (by omega : 1 ≤ n+1) hn hj hj' ht).2 hshift
  have hr : 0 < R := hR.symm ▸ (W.duoAt hz hy hy').1.pos
  exact W.returnCut8 hq hp le_rfl hm (by positivity : 0 < R^4/16) he
    (fun r h => W.returnHigh8 hz hy hR hshift h (hh r h).1 (hh r h).2)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

structure ReturnFrame8 (p j : ℕ) : Prop where
  hp : 2 ≤ p
  hj : p < j
  hm : j ≤ 8
  he : W.v j = W.v p
  hb : (W.suffix p).card = 4

variable {W : Eight} {p j : ℕ} (F : W.ReturnFrame8 p j)
namespace ReturnFrame8
include F
lemma pairMass {R ρ : ℝ} (h : W.Spectral R ρ)
    {u v : Fin 6} (hn : u ≠ v) (hu : u ∉ W.suffix p) (hv : v ∉ W.suffix p) :
    1-0.36*R ≤ W.A u u + W.A v v := by
  have hc : (W.suffix p)ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,F.hb,card_pair hn]; decide
  have hs := sum_add_sum_compl (W.suffix p) (fun i => W.A i i)
  rw [hc,sum_pair hn,W.tr] at hs
  have ht : (∑ m ∈ Icc p 8, W.D m) ≤ 36/100*R := by
    by_contra! hl
    have hr := h.pos
    linarith only [h.thin p j F.hp F.hj F.hm F.he,sq_nonneg R,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 36/100*R) hl.le 2]
  linarith only [hs,(W.suffix_cost p).trans ht]

lemma outsideMass {R ρ : ℝ} (h : W.Spectral R ρ) {u : Fin 6} (hu : u ∉ W.suffix p) :
    1-ρ-0.36*R ≤ W.A u u ∧ 0.89*R ≤ W.A u u := by
  have hc : (W.suffix p)ᶜ.card = 2 := by rw [card_compl,F.hb]; decide
  obtain ⟨v,hv,hne⟩ := exists_mem_ne (by omega : 1 < (W.suffix p)ᶜ.card) u
  have hh := F.pairMass h hne.symm hu (mem_compl.mp hv)
  constructor <;> linarith only [hh,h.diag v,h.small]

end ReturnFrame8

def ReturnShiftCase8 (W : Eight) (p : ℕ) : Prop :=
  (∃ m r, r ∉ W.suffix p ∧ r ∈ W.N (m+2) ∧ r ∉ W.N m) ∨
  (∃ x q, W.N 1 = {x} ∧ W.N 0 ⊆ W.N 2 ∧ (∀ r ∈ W.N 0, r ∉ W.suffix p) ∧
    5 ≤ q ∧ x ∈ W.N q ∧ x ∉ W.N (q-2)) ∨
  (∃ u v x q, W.N 0 = {u} ∧ W.N 1 = {v,x} ∧ v ≠ x ∧ u ∈ W.N 2 ∧
    u ∉ W.suffix p ∧ v ∉ W.suffix p ∧ 5 ≤ q ∧ x ∈ W.N q ∧ x ∉ W.N (q-2))

namespace ReturnFrame8
include F
lemma shift {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    (hcase : W.ReturnShiftCase8 p) : 0.52*R < W.s := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  rcases hcase with ⟨m,r,hr,h2,h0⟩|⟨x,q,h1,hn,hh,hq,hx,hprev⟩|⟨u,v,x,q,h0,h1,hne,hu2,hu,hv,hq,hx,hprev⟩
  · linarith only [(F.outsideMass h hr).2,W.fresh_lt h2 h0,h.pos]
  · have he : W.l y = 1-W.l z-R := by
      linarith only [add_sum_erase univ W.l (mem_univ z), W.norm, add_sum_erase _ W.l hy,hR]
    refine W.returnFeedback8 hz hy hy' hR (m:=0) h1 hn ?_ hq hx hprev
    intro r hr
    linarith only [he,(F.outsideMass h (hh r hr)).1]
  have huv : u ≠ v := by
    rintro rfl
    exact W.near (m:=0) (i:=u) (by simp [h0]) (by simp [h1])
  exact W.feedbackShift8 hz hy hy' hR h0 h1 hne hu2 (F.pairMass h huv.symm hv hu) hq hx hprev

lemma cut (hcase : W.ReturnShiftCase8 p)
    (hh : ∀ r ∈ W.N 0, (r ∈ W.N 2 ∨ r ∈ W.N 3) ∧ r ∉ W.suffix p)
    {t : Fin 6} (hm : W.N 4 = {t}) {k : ℕ} (ht : t ∈ W.N k)
    (hk : 6 ≤ k) (hk' : k ≤ 8) {q : ℕ} (hq : q ≤ 4) :
    ¬ W.N q ⊆ W.N (q+4) := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  let R := ∑ i ∈ (univ.erase z).erase y,W.l i
  have hmax (i) := hz i (mem_univ i)
  have h : W.Spectral R (W.l z) := (W.duoAt hmax hy hy').1
  have hs := F.shift hmax hy hy' (R:=R) rfl hcase
  refine W.returnCutFour8 hmax hy hy' (R:=R) rfl (by linarith only [hs,h.pos])
    (n:=0) hm ht hk hk' ?_ (Nat.zero_le _) hq
  intro r hr
  exact ⟨(hh r hr).1,by linarith only [(F.outsideMass h (hh r hr).2).2,h.pos]⟩
end ReturnFrame8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma returnPad8 {t u : Fin 6} {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ W.A u u) (k : ℕ) :
    (W.A^2) t u*d^k ≤ (W.A^(2+k)) t u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ d,← mul_assoc,← Nat.add_assoc,pow_succ,Matrix.mul_apply]
    exact (mul_le_mul ih hu hd (powers_nn W.ha _ _ _)).trans
      (single_le_sum (s:=univ) (f:=fun i => (W.A^(2+k)) t i*W.A i u)
        (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u))

lemma returnWidthEnd8 {m L : ℕ} (hL : 2 ≤ L) {u t : Fin 6} (hu : W.N m = {u})
    (ht : W.N (m+2) = {t}) (ht' : t ∈ W.N (m+2+L))
    {D : ℝ} (hd : 0 < D) (hD : D ≤ W.A u u)
    (hg : D*(W.s*(-W.col8 m u)) ≤ W.col8 (m+2) u)
    (hb : (W.A^L) t t ≤ W.s*D^(L-1)) : False := by
  have hs := W.hs
  have h1 : 0 < -W.col8 m u := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have h2 : 0 < -W.col8 (m+2) t := neg_pos.mpr (W.inN.mp (by simp [ht]))
  have h3 := W.freshOne (k:=2) hu t
  have hne : u ≠ t := by
    rintro rfl
    linarith only [h2,hg,mul_pos hd (mul_pos hs h1)]
  have h4 := W.freshKeep ht ht' hne
  have h5 := W.returnPad8 (t:=t) hd.le hD (L-2)
  rw [Nat.add_sub_of_le hL] at h5
  have h6 := mul_le_mul h5 hg (mul_pos hd (mul_pos hs h1)).le (powers_nn W.ha _ _ _)
  have he : D^(L-1) = D^(L-2)*D := by rw [← pow_succ,show L-2+1=L-1 by omega]
  rw [he] at hb
  linarith only [h4,h6,mul_le_mul_of_nonneg_right hb h2.le,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ W.s*(D^(L-2)*D) by positivity)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 900000 in
lemma returnOrdinary8 {z u : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hu : u ∈ univ.erase z)
    (hu' : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase u,W.l i)
    {p q : ℕ} {i : Fin 6} (hp : 3 ≤ p) (hq : p < q) (hm : q ≤ 8)
    (hi : i ∈ W.N p) (hj : i ∈ W.N q)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.89*R ≤ D) (hc' : 1.25*R-1.5*W.s ≤ D) :
    (W.A^(q-2)) i W.j ≤ W.s*D^(q-p-1)*(W.A^(p-2)) i W.j := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hu hu').1
  have hr := h.pos
  have hsp := W.hs
  have hne : q ≠ p+1 := by rintro rfl; exact W.near hi hj
  obtain ⟨hy,h2,h3⟩ := W.weightedEarly hp hq hi hj h
  obtain ⟨ha2,ha3,ha4⟩ := returnWindow8 hr hsp ha hb hc'
  by_cases he : q=p+2
  · rw [show q-p-1=1 by omega,pow_one]
    exact (h2 he).trans (mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hb hsp.le,mul_pos hr hsp]) hy.le)
  by_cases hf : q=p+3
  · rw [show q-p-1=2 by omega]
    exact (h3 hf).trans (mul_le_mul_of_nonneg_right ha2 hy.le)
  let T := (univ.erase z).erase u
  have hc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem hu,card_erase_of_mem (mem_univ z)]
    decide
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ht⟩ := card_eq_four.mp hc
  have hn (x) (hx : x ∈ T) : z ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hw := uniformEntry W.ha W.hd W.hl W.hs i W.j hp hq (by omega) (W.inN.mp hi) (W.inN.mp hj)
    a b c d z hab hac had hbc hbd hcd (hn a (by rw [ht]; simp)) (hn b (by rw [ht]; simp))
    (hn c (by rw [ht]; simp)) (hn d (by rw [ht]; simp)) hz
  have heq : R = W.l a+W.l b+W.l c+W.l d := by
    rw [hR,show (univ.erase z).erase u=T from rfl,ht]
    simp [hab,hac,had,hbc,hbd,hcd,add_assoc]
  dsimp only at hw
  rw [← heq] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ hy.le)
  rcases (show q-p-1=3 ∨ q-p-1=4 by omega) with e|e
  · rw [e]; linarith only [ha3]
  · rw [e]; linarith only [ha4]

set_option maxHeartbeats 1200000 in
lemma returnMaximum8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {D : ℝ} (ha : 0.06*R ≤ W.s) (hb : 0.89*R ≤ D) (hc : 1.25*R-1.5*W.s ≤ D)
    {m : ℕ} (hm8 : m+3 ≤ 8) {u : Fin 6} (hu : W.N (m+1) = {u}) (hD : D ≤ W.A u u)
    (hg : D*(W.s*(-W.col8 (m+1) u)) ≤ W.col8 (m+3) u)
    (hret : ∀ r ∈ W.N (m+3), ∃ q, m+3 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hd : 0 < D := by linarith only [hb,h.pos]
  have hs := W.hs
  let p : ℕ := m+3
  have hp : 3 ≤ p := by unfold p; omega
  have hp8 : p ≤ 8 := hm8
  let g := fun x => -W.col8 p x / (W.A^(p-2)) x W.j
  have hN : (W.N p).Nonempty := ⟨W.v p, W.v_in p (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N p) g hN
  obtain ⟨q,hq,hq8,hqi⟩ := hret i hi
  have hn1 : q ≠ p+1 := by rintro rfl; exact W.near hi hqi
  let L := q-p
  have hL : 2 ≤ L := by unfold L; omega
  have hL5 : L ≤ 5 := by unfold L; omega
  let bnd := W.s*D^(L-1)
  let M := g i
  let Y := fun x => (W.A^(p-2)) x W.j
  have hY (x : Fin 6) (hx : x ∈ W.N p) : 0 < Y x := by
    obtain ⟨q,hq,hm,hx'⟩ := hret x hx
    exact (W.weightedEarly hp hq hx hx' h).1
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi)
  have eqi : W.col8 p i = - M * Y i := by
    dsimp [M,g,Y]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 p x + M*Y x := by
    by_cases hx : x ∈ W.N p
    · have hh := (div_le_iff₀ (hY x hx)).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _

  have he := W.returnOrdinary8 hz hy hy' hR hp hq hq8 hi hqi ha hb hc
  have hu1 := W.freshOne (k:=2) hu i
  have hpos : 0 < -W.col8 (m+1) u := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have hu2 := W.returnPad8 (t:=i) hd.le hD (L-2)
  rw [Nat.add_sub_of_le hL] at hu2
  have hn : D*(W.s*(-W.col8 (m+1) u)) ≤ W.col8 p u+M*Y u :=
    hg.trans (le_add_of_nonneg_right (mul_nonneg hMpos.le (powers_nn W.ha _ _ _)))
  have hr := mul_le_mul hu2 hn (mul_pos hd (mul_pos hs hpos)).le (powers_nn W.ha _ _ _)
  have hlow : bnd*(-W.col8 p i) ≤ (W.A^L) i u*(W.col8 p u+M*Y u) := by
    change -W.col8 p i ≤ _ at hu1
    have hbnd : 0 ≤ bnd := mul_nonneg hs.le (pow_pos hd _).le
    have hx := mul_le_mul_of_nonneg_left hu1 hbnd
    unfold bnd at hx ⊢
    rw [show D^(L-1) = D^(L-2)*D by rw [← pow_succ,show L-2+1=L-1 by omega]] at hx ⊢
    linarith only [hr,hx]
  have hh := single_le_sum (s:=univ) (f:=fun r => (W.A^L) i r*(W.col8 p r+M*Y r))
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (hnon r)) (mem_univ u)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^L) i _) M,← mul_sum] at hh
  have hsum : ∑ r, (W.A^L) i r*Y r = (W.A^(q-2)) i W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show L+(p-2)=q-2 by unfold L; omega]
  rw [W.mixSum,show p+L=q by unfold L; omega,hsum] at hh
  have hneg : W.col8 q i < 0 := W.inN.mp hqi
  have hm : M*(W.A^(q-2)) i W.j ≤ bnd*(-W.col8 p i) := by
    rw [eqi]
    exact (mul_le_mul_of_nonneg_left he hMpos.le).trans_eq (by unfold bnd L Y; ring)
  linarith only [hm,hlow,hh,hneg]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.ReturnFrame8
open Matrix Finset
variable {W : Eight} {m j : ℕ} (F : W.ReturnFrame8 (m+3) j)
include F
lemma freshSuffixMass {u v : Fin 6} (huv : u ≠ v)
    (hu : u ∉ W.suffix (m+3)) (hv : v ∉ W.suffix (m+3)) (hf : W.v (m+3) ∉ W.N (m+1)) :
    1-1.5*W.s ≤ W.A u u+W.A v v := by
  have hc : (W.suffix (m+3))ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,F.hb,card_pair huv]; decide
  have hs := sum_add_sum_compl (W.suffix (m+3)) (fun i => W.A i i)
  rw [hc,sum_pair huv,W.tr] at hs
  have hbase : 0 ≤ lev W.S W.l W.s (m+1+1) (W.v (m+3)) W.j :=
    le_of_not_gt fun hlt => hf (W.inN.mpr hlt)
  have hT := future_nn W.ha W.v (m+3) 8
  have hH := future_sq W.A W.v (m+3) 8
  have hheavy := heavy_fresh W.ha W.hd W.hs hT hH
    (W.heavy (m+3) (by omega) (F.hj.le.trans F.hm)) hbase
  have ht : futureD W.A W.v (m+3) 8 ≤ 1.5*W.s := by
    by_contra! h
    have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.5) W.hs.le) h.le 2
    linarith only [hp,hheavy,hH,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hT)
      (W.ha (W.v (m+3)) (W.v (m+3))),sq_nonneg W.s]
  have hsub : W.suffix (m+3) ⊆ W.suffix (m+4) := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hh⟩ := mem_Icc.mp hk
    rcases hl.eq_or_lt with h|h
    · subst k
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨F.hj,F.hm⟩,F.he⟩
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨h,hh⟩)
  have hx := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A r r) hsub (fun _ _ _ => W.ha _ _)
  have he : futureD W.A W.v (m+3) 8 = ∑ k ∈ Icc (m+4) 8, W.D k := by
    unfold futureD D
    congr 1
    ext k
    rw [mem_Ioc,mem_Icc]
    omega
  rw [he] at ht
  linarith only [ht,hs,hx,W.suffix_cost (m+4)]

set_option maxHeartbeats 1200000 in
lemma insideEarlier {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) (hs : 0.06*R ≤ W.s)
    (hv : W.v (m+2) ∉ W.suffix (m+3)) : ∃ r ∈ W.N (m+1), r ∈ W.suffix (m+3) := by
  have hm8 := F.hj.le.trans F.hm
  by_contra! hout
  let u := W.v (m+1)
  let v := W.v (m+2)
  have hu1 : u ∈ W.N (m+1) := W.v_in (m+1) (by omega)
  have hv2 : v ∈ W.N (m+2) := W.v_in (m+2) (by omega)
  have huv : u ≠ v := fun e => W.near hu1 (e.symm ▸ hv2)
  have hu : u ∉ W.suffix (m+3) := hout u hu1
  have hcomp : (W.suffix (m+3))ᶜ = {u,v} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
      (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
    rw [card_compl,F.hb,card_pair huv]; decide
  have outside (r) (hr : r ∉ W.suffix (m+3)) : r=u ∨ r=v := by
    have h' := mem_compl.mpr hr
    rwa [hcomp,mem_insert,mem_singleton] at h'
  have h1 : W.N (m+1) = {u} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (outside r (hout r hr)).resolve_right
      (fun e => W.near hr (e.symm ▸ hv2)),fun e => e.symm ▸ hu1⟩
  have hit (r) (hr : r ∈ W.suffix (m+3)) : ∃ q, m+3 < q ∧ q ≤ 8 ∧ r ∈ W.N q := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hh⟩ := mem_Icc.mp hq
    rcases hl.eq_or_lt with e|e
    · subst q
      exact ⟨j,F.hj,F.hm,F.he ▸ W.v_in j F.hm⟩
    exact ⟨q,e,hh,W.v_in q hh⟩
  have h2 (r) (hr : r ∈ W.N (m+2)) (hne : r ≠ v) : ∃ q, m+2 < q ∧ r ∈ W.N q := by
    have hm : r ∈ W.suffix (m+3) := by
      by_contra hn
      have e := (outside r hn).resolve_right hne
      exact W.near hu1 (e ▸ hr)
    obtain ⟨q,hq,_,hqr⟩ := hit r hm
    exact ⟨q,by omega,hqr⟩
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hf : W.v (m+3) ∉ W.N (m+1) := fun hm => hout _ hm
    (mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hm8⟩ : m+3 ∈ Icc (m+3) 8))
  let D := W.A u u+W.A v v-W.l z
  have hd : 0.89*R ≤ D := by
    unfold D
    linarith only [F.pairMass h huv hu hv,h.small]
  have hd' : 1.25*R-1.5*W.s ≤ D := by
    unfold D
    linarith only [F.freshSuffixMass huv hu hv hf,h.small]
  have hg := W.coupledGain h (m:=m) (v:=u) (x:=v) (D:=D) hu1
    (by simp [h1]) huv.symm (by unfold D; linarith) (by linarith only [hd,h.pos]) h2
  refine W.returnMaximum8 hz hy hy' hR hs hd hd' hm8 h1
    (by unfold D; linarith only [h.diag v]) hg ?_
  intro r hr
  apply hit
  by_contra hn
  rcases outside r hn with e|e
  · have hm : W.col8 (m+3) u < 0 := W.inN.mp (e ▸ hr)
    have he : 0 < D := by linarith only [hd,h.pos]
    have he' : 0 < -W.col8 (m+1) u := neg_pos.mpr (W.inN.mp hu1)
    exact hm.not_ge ((mul_pos he (mul_pos W.hs he')).le.trans hg)
  exact W.near hv2 (e ▸ hr)
end NLA.Statements.MF15.Eight.ReturnFrame8
