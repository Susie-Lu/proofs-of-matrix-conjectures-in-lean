import MF15Proof.WalkBounds

/-! Choose the two largest roots and bound diagonal sums and squares.
Construct a normalized level-eight witness and record the selected walk. -/

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}

theorem pair_spectrum (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    {ρ : ℝ} (hr : 0 < ρ) (hu : ∀ i, l i ≤ ρ) (hdiag : ∀ i, A i i ≤ ρ)
    (u v : Fin 6) (hne : u ≠ v) :
    A u v * A v u ≤ (ρ - A u u) * (ρ - A v v) := by
  let C := fun j => ∑ i, |S u i * S⁻¹ i j|
  have hb (j : Fin 6) (n : ℕ) : (A^n) u j ≤ C j * ρ^n := by
    rw [hd.2.2, conj_pow_aux S _ hd.1, diagonal_pow, spec_apply]
    unfold C
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.pow_apply]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hd.2.1 i) (hu i) n)
      (pow_nonneg (hd.2.1 i) n) (abs_nonneg _)
  have ht : Tendsto (fun x : ℝ => (x-A u u)*(x-A v v)) (𝓝[>] ρ) (𝓝 ((ρ-A u u)*(ρ-A v v))) :=
    ((tendsto_id.sub_const _).mul (tendsto_id.sub_const _)).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  change ρ < θ at hθ
  by_contra! h
  let d := θ-A v v
  let b := A v u
  have hd' : 0 < d := sub_pos.mpr ((hdiag v).trans_lt hθ)
  have hb' : 0 ≤ b := ha _ _
  have hθ' := hr.trans hθ
  let F := fun n : ℕ => (A^n) u u * d + (A^n) u v * b
  have lo (n : ℕ) : θ^n * d ≤ F n := by
    induction n with
    | zero => simp [F,hne]
    | succ n ih =>
      have h1 (i : Fin 6) : (A^n) u u * A u i + (A^n) u v * A v i ≤ (A^(n+1)) u i := by
        rw [pow_succ,Matrix.mul_apply]
        exact pair_lower (fun k => (A^n) u k * A k i) u v hne
          (fun k _ _ => mul_nonneg (powers_nn ha _ _ _) (ha _ _))
      have h2 : θ*d ≤ A u u*d + A u v*b := by unfold d b; linarith only [h]
      have h3 : θ*b = A v u*d + A v v*b := by unfold d b; ring
      rw [pow_succ',mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ih hθ'.le) ?_
      unfold F
      linarith only [mul_le_mul_of_nonneg_left h2 (powers_nn ha n u u),
        congrArg (fun z => (A^n) u v*z) h3, mul_le_mul_of_nonneg_right (h1 u) hd'.le,
        mul_le_mul_of_nonneg_right (h1 v) hb']
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C u*d+C v*b)/d) ((one_lt_div hr).mpr hθ)
  rw [div_pow, div_lt_div_iff₀ hd' (pow_pos hr _)] at hn
  have h0 := lo n
  unfold F at h0
  linarith only [hn,h0,mul_le_mul_of_nonneg_right (hb u n) hd'.le,
    mul_le_mul_of_nonneg_right (hb v n) hb']

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset
variable {A : Matrix (Fin 6) (Fin 6) ℝ}

theorem square_edge (ha : ∀ i j, 0 ≤ A i j) (i k j : Fin 6) :
    A i k * A k j ≤ (A^2) i j := by
  rw [sq,Matrix.mul_apply]
  exact single_le_sum (f:=fun r => A i r*A r j) (fun r _ => mul_nonneg (ha _ _) (ha _ _)) (mem_univ k)

theorem cube_vertex (ha : ∀ i j, 0 ≤ A i j) (v i : Fin 6) (h : i ≠ v) :
    A i v*(A^2) v i + (A^2) i v*A v i - A v v*(A i v*A v i) + A i i^3 ≤ (A^3) i i := by
  let B := univ.erase v
  have hi : i ∈ B := mem_erase.mpr ⟨h,mem_univ _⟩
  have hl := pair_lower (fun k => A i k*A k i) i v h (fun k _ _ => mul_nonneg (ha _ _) (ha _ _))
  rw [← Matrix.mul_apply,← sq A] at hl
  have hh := single_le_sum (s:=B) (f:=fun k => A i k*(A^2) k i - A i k*A k v*A v i)
    (fun k _ => by linarith only [mul_le_mul_of_nonneg_left (square_edge ha k v i) (ha i k)]) hi
  rw [sum_sub_distrib,← sum_mul] at hh
  have h3 : (A^3) i i = A i v*(A^2) v i + ∑ k ∈ B, A i k*(A^2) k i := by
    rw [show A^3=A*A^2 from pow_succ' A 2,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ v)]
  have h2 : (A^2) i v = A i v*A v v + ∑ k ∈ B, A i k*A k v := by
    rw [sq,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ v)]
  linarith only [hh,h3,mul_le_mul_of_nonneg_left hl (ha i i),congrArg (fun x => x*A v i) h2]

theorem cube_outer (ha : ∀ i j, 0 ≤ A i j) (u v : Fin 6) (hne : u ≠ v) :
    A u u^3 + A v v^3 + 3*(∑ i ∈ univ.erase v, A v i*(A^2) i v) ≤ (A^3).trace := by
  let B := univ.erase v
  have hi : u ∈ B := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hs := sum_le_sum (s:=B) (fun i hi => cube_vertex ha v i (mem_erase.mp hi).1)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum] at hs
  have ht := single_le_sum (s:=B) (f:=fun i => A i i^3) (fun i _ => pow_nonneg (ha _ _) 3) hi
  have h3 : (A^3) v v = A v v*(A^2) v v + ∑ i ∈ B, A v i*(A^2) i v := by
    rw [show A^3=A*A^2 from pow_succ' A 2,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ v)]
  have h3' : (A^3) v v = (A^2) v v*A v v + ∑ i ∈ B, A i v*(A^2) v i := by
    rw [show A^3=A^2*A from pow_succ A 2,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ v)]
    simp only [B,mul_comm]
  have h2 : (A^2) v v = A v v*A v v + ∑ i ∈ B, A i v*A v i := by
    rw [sq,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ v)]
    simp only [B,mul_comm]
  have he : ∑ i ∈ B, (A^2) i v*A v i = ∑ i ∈ B, A v i*(A^2) i v :=
    sum_congr rfl fun _ _ => mul_comm _ _
  change _ ≤ ∑ i, (A^3) i i
  rw [← add_sum_erase _ (fun i => (A^3) i i) (mem_univ v)]
  change _ ≤ (A^3) v v + ∑ i ∈ B, (A^3) i i
  change A u u^3 + A v v^3 + 3*(∑ i ∈ B, A v i*(A^2) i v) ≤ _
  linarith only [hs,ht,h3,h3',he,congrArg (fun x => A v v*x) h2]

noncomputable def side9 (A : Matrix (Fin 6) (Fin 6) ℝ) (B : Finset (Fin 6)) (u : Fin 6) :=
  ∑ i ∈ B, A u i * A i u
noncomputable def inside9 (A : Matrix (Fin 6) (Fin 6) ℝ) (B : Finset (Fin 6)) :=
  ∑ i ∈ B, side9 A B i

theorem pairtrace9 (ha : ∀ i j, 0 ≤ A i j) (u v : Fin 6) (hne : u ≠ v)
    {B : Finset (Fin 6)} (hB : B = (univ.erase v).erase u) :
    let a := A u u
    let b := A v v
    let U := side9 A B u
    let V := side9 A B v
    let L := inside9 A B
    (A^2) u u = a^2 + A u v*A v u + U ∧
    (A^2) v v = b^2 + A u v*A v u + V ∧
    (A^2).trace = a^2+b^2+2*(A u v*A v u+U+V)+L ∧
    a^3+b^3+3*(A v u*(A^2) u v+b*V) ≤ (A^3).trace := by
  intro a b U V L
  have hu : u ∈ univ.erase v := mem_erase.mpr ⟨hne,mem_univ _⟩
  have split (f : Fin 6 → ℝ) : (∑ i, f i) = f v + (f u + ∑ i ∈ B, f i) := by
    rw [hB,add_sum_erase _ f hu,add_sum_erase _ f (mem_univ v)]
  have hp (i) : (A^2) i i = A i v*A v i + (A i u*A u i + side9 A B i) := by
    rw [sq,Matrix.mul_apply]
    exact split _
  have h1 : (A^2) u u = a^2+A u v*A v u+U := by
    unfold a U
    linarith only [hp u]
  have h2 : (A^2) v v = b^2+A u v*A v u+V := by
    unfold b V
    linarith only [hp v]
  refine ⟨h1,h2,?_,?_⟩
  · have hs := sum_congr (rfl : B = _) (fun i _ => hp i)
    rw [sum_add_distrib,sum_add_distrib] at hs
    have he (k) : (∑ i ∈ B, A i k*A k i) = side9 A B k :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [he,he] at hs
    change (∑ i ∈ B, (A^2) i i) = V+(U+L) at hs
    change (∑ i, (A^2) i i) = _
    rw [split,h1,h2,hs]
    ring
  have h := cube_outer ha u v hne
  rw [← add_sum_erase _ _ hu,← hB] at h
  have hh := sum_le_sum (s:=B) (fun i _ => mul_le_mul_of_nonneg_left
    (square_edge ha i v v) (ha v i))
  have he : b*V = ∑ i ∈ B, A v i*(A i v*A v v) := by
    unfold b V side9
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← he] at hh
  unfold a b at *
  linarith only [h,hh]

theorem inside_le9 (ha : ∀ i j, 0 ≤ A i j) {R : ℝ} (_hr : 0 < R)
    {B : Finset (Fin 6)} (hc : B.card = 4) {w : Fin 6} (hw : w ∈ B)
    (ht : ∑ i ∈ B, A i i ≤ 354/1000*R)
    (hs : ∀ i ∈ B.erase w, 9*(A^2) i i ≤ R^2) : inside9 A B ≤ 4/5*R^2 := by
  have hh : A w w ≤ 354/1000*R :=
    (single_le_sum (f:=fun i => A i i) (fun i _ => ha _ _) hw).trans ht
  have he : side9 A B w = A w w*A w w + ∑ i ∈ B.erase w, A i w*A w i := by
    unfold side9
    rw [← add_sum_erase _ _ hw]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  have hu : (∑ i ∈ B.erase w, (side9 A B i + A i w*A w i)) ≤ ∑ _i ∈ B.erase w, 2/9*R^2 := by
    refine sum_le_sum (fun i hi => ?_)
    have h : side9 A B i ≤ (A^2) i i := by
      rw [sq,Matrix.mul_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (ha _ _) (ha _ _))
    linarith only [h,square_edge ha i w i,hs i hi]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hw,hc] at hu
  norm_num at hu
  unfold inside9
  rw [← add_sum_erase _ _ hw,he]
  linarith only [hu,pow_le_pow_left₀ (ha w w) hh 2,sq_nonneg R]

theorem trace_scalar9 {a b x U V L R ρ J M c : ℝ}
    (hr : 0 < R) (hρ : 0 ≤ ρ) (hsmall : 5*R ≤ 4*(1-ρ))
    (ha : a ≤ ρ) (hb : b ≤ ρ) (ht : 1-(a+b) ≤ 354/1000*R)
    (hL : L ≤ 4/5*R^2) (hnL : 0 ≤ L) (hnU : 0 ≤ U)
    (hJ : J = a^2+b^2+2*(x+U+V)+L)
    (hm : a^3+b^3+3*(c+b*V) ≤ M)
    (hj0 : ρ^2 ≤ J) (hj1 : J ≤ ρ) (hm1 : M ≤ ρ*J) :
    c ≤ b*(a^2+x+U) ∧ R^2/2 ≤ a*b-x-V := by
  have hd : 896/1000*R ≤ a+b-ρ := by linarith only [ht,hsmall]
  have hr' : R ≤ 54/100 := by linarith only [ha,hb,hsmall,hd]
  have hd0 : R^2 ≤ (a+b)^2-J := by
    linarith only [mul_le_mul_of_nonneg_right hr' hr.le,ht,hj1,hsmall,sq_nonneg (1-(a+b)),hr]
  have hd1 : L ≤ (a+b-ρ)^2 := by
    linarith only [hL,pow_le_pow_left₀ (by positivity : 0 ≤ 896/1000*R) hd 2,sq_nonneg R]
  have hd2 : 0 ≤ a*b-x-U-V := by linarith only [hJ,hd0,hnL,sq_nonneg R]
  refine ⟨?_,by linarith only [hd0,hJ,hnL,hnU]⟩
  have hh : 0 ≤ (a+b-ρ)^3 := pow_nonneg (by linarith only [hd,hr]) _
  linarith only [hm,hm1,hh,mul_le_mul_of_nonneg_left hd1 hρ,
    mul_le_mul_of_nonneg_left hj0 hρ,mul_le_mul_of_nonneg_right hb hd2,
    congrArg (fun t => ρ*t) hJ]
end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

noncomputable def Bpath8 (A S : Matrix (Fin 6) (Fin 6) ℝ) (l : Fin 6 → ℝ) (s : ℝ)
    (j : Fin 6) (v : ℕ → Fin 6) (m : ℕ) : ℝ :=
  costB A S l s j m (futureD A v m 8) (futureH A v m 8) (v m)

theorem score_path8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hs : 0 < s) {i j : Fin 6} (h : lev S l s (8+1) i j < 0)
    (p : ℕ) (hp : p ≤ 8) :
    ∃ v : ℕ → Fin 6, v 8 = i ∧ (∀ m, p ≤ m → m ≤ 8 → Bpath8 A S l s j v m < 0) ∧
      ∀ m, p ≤ m → m < 8 → 0 < A (v (m+1)) (v m) := by
  induction hp using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => i,rfl,?_,by intros; omega⟩
    intro m hm hm'
    obtain rfl := hm.antisymm hm'
    simpa [Bpath8,costB,futureD,futureH] using mul_neg_of_pos_of_neg (by positivity : 0 < 2*s) h
  | of_succ p hlt ih =>
    obtain ⟨v,hv,hw,hE⟩ := ih
    obtain ⟨k,hak,hk⟩ := score_step ha hd hs (future_nn ha v _ _) (future_sq A v _ _)
      (hw (p+1) le_rfl hlt)
    let w := fun r => if r = p then k else v r
    have eq (r) (hr : p < r) : w r = v r := ite_eq_right hr.ne'
    have eq' (r) (hr : p ≤ r) : futureD A w r 8 = futureD A v r 8 := by
      apply sum_congr rfl
      intro a ha'
      rw [eq a (hr.trans_lt (mem_Ioc.mp ha').1)]
    have eqh (r) (hr : p ≤ r) : futureH A w r 8 = futureH A v r 8 := by
      apply sum_congr rfl
      intro a ha'
      rw [eq a (hr.trans_lt (mem_Ioc.mp ha').1)]
    have eqB (r) (hr : p < r) : Bpath8 A S l s j w r = Bpath8 A S l s j v r := by
      unfold Bpath8
      rw [eq' r hr.le,eqh r hr.le,eq r hr]
    have he : futureD A v p 8 = futureD A v (p+1) 8 + A (v (p+1)) (v (p+1)) := by
      unfold futureD
      rw [← insert_Ioc_add_one_left_eq_Ioc hlt,sum_insert (by simp),add_comm]
    have heh : futureH A v p 8 = futureH A v (p+1) 8 + A (v (p+1)) (v (p+1))^2 := by
      unfold futureH
      rw [← insert_Ioc_add_one_left_eq_Ioc hlt,sum_insert (by simp),add_comm]
    have e0 : Bpath8 A S l s j w p = costB A S l s j p
        (futureD A v (p+1) 8 + A (v (p+1)) (v (p+1)))
        (futureH A v (p+1) 8 + A (v (p+1)) (v (p+1))^2) k := by
      unfold Bpath8
      rw [eq' p le_rfl,eqh p le_rfl,he,heh,show w p = k from ite_eq_left rfl]
    refine ⟨w,(eq _ hlt).trans hv,?_,?_⟩
    · intro m hm hm'
      rcases hm.eq_or_lt with rfl|hh
      · rw [e0]; exact hk
      rw [eqB m hh]
      exact hw m hh hm'
    intro m hm hm'
    rw [eq _ (by omega : p < m+1)]
    rcases hm.eq_or_lt with rfl|hh
    · rw [show w p = k from ite_eq_left rfl]
      exact hak
    rw [eq m hh]
    exact hE m hh hm'

theorem max_walk8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hs : 0 < s) {i j : Fin 6} (h : lev S l s (8+1) i j < 0) :
    ∃ v : ℕ → Fin 6, v 8 = i ∧ (∀ m < 8, 0 < A (v (m+1)) (v m)) ∧
      (∀ m, 1 ≤ m → m ≤ 8 → HeavyDip A S l s j m (futureD A v m 8) (futureH A v m 8) (v m)) ∧
      (∀ m ≤ 8, lev S l s (m+1) (v m) j < 0) := by
  obtain ⟨v,hv,hb,he⟩ := score_path8 ha hd hs h 0 (by decide)
  have hlo (m) := costB_lo ha S l s j m (future_nn ha v m 8) (future_sq A v m 8) (v m)
  have hn (m) (hm : m ≤ 8) := neg_of_mul_neg_right ((hlo m).trans_lt (hb m (Nat.zero_le m) hm))
    (by positivity : 0 ≤ 2*s)
  refine ⟨v,hv,fun m hm => he m (Nat.zero_le m) hm,?_,hn⟩
  · intro m hm hm'
    simpa only [HeavyDip,Bpath8,costB,ite_eq_right (show m ≠ 0 by omega),add_assoc] using
      hb m (Nat.zero_le m) hm'
end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

structure Eight where
  A : Matrix (Fin 6) (Fin 6) ℝ
  S : Matrix (Fin 6) (Fin 6) ℝ
  l : Fin 6 → ℝ
  s : ℝ
  j : Fin 6
  v : ℕ → Fin 6
  ha : ∀ i j, 0 ≤ A i j
  hd : IsNonnegDiagonalization A S l
  hl : ∀ i, 0 < l i
  hs : 0 < s
  norm : ∑ i, l i = 1
  edge : ∀ m < 8, 0 < A (v (m+1)) (v m)
  heavy : ∀ m, 1 ≤ m → m ≤ 8 → HeavyDip A S l s j m (futureD A v m 8) (futureH A v m 8) (v m)
  neg : ∀ m ≤ 8, lev S l s (m+1) (v m) j < 0

theorem make_eight (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (hn : ∑ i, l i = 1)
    {i j : Fin 6} (h : lev S l s (8+1) i j < 0) :
    ∃ W : Eight, W.A = A ∧ W.S = S ∧ W.l = l ∧ W.s = s ∧ W.j = j ∧ W.v 8 = i := by
  obtain ⟨v,rfl,he,hh,hv⟩ := max_walk8 ha hd hs h
  exact ⟨⟨A,S,l,s,j,v,ha,hd,hl,hs,hn,he,hh,hv⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace Eight
variable (W : Eight)
noncomputable def D (m : ℕ) := W.A (W.v m) (W.v m)
noncomputable def X (m : ℕ) := -lev W.S W.l W.s (m+1) (W.v m) W.j
theorem d_nn (m : ℕ) : 0 ≤ W.D m := W.ha _ _
theorem xp (m : ℕ) (hm : m ≤ 8) : 0 < W.X m := neg_pos.mpr (W.neg m hm)
theorem different (m : ℕ) (hm : m < 8) : W.v (m+1) ≠ W.v m := by
  intro e
  have hh := W.neg (m+1) hm
  rw [e] at hh
  linarith only [lev_pair W.hd W.hs (m+1) (W.v m) W.j,powers_nn W.ha (m+1) (W.v m) W.j,
    hh,mul_neg_of_pos_of_neg W.hs (W.neg m hm.le)]

theorem tr : ∑ i, W.A i i = 1 := by
  change W.A.trace = 1
  rw [W.hd.2.2,trace_mul_comm,← Matrix.mul_assoc,
    nonsing_inv_mul W.S ((isUnit_iff_isUnit_det W.S).mp W.hd.1), Matrix.one_mul,trace_diagonal]
  exact W.norm

theorem counts (i : Fin 6) : ((range 9).filter (fun m => W.v m = i)).card ≤ 2 :=
  two_dips W.ha W.hd W.hl W.hs i W.j _ (by
    intro m hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    rw [← hb]
    exact W.neg m (by have := mem_range.mp ha; omega))

end Eight

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

structure Spectral (R ρ : ℝ) : Prop where
  top : ∃ z, W.l z = ρ ∧ ∀ i, W.l i ≤ W.l z
  rho : 1/6 ≤ ρ
  diag : ∀ i, W.A i i ≤ ρ
  pos : 0 < R
  small : 5*R ≤ 4*(1-ρ)
  quart : ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ R = W.l a+W.l b+W.l c+W.l d
  duo : ∃ a b, a ≠ b ∧ W.l a+W.l b ≤ R/2
  thin : ∀ p q, 2 ≤ p → p < q → q ≤ 8 → W.v q = W.v p →
    8*(∑ m ∈ Icc p 8, W.D m)^2 < R^2

noncomputable def suffix (p : ℕ) := (Icc p 8).image W.v

theorem suffix_cost (p : ℕ) : ∑ i ∈ W.suffix p, W.A i i ≤ ∑ m ∈ Icc p 8, W.D m :=
  sum_image_le_of_nonneg (fun i _ => W.ha i i)

theorem thin_bound {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hq : p < q) (hm : q ≤ 8) (he : W.v q = W.v p) :
    (∑ m ∈ Icc p 8, W.D m) < 1/4 ∧ (∑ m ∈ Icc p 8, W.D m) < 1-ρ := by
  have ht := h.thin p q hp hq hm he
  have hr : R ≤ 2/3 := by linarith only [h.small,h.rho]
  have h1 := pow_le_pow_left₀ h.pos.le hr 2
  constructor
  · by_contra! hh
    linarith only [ht,h1,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hh 2]
  · by_contra! hh
    have hh' : R ≤ ∑ m ∈ Icc p 8, W.D m := by linarith only [hh,h.small,h.pos]
    linarith only [ht,pow_le_pow_left₀ h.pos.le hh' 2,sq_nonneg R]

theorem suffix_card {R ρ : ℝ} (h : W.Spectral R ρ) {p q : ℕ} (hp : 2 ≤ p)
    (hq : p < q) (hm : q ≤ 8) (he : W.v q = W.v p) : (W.suffix p).card ≤ 4 := by
  have hb := (W.thin_bound h hp hq hm he).2
  by_contra! hh
  have hc : (W.suffix p)ᶜ.card ≤ 1 := by rw [card_compl]; simp; omega
  have hu : ∑ i ∈ (W.suffix p)ᶜ, W.A i i ≤ ρ := by
    refine le_trans (sum_le_sum (g := fun _ => ρ) (fun i _ => h.diag i)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by linarith only [h.rho]) (by exact_mod_cast hc)
  linarith only [hb,W.suffix_cost p,hu,sum_add_sum_compl (W.suffix p) (fun i => W.A i i),W.tr]

noncomputable def N (m : ℕ) := dips W.S W.l W.s W.j m
theorem inN {m : ℕ} {i : Fin 6} :
    i ∈ W.N m ↔ lev W.S W.l W.s (m+1) i W.j < 0 := by simp [N,dips]
theorem v_in (m : ℕ) (hm : m ≤ 8) : W.v m ∈ W.N m := W.inN.mpr (W.neg m hm)
theorem near {m : ℕ} {i : Fin 6} (h : i ∈ W.N m) : i ∉ W.N (m+1) := by
  intro he
  linarith only [W.inN.mp he,mul_neg_of_pos_of_neg W.hs (W.inN.mp h),
    lev_pair W.hd W.hs (m+1) i W.j,powers_nn W.ha (m+1) i W.j]

theorem only_lower {m : ℕ} {u : Fin 6} (hu : u ∈ W.N m) (hc : (W.N m).card ≤ 1)
    {v : Fin 6} (hne : v ≠ u) :
    W.A v v * lev W.S W.l W.s (m+1) v W.j + W.A v u * lev W.S W.l W.s (m+1) u W.j ≤
    lev W.S W.l W.s (m+2) v W.j := by
  have hh := pair_lower (fun r => W.A v r * lev W.S W.l W.s (m+1) r W.j) v u hne (by
    intro r _ hr
    exact mul_nonneg (W.ha _ _) (le_of_not_gt (fun hn => hr
      (card_le_one.mp hc r (W.inN.mpr hn) u hu))))
  rw [← Matrix.mul_apply,← lev_next W.hd] at hh
  exact hh

theorem two_sum {R ρ : ℝ} (h : W.Spectral R ρ) {u v : Fin 6} (hne : u ≠ v) :
    ρ*(W.A u u+W.A v v-ρ) ≤ W.A u u*W.A v v - W.A u v*W.A v u := by
  obtain ⟨z,hz,hu⟩ := h.top
  have he := pair_spectrum W.ha W.hd (by linarith only [h.rho] : 0 < ρ)
    (fun i => (hu i).trans_eq hz) h.diag u v hne
  linarith only [he]

variable (B : Eight)
theorem simple_drop {m : ℕ} (hm : m < 8) (h0 : (B.N m).card ≤ 1) :
    B.X (m+1) ≤ B.A (B.v (m+1)) (B.v m)*B.X m := by
  have h := B.v_in m hm.le
  have hn := B.different m hm
  have hnn : 0 ≤ lev B.S B.l B.s (m+1) (B.v (m+1)) B.j :=
    le_of_not_gt (fun h' => hn (card_le_one.mp h0 _ (B.inN.mpr h') _ h))
  unfold X
  linarith only [B.only_lower h h0 hn,mul_nonneg (B.ha (B.v (m+1)) (B.v (m+1))) hnn]

theorem after_dip (m : ℕ) :
    B.s*B.X m ≤ lev B.S B.l B.s (m+2) (B.v m) B.j := by
  unfold X
  linarith only [lev_pair B.hd B.hs (m+1) (B.v m) B.j,powers_nn B.ha (m+1) (B.v m) B.j]

theorem fresh_lt {m : ℕ} {u : Fin 6} (hu : u ∈ W.N (m+2)) (hf : u ∉ W.N m) :
    W.A u u < W.s := by
  have hfn : 0 ≤ lev W.S W.l W.s (m+1) u W.j :=
    le_of_not_gt (fun hn => hf (W.inN.mpr hn))
  have hgn : 0 < lev W.S W.l W.s (m+2) u W.j := pos_of_mul_pos_right (by
    linarith only [W.inN.mp hu,lev_pair W.hd W.hs (m+2) u W.j,
      powers_nn W.ha (m+2) u W.j] : 0 < W.s*lev W.S W.l W.s (m+2) u W.j) W.hs.le
  have hh := single_le_sum (s := univ) (f := fun i => W.A u i*(W.A^(m+1)) i W.j)
    (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ u)
  rw [← Matrix.mul_apply,← pow_succ'] at hh
  apply lt_of_mul_lt_mul_right _ hgn.le
  linarith only [hh,W.inN.mp hu,lev_pair W.hd W.hs (m+2) u W.j,
    congrArg (fun t => W.A u u*t) (lev_pair W.hd W.hs (m+1) u W.j),
    mul_nonneg (W.ha u u) (mul_nonneg W.hs.le hfn)]

end NLA.Statements.MF15.Eight
