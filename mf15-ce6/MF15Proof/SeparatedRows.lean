import MF15Proof.LongerRecovery

/-! Exclude separated fourth- and fifth-level rows by charging long paths. -/

namespace NLA.Statements.MF15
open Matrix Finset

theorem fifthSquareDrop {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j p : Fin 6) (hp : p = i ∨ p = j)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) (hdrop : (A^(m+5)) i j < s*(A^(m+4)) i j)
    (hs' : s ≤ 6/100*(l a+l b+l c+l d)) :
    let R := l a+l b+l c+l d
    (A^2) p p ≤ R^2/8 := by
  intro R
  let y := fun k => (A^k) i j
  let g := diff4 (l a) (l b) (l c) (l d) y
  have step (k) : 0 < g k → 0 < g (k+1) :=
    powerDiffStep8 ha hd hl i j a b c d u hab hac had hbc hbd hcd hua hub huc hud hu k
  have hsg : g m ≤ 0 ∨ 0 ≤ g (m+1) := by
    rcases le_or_gt (g m) 0 with h|h
    · exact .inl h
    exact .inr (step m h).le
  simp only [g,diff4_apply] at hsg
  have h1 := hl a
  have h2 := hl b
  have h3 := hl c
  have h4 := hl d
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨he,hef⟩ := powerCubeCoeff h1 h2 h3 h4
  obtain ⟨hf,hg⟩ := sym_bounds _ _ _ _ h1 h2 h3 h4
  have non (n) : 0 ≤ y (m+n) := powers_nn ha _ _ _

  by_contra! hn
  have push (k) : R^2/8 * y (m+k) ≤ y (m+k+2) := by
    refine le_trans (mul_le_mul_of_nonneg_right hn.le (non k)) ?_
    unfold y
    rcases hp with hp|hp <;> subst p
    · rw [Nat.add_comm (m+k) 2,pow_add A 2 (m+k),Matrix.mul_apply]
      exact single_le_sum (f:=fun r => (A^2) i r*(A^(m+k)) r j)
        (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ i)
    rw [pow_add A (m+k) 2,Matrix.mul_apply,mul_comm]
    exact single_le_sum (f:=fun r => (A^(m+k)) i r*(A^2) r j)
      (fun _ _ => mul_nonneg (powers_nn ha _ _ _) (powers_nn ha _ _ _)) (mem_univ j)
  refine hamSquareScalar hr hs hs' (by unfold pairSum; positivity) he
    (by unfold cubicSum; positivity) hf (by positivity) hg
    (non 0) (non 1) (non 2) (non 3) (non 4)
    (push 1) (push 3) hdrop ?_
  exact hsg

end NLA.Statements.MF15
namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma fifthSquare {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    {i p : Fin 6} (hp : p = i ∨ p = W.j) {q : ℕ} (hq : 5 ≤ q) (hi : i ∈ W.N q) (h0 : i ∉ W.N (q-2))
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i)) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^2) p p ≤ R^2/8 := by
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
  rw [Nat.add_comm 5 m] at hi h0
  have hprev : 0 ≤ lev W.S W.l W.s (m+4) i W.j :=
    le_of_not_gt fun hn => h0 (W.inN.mpr hn)
  refine fifthSquareDrop W.ha W.hd W.hl W.hs i W.j p hp a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz m ?_ hs
  linarith only [W.inN.mp hi,lev_pair W.hd W.hs (m+5) i W.j,
    congrArg (fun y => W.s*y) (lev_pair W.hd W.hs (m+4) i W.j),mul_nonneg (sq_nonneg W.s) hprev]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Matrix Finset
variable (A : Matrix (Fin 6) (Fin 6) ℝ)

set_option maxHeartbeats 3000000 in
lemma splitUpperPoly (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x) :
    let S : Finset (Fin 6) := {i,j,e,x}
    let T := hamTrace A i j e x
    let B := lowTwo A S i i+lowTwo A S j j+lowTwo A S x x
    lowFour A S i j ≤ T*hamPath A i j e x+
      (B+T^2)*lowTwo A S i j+(lowThree A S j j+lowThree A S x x+T*B)*A i j := by
  dsimp only
  have hii0 := ha i i
  have hit0 := ha i j
  have hie0 := ha i e
  have hix0 := ha i x
  have hti0 := ha j i
  have htt0 := ha j j
  have hte0 := ha j e
  have htx0 := ha j x
  have hei0 := ha e i
  have het0 := ha e j
  have hee0 := ha e e
  have hex0 := ha e x
  have hxi0 := ha x i
  have hxt0 := ha x j
  have hxe0 := ha x e
  have hxx0 := ha x x
  simp [lowFour,lowThree,lowTwo,hamTrace,hamPath,hij,hie,hix,hje,hjx,hex]
  apply sub_nonneg.mp
  ring_nf
  positivity

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Matrix Finset
variable {A : Matrix (Fin 6) (Fin 6) ℝ}

lemma splitUpper (ha : ∀ i j, 0 ≤ A i j) (i j e x : Fin 6)
    (hij : i ≠ j) (hie : i ≠ e) (hix : i ≠ x) (hje : j ≠ e) (hjx : j ≠ x) (hex : e ≠ x)
    {R : ℝ} (hr : 0 < R) (hT : hamTrace A i j e x ≤ 24/100*R)
    (high : ∀ r ∉ ({i,j,e,x} : Finset _), R ≤ A r r)
    (hj2 : (A^2) j j ≤ R^2/8) (hi2 : (A^2) i i ≤ R^2/8) (hx2 : (A^2) x x ≤ R^2/8)
    (hj3 : (A^3) j j ≤ R^3/8) (hx3 : (A^3) x x ≤ R^3/8) :
    R*((A^4) i j-(hamTrace A i j e x*hamPath A i j e x+
      R^2/2*(A^2) i j+2/5*R^3*A i j)) ≤ (A^5) i j := by
  let S : Finset (Fin 6) := {i,j,e,x}
  let B := lowTwo A S i i+lowTwo A S j j+lowTwo A S x x
  let T := hamTrace A i j e x
  have ht : 0 ≤ T := add_nonneg (add_nonneg (add_nonneg (ha _ _) (ha _ _)) (ha _ _)) (ha _ _)
  have hb : B ≤ 3/8*R^2 := by
    unfold B
    linarith only [hi2,hj2,hx2,(lowTwoBound ha S i i).2,(lowTwoBound ha S j j).2,(lowTwoBound ha S x x).2]
  refine le_trans ?_ (insertHigh ha high i j)
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply sub_le_sub_left
  have hh := splitUpperPoly A ha i j e x hij hie hix hje hjx hex
  dsimp only at hh
  refine hh.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine mul_le_mul ?_ (lowTwoBound ha S i j).2 (lowTwoBound ha S i j).1 (by positivity)
    change B+T^2 ≤ R^2/2
    linarith only [hb,pow_le_pow_left₀ ht hT 2,sq_nonneg R]
  apply mul_le_mul_of_nonneg_right _ (ha _ _)
  change lowThree A S j j+lowThree A S x x+T*B ≤ _
  linarith only [hj3,hx3,lowThreeBound ha S j j,lowThreeBound ha S x x,
    mul_le_mul_of_nonneg_left hb ht,mul_le_mul_of_nonneg_right hT (sq_nonneg R),pow_pos hr 3]

end NLA.Statements.MF15

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma splitFinal {R s P T a b c f g : ℝ} (hr : 0 < R) (hs : 0 < s)
    (hs' : s ≤ 6/100*R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hp : 0 ≤ P)
    (h1 : 21/100*R^4*a ≤ g) (h2 : 21/100*R^3*b ≤ g)
    (h3 : P ≤ c) (h5 : 5*T^2*P ≤ 8*g)
    (h4 : R*(f-(T*P+R^2/2*b+2/5*R^3*a)) ≤ g) :
    0 ≤ 99/100*g-s*f+3/5*s^2*c-s^3*b-s^3*R*a := by
  have ht : s*(T*P) ≤ 3/5*s^2*c+2/3*g := by
    linarith only [mul_nonneg (sq_nonneg (6*s-5*T)) hp,h5,
      mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]
  have hx : s*(R^2/2*b)+s^3*b ≤ 145/1000*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg R) hb),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 3) hb,h2,hg]
  have hy : s*(2/5*R^3*a)+s^3*R*a ≤ 116/1000*g := by
    linarith only [mul_le_mul_of_nonneg_right hs' (show 0 ≤ R^3*a by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 3) (mul_nonneg hr.le ha),h1,hg]
  apply nonneg_of_mul_nonneg_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h4 hs.le,mul_le_mul_of_nonneg_right hs' hg,
    mul_le_mul_of_nonneg_right ht hr.le,mul_le_mul_of_nonneg_right hx hr.le,
    mul_le_mul_of_nonneg_right hy hr.le,mul_nonneg hr.le hg]

lemma splitSmall {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i e x : Fin 6} (hij : i ≠ W.j) (hie : i ≠ e) (hix : i ≠ x)
    (hje : W.j ≠ e) (hjx : W.j ≠ x) (hex : e ≠ x)
    (he : e ∈ W.N 4) (hx : W.cutRow x)
    (h3 : i ∉ W.N 3) (h5 : i ∈ W.N 5)
    (hc3 : 21/100*(∑ i ∈ (univ.erase z).erase y, W.l i)^3 ≤ (W.A^3) i i)
    (hc4 : 21/100*(∑ i ∈ (univ.erase z).erase y, W.l i)^4 ≤ (W.A^4) i i) : False := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  let S : Finset (Fin 6) := {i,W.j,e,x}
  have h := (W.duoAt hz hy hy').1
  have hr : 0 < R := h.pos
  have hc : Sᶜ.card = 2 := by rw [card_compl]; simp [S,hij,hie,hix,hje,hjx,hex]
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hc
  have hi : i ∈ S := by simp [S]
  have hui : u ≠ i := by
    intro heq
    exact mem_compl.mp (show i ∈ Sᶜ by rw [hpair,← heq]; simp) hi
  have hvi : v ≠ i := by
    intro heq
    exact mem_compl.mp (show i ∈ Sᶜ by rw [hpair,← heq]; simp) hi
  have hd := W.fresh_lt (m:=3) h5 h3
  have he4 : e ∈ W.N 4 := he
  have hed : W.A e e < W.s := by
    by_cases h2 : e ∈ W.N 2
    · have h0 : e ∉ W.N 0 := fun hn => (W.inN.mp hn).not_ge
        (no_third W.ha W.hd W.hl W.hs (W.inN.mp h2) (W.inN.mp he4) (by decide) 0 (by decide) (by decide))
      exact W.fresh_lt (m:=0) h2 h0
    exact W.fresh_lt (m:=2) he4 h2
  have hts : (∑ r ∈ S, W.A r r) ≤ 4*W.s := by
    have hh : (∑ r ∈ S, W.A r r) ≤ ∑ _r ∈ S, W.s := by
      refine sum_le_sum fun r hm => ?_
      simp only [S,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · exact hd.le
      · exact (W.cutRowBound hz hy hy' hs (Or.inl rfl)).1.le
      · exact hed.le
      exact (W.cutRowBound hz hy hy' hs hx).1.le
    simpa [S,hij,hie,hix,hje,hjx,hex] using hh
  have hsum := sum_add_sum_compl S fun r => W.A r r
  rw [hpair,sum_pair huv,W.tr] at hsum
  have hs' : W.s ≤ 6/100*R := hs
  have high (r : Fin 6) (hm : r ∉ S) : R ≤ W.A r r := by
    have hh := mem_compl.mpr hm
    rw [hpair,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · linarith only [h.small,hsum,hts,h.diag v,hs',hr]
    linarith only [h.small,hsum,hts,h.diag u,hs',hr]
  have hlarge := W.hamLarge hy hy' (rfl : ∑ i ∈ (univ.erase z).erase y, W.l i = R) h
    (W.duoAt hz hy hy').2.2.1 huv hui hvi (by linarith only [hts,hs',hsum])
  have hcost := W.hamPrice hy hy' rfl hs hlarge hij
  have hT : hamTrace W.A i W.j e x ≤ 24/100*R := by
    simp only [S,sum_insert (by simp [hij,hie,hix] : i ∉ ({W.j,e,x} : Finset _)),
      sum_insert (by simp [hje,hjx] : W.j ∉ ({e,x} : Finset _)),sum_pair hex] at hts
    unfold hamTrace
    linarith only [hts,hs']
  have h4 := splitUpper W.ha i W.j e x hij hie hix hje hjx hex hr hT high
    (W.hamSquare hz hy hy' hs (Or.inl rfl)) (W.fifthSquare hz hy (Or.inl rfl) le_rfl h5 h3 hs) (W.hamSquare hz hy hy' hs hx)
    (W.cutRowBound hz hy hy' hs (Or.inl rfl)).2 (W.cutRowBound hz hy hy' hs hx).2
  obtain ⟨hP,hT5⟩ := hamLower W.ha i W.j e x hij hie hix hje hjx hex
  have hy1 : 21/100*R^4*W.A i W.j ≤ (W.A^5) i W.j := by
    rw [show 5=4+1 from rfl,pow_succ W.A 4,Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right hc4 (W.ha _ _)).trans
      (single_le_sum (f:=fun r => (W.A^4) i r*W.A r W.j)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ i))
  have hy2 : 21/100*R^3*(W.A^2) i W.j ≤ (W.A^5) i W.j := by
    rw [show 5=3+2 from rfl,pow_add,Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right hc3 (powers_nn W.ha _ _ _)).trans
      (single_le_sum (f:=fun r => (W.A^3) i r*(W.A^2) r W.j)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i))
  have hp : 0 ≤ hamPath W.A i W.j e x := add_nonneg
    (mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _))
    (mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _))
  exact (W.inN.mp h5).not_ge ((splitFinal hr W.hs hs' (W.ha _ _) (powers_nn W.ha _ _ _)
    (powers_nn W.ha _ _ _) hp hy1 hy2 hP hT5 h4).trans hcost)

noncomputable def triShare (t u v i : Fin 6) : ℝ :=
  W.crossTri t u v+W.crossTri t u i+W.crossTri t v i

set_option maxHeartbeats 800000 in
lemma shareBound {R : ℝ} (_hr : 0 ≤ R) {u v i : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hvi : v ≠ i)
    (hu : R ≤ W.A u u) (hv : R ≤ W.A v v) (t : Fin 6) :
    W.triShare t u v i ≤ (W.A^3) t t ∧ R*W.triShare t u v i ≤ (W.A^4) t t := by
  let B : Finset (Fin 6) := {u,v,i}
  have hb (f : Fin 6 → Fin 6 → ℝ) :
      ∑ r ∈ B, ∑ q ∈ B, f r q =
        f u u+(f u v+f u i)+(f v u+(f v v+f v i)+(f i u+(f i v+f i i))) := by
    simp only [B,sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi]
  have hn (r q) : 0 ≤ W.A t r*W.A r q*W.A q t :=
    mul_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _)) (W.ha _ _)
  constructor
  · refine le_trans ?_ (lowThreeBound W.ha B t t)
    simp only [B,triShare,crossTri,lowThree,lowTwo,
      sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi]
    linarith only [hn u u,hn v v,hn i i]
  have hfull : ∑ r ∈ B, ∑ q ∈ B, W.A t r*(W.A^2) r q*W.A q t ≤ (W.A^4) t t := by
    rw [show 4=3+1 from rfl,pow_succ W.A 3,pow_succ' W.A 2,Matrix.mul_apply,sum_comm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun q _ _ => mul_nonneg (show 0 ≤ (W.A*W.A^2) t q by
        rw [← pow_succ']; exact powers_nn W.ha _ _ _) (W.ha _ _)))
    refine sum_le_sum fun q _ => ?_
    rw [Matrix.mul_apply,sum_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun r _ _ =>
      mul_nonneg (mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (W.ha _ _)
  have hstep (r q) (hh : R ≤ W.A r r ∨ R ≤ W.A q q) :
      R*(W.A t r*W.A r q*W.A q t) ≤ W.A t r*(W.A^2) r q*W.A q t := by
    have h2 : R*W.A r q ≤ (W.A^2) r q := by
      rw [sq,Matrix.mul_apply]
      have hl (p : Fin 6) := single_le_sum (f:=fun k => W.A r k*W.A k q)
        (fun _ _ => mul_nonneg (W.ha _ _) (W.ha _ _)) (mem_univ p)
      rcases hh with h|h
      · exact (mul_le_mul_of_nonneg_right h (W.ha _ _)).trans (hl r)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left h (W.ha _ _)).trans (hl q)
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (W.ha t r)) (W.ha q t)]
  have hdiag (r) : 0 ≤ W.A t r*(W.A^2) r r*W.A r t :=
    mul_nonneg (mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (W.ha _ _)
  rw [hb] at hfull
  unfold triShare crossTri
  linarith only [hfull,hdiag u,hdiag v,hdiag i,hstep u v (.inl hu),hstep v u (.inl hv),
    hstep u i (.inl hu),hstep v i (.inl hv),hstep i u (.inr hu),hstep i v (.inr hv)]

set_option maxHeartbeats 2000000 in
lemma shareTrace {u v i t : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hut : u ≠ t)
    (hvi : v ≠ i) (hvt : v ≠ t) (hit : i ≠ t)
    (hiu : W.A i i ≤ W.A u u) (hiv : W.A i i ≤ W.A v v)
    (htu : W.A t t ≤ W.A u u) (htv : W.A t t ≤ W.A v v) :
    let T := W.A u u+W.A v v
    let P : Finset (Fin 6) := {u,v,i,t}
    T^3-3*T*(W.A^2).trace+2*W.triSum P P P ≤
      6*(W.crossTri i u v+W.triShare t u v i) := by
  intro T P
  have h2 : (∑ a ∈ P, ∑ b ∈ P, W.A a b*W.A b a) ≤ (W.A^2).trace := by
    change _ ≤ ∑ a, (W.A^2) a a
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ => powers_nn W.ha _ _ _))
    exact sum_le_sum fun a _ => (lowTwoBound W.ha P a a).2
  have hp : 0 ≤ T := add_nonneg (W.ha u u) (W.ha v v)
  have diag (r) (hr : W.A r r ≤ W.A u u) :
      0 ≤ (3*T-2*W.A r r)*W.A r r^2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold T
    linarith only [hr,W.ha u u,W.ha v v]
  have pair (a b) (hh : W.A a a+W.A b b ≤ T) :
      0 ≤ (T-W.A a a-W.A b b)*(W.A a b*W.A b a) :=
    mul_nonneg (by linarith only [hh]) (mul_nonneg (W.ha _ _) (W.ha _ _))
  have h := mul_le_mul_of_nonneg_left h2 hp
  have hd := diag i hiu
  have he := diag t htu
  have hui' := pair u i (add_le_add le_rfl hiv)
  have hut' := pair u t (add_le_add le_rfl htv)
  have hvi' := pair v i (by unfold T; linarith only [hiu])
  have hvt' := pair v t (by unfold T; linarith only [htu])
  have hit' := pair i t (add_le_add hiu htv)
  simp only [P,triSum,triShare,crossTri,
    sum_insert (by simp [huv,hui,hut] : u ∉ ({v,i,t} : Finset _)),
    sum_insert (by simp [hvi,hvt] : v ∉ ({i,t} : Finset _)),sum_pair hit] at h ⊢
  unfold T at *
  linarith only [h,hd,he,hui',hut',hvi',hvt',hit']

lemma shareCut {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {u v i t : Fin 6} (huv : u ≠ v) (hui : u ≠ i) (hut : u ≠ t)
    (hvi : v ≠ i) (hvt : v ≠ t) (hit : i ≠ t)
    (hi : W.A i i ≤ W.s) (ht0 : W.A t t ≤ W.s)
    (hall : ∀ r ∉ ({u,v,i,t} : Finset (Fin 6)), W.cutRow r) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    R ≤ W.A u u ∧ R ≤ W.A v v ∧ 525/1000*R^3 < W.crossTri i u v+W.triShare t u v i := by
  intro R
  let P : Finset (Fin 6) := {u,v,i,t}
  have hc : Pᶜ.card = 2 := by rw [card_compl]; simp [P,huv,hui,hut,hvi,hvt,hit]
  have h := (W.duoAt hz hx hx').1
  have hR : 0 < R := h.pos
  have hb (r) (hr : r ∈ Pᶜ) : W.A r r < W.s ∧ (W.A^3) r r ≤ R^3/8 :=
    W.cutRowBound hz hx hx' hs (hall r (mem_compl.mp hr))
  have h1 : ∑ r ∈ Pᶜ, W.A r r ≤ ∑ _r ∈ Pᶜ, W.s := sum_le_sum fun r hr => (hb r hr).1.le
  have h2 : ∑ r ∈ Pᶜ, (W.A^3) r r ≤ ∑ _r ∈ Pᶜ, R^3/8 := sum_le_sum fun r hr => (hb r hr).2
  rw [sum_const,hc,nsmul_eq_mul] at h1 h2
  norm_num at h1 h2
  have h3 := sum_add_sum_compl P fun r => W.A r r
  rw [W.tr] at h3
  simp only [P,sum_insert (by simp [huv,hui,hut] : u ∉ ({v,i,t} : Finset _)),
    sum_insert (by simp [hvi,hvt] : v ∉ ({i,t} : Finset _)),sum_pair hit] at h3
  change W.s ≤ 6/100*R at hs
  have ht : 1-24/100*R ≤ W.A u u+W.A v v := by
    unfold P at h1
    linarith only [h1,h3,hi,ht0,hs]
  have hm : 5*R ≤ 4*(1-W.l z) := h.small
  have hu : R ≤ W.A u u := by linarith only [hm,h.diag v,ht,hR]
  have hv : R ≤ W.A v v := by linarith only [hm,h.diag u,ht,hR]
  refine ⟨hu,hv,?_⟩
  have hj : (W.A u u+W.A v v)^2 ≤ 2*(W.A^2).trace := by
    linarith only [W.triSquare u v i huv hui hvi,sq_nonneg (W.A u u-W.A v v),sq_nonneg (W.A i i),
      mul_nonneg (W.ha u v) (W.ha v u),mul_nonneg (W.ha v i) (W.ha i v),
      mul_nonneg (W.ha u i) (W.ha i u)]
  have h4 := W.deepSpectral hx (hz x) hx' (rfl : ∑ i ∈ (univ.erase z).erase x, W.l i = R)
    (add_le_add (h.diag u) (h.diag v) |>.trans (le_of_eq (two_mul _).symm)) hj (W.duoAt hz hx hx').2.2.1 hR ht
  have h5 := W.triCut Pᶜ
  rw [compl_compl] at h5
  have h6 := W.shareTrace huv hui hut hvi hvt hit
    (by linarith only [hu,hR,hi,hs]) (by linarith only [hv,hR,hi,hs])
    (by linarith only [hu,hR,ht0,hs]) (by linarith only [hv,hR,ht0,hs])
  dsimp only [P] at h5 h2
  linarith only [h2,h4,h5,h6]

set_option maxHeartbeats 1000000 in
lemma divideEnd {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase y, W.l i))
    {i t x : Fin 6} (hij : i ≠ W.j) (hix : i ≠ x) (htj : t ≠ W.j) (htx : t ≠ x)
    (hjx : W.j ≠ x) (hx : W.cutRow x)
    (h4 : W.N 4 = {i}) (h5 : t ∈ W.N 5) (h3 : t ∉ W.N 3)
    (hret : W.N 6 ⊆ W.N 8 ∨ (∃ e, W.N 5 = {e} ∧ (e ∈ W.N 7 ∨ e ∈ W.N 8)) ∨
      (∃ e r, e ≠ r ∧ W.N 5 = {e,r} ∧ e ∈ W.N 7 ∧ r ∈ W.N 8)) : False := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  have h := (W.duoAt hz hy hy').1
  have hr : 0 < R := h.pos
  have hi : i ∈ W.N 4 := by rw [h4]; simp
  have hit : i ≠ t := fun e => W.near hi (e.symm ▸ h5)
  let S : Finset (Fin 6) := {i,t,W.j,x}
  have hc : Sᶜ.card = 2 := by rw [card_compl]; simp [S,hit,hij,hix,htj,htx,hjx]
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hc
  have hn (r) (hm : r ∈ Sᶜ) : r ≠ i ∧ r ≠ t := by
    simp [S] at hm
    tauto
  obtain ⟨hui,hut⟩ := hn u (by rw [hpair]; simp)
  obtain ⟨hvi,hvt⟩ := hn v (by rw [hpair]; simp)
  have hall (r) (hm : r ∉ ({u,v,i,t} : Finset _)) : W.cutRow r := by
    have hh : r ∈ S := by
      by_contra hg
      have hp := mem_compl.mpr hg
      rw [hpair] at hp
      simp at hm hp
      tauto
    simp only [S,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · simp at hm
    · simp at hm
    · exact Or.inl rfl
    exact hx
  have hid : W.A i i < W.s := by
    by_cases h2 : i ∈ W.N 2
    · have h0 : i ∉ W.N 0 := fun hn => (W.inN.mp hn).not_ge
        (no_third W.ha W.hd W.hl W.hs (W.inN.mp h2) (W.inN.mp hi) (by decide) 0 (by decide) (by decide))
      exact W.fresh_lt (m:=0) h2 h0
    exact W.fresh_lt (m:=2) hi h2
  obtain ⟨hu,hv,ht⟩ := W.shareCut hz hy hy' hs huv hui hut hvi hvt hit hid.le
    (W.fresh_lt (m:=3) h5 h3).le hall
  change 525/1000*R^3 < _ at ht
  have hsmall : W.triShare t u v i < 21/100*R^3 := by
    by_contra! hh
    have hl := W.shareBound hr.le huv hui hvi hu hv t
    exact W.splitSmall hz hy hy' hs htj hit.symm htx hij.symm hjx hix hi hx h3 h5 (hh.trans hl.1)
      (show 21/100*R^4 ≤ (W.A^4) t t by linarith only [hl.2,mul_le_mul_of_nonneg_left hh hr.le])
  have hlarge : 3/10*R^3 ≤ W.crossTri i u v := by linarith only [ht,hsmall,pow_pos hr 3]
  have hcube : 3/10*R^3 ≤ (W.A^3) i i := by
    refine hlarge.trans (le_trans ?_ (lowThreeBound W.ha {u,v} i i))
    simp only [crossTri,lowThree,lowTwo,sum_pair huv]
    linarith only [mul_nonneg (W.ha i u) (mul_nonneg (W.ha u u) (W.ha u i)),
      mul_nonneg (W.ha i v) (mul_nonneg (W.ha v v) (W.ha v i))]
  have hfour : 3/10*R^4 ≤ (W.A^4) i i := by
    linarith only [mul_le_mul_of_nonneg_left hlarge hr.le,W.crossFourth hr.le huv hu hv i]
  have hg := W.relaxedGain hz hy hy' hs hi hcube hfour
  rcases hret with h6|⟨e,he,hq⟩|⟨e,r,her,he,h7,h8⟩
  · exact W.surgeSix h hs h4 hg.1 h6
  · exact W.surgeSingle h hs h4 hg he hq
  exact W.surgeMixed h hs h4 hg her he h7 h8

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma chainSingle {p : ℕ} {i : Fin 6} (hi : W.N p = {i}) (r : Fin 6) :
    W.A r i*W.col8 p i ≤ W.col8 (p+1) r := by
  have hh : (∑ j ∈ ({i} : Finset (Fin 6)), W.A r j*W.col8 p j) ≤ W.col8 (p+1) r := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    rw [← hi]
    exact W.inN.mpr hneg
  simpa only [sum_singleton] using hh

end NLA.Statements.MF15.Eight
