import MF15Proof.Spectrum

/-! Apply successive differences to isolate the leading root and bound the loss at a repeated dip.
Integrate the resolvent levels and pass from positive to nonnegative eigenvalues by a limit.
Select negative predecessors with an accumulated diagonal cost and positive edges. -/

namespace NLA.Statements.MF15
open Finset Matrix

noncomputable def dropTerm (a : ℝ) (f : ℕ → ℝ) (m : ℕ) := f (m+1) - a*f m

theorem pos_drop (f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) {m n : ℕ}
    (hm : f m ≤ 0) (hl : m ≤ n) (hh : 0 < f n) :
    ∃ r, m ≤ r ∧ r < n ∧ 0 < dropTerm a f r := by
  obtain ⟨r,hr,hr',he⟩ := neg_diff (fun i => -f i) ha (neg_nonneg.mpr hm) hl (neg_lt_zero.mpr hh)
  exact ⟨r,hr,hr',by unfold dropTerm; linarith only [he]⟩

theorem two_cross {F : ℝ → ℝ} (hc : Continuous F) (z : Finset ℝ)
    (hz : ∀ x, F x = 0 → x ∈ z) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (ha : 0 ≤ F a) (hb : F b < 0) (hh : 0 < F c) : 2 ≤ z.card := by
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hab.le hc.continuousOn
    (show 0 ∈ Set.Icc (F b) (F a) from ⟨hb.le,ha⟩)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hbc.le hc.continuousOn
    (show 0 ∈ Set.Ioo (F b) (F c) from ⟨hb,hh⟩)
  have hxy := hx.2.trans_lt hy.1
  have hsub : ({x,y} : Finset ℝ) ⊆ z := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl
    · exact hz _ hx'
    · exact hz _ hy'
  simpa [hxy.ne] using card_le_card hsub

theorem drop_pattern (G : ℕ → ℝ) (b c d : ℝ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hpn : G p < 0) (hpp : 0 < G (p+1)) (hqn : G q < 0) (hqp : 0 < G (q+1))
    (hF : ∃ (u : Finset (Fin 6)) (w l : Fin 6 → ℝ), u.card ≤ 2 ∧
      ∀ m : ℕ, dropTerm d (dropTerm c (dropTerm b G)) m =
        ∑ i ∈ u, w i * Real.exp (l i * m)) :
    dropTerm c (dropTerm b G) (p-1) < 0 ∨ dropTerm d (dropTerm c (dropTerm b G)) (p-2) < 0 := by
  let H := dropTerm b G
  let J := dropTerm c H
  let U := dropTerm d J
  have h1 : 0 < H p := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hpn).trans hpp)
  have h3 : 0 < H q := sub_pos.mpr ((mul_neg_of_pos_of_neg hb hqn).trans hqp)
  obtain ⟨t,ht,ht',htn⟩ := neg_diff G hb.le hpp.le hq hqn
  change H t < 0 at htn
  obtain ⟨r,hr,hr',hrn⟩ := neg_diff H hc.le h1.le (by omega : p ≤ t) htn
  obtain ⟨w,hw,hw',hwp⟩ := pos_drop H hc.le htn.le ht'.le h3
  change J r < 0 at hrn
  change 0 < J w at hwp
  by_contra! h
  obtain ⟨i,hi,hi',hin⟩ := neg_diff J hd.le (show 0 ≤ J (p-1) from h.1)
    (by omega : p-1 ≤ r) hrn
  obtain ⟨j,hj,hj',hjp⟩ := pos_drop J hd.le hrn.le (by omega : r ≤ w) hwp
  obtain ⟨u,z,l,hu,hf⟩ := hF
  let F := fun x : ℝ => ∑ k ∈ u, z k * Real.exp (l k * x)
  change ∀ m : ℕ, U m = F m at hf
  have he : 0 ≤ F (↑(p-2 : ℕ)) := (hf _).symm ▸ h.2
  have hi0 : F i < 0 := by rw [← hf]; exact hin
  have hj0 : 0 < F j := by rw [← hf]; exact hjp
  obtain ⟨Z,hZ,hZ'⟩ := expZeros u z l i hi0.ne
  have hcont : Continuous F := by unfold F; fun_prop
  have h2 := two_cross hcont Z hZ'
    (by exact_mod_cast (by omega : p-2 < i)) (by exact_mod_cast (by omega : i < j)) he hi0 hj0
  omega

theorem erase_drop {l c : Fin 6 → ℝ} {u : Finset (Fin 6)} {f : ℕ → ℝ}
    (h : ∀ m, f m = ∑ i ∈ u, c i * l i^m) (a : Fin 6) :
    ∀ m, dropTerm (l a) f m = ∑ i ∈ u.erase a, (c i*(l i-l a))*l i^m := by
  intro m
  rw [dropTerm,h,h,mul_sum,← sum_sub_distrib]
  rw [sum_subset (erase_subset a u) (by
    intro i hi hn
    have e : i = a := by by_contra he; exact hn (mem_erase.mpr ⟨he,hi⟩)
    simp [e])]
  exact sum_congr rfl fun i _ => by ring

noncomputable def cubicSum (a b c d : ℝ) := a*b*c + a*b*d + a*c*d + b*c*d

theorem loss_terms {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let x := -lev S l s (p+1) i j
    let y := lev S l s (p-1) i j
    (s+l a+l b+l c)*x ≤ l a*l b*l c*y ∨
      (s+l a+l b+l c+l d)*x ≤ (cubicSum (l a) (l b) (l c) (l d)+l a*l b*l c*l d/s)*y := by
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
  change (s+l a+l b+l c)*(-f (p+1)) ≤ l a*l b*l c*f (p-1) ∨
    (s+l a+l b+l c+l d)*(-f (p+1)) ≤
    (cubicSum (l a) (l b) (l c) (l d)+l a*l b*l c*l d/s)*f (p-1)
  rcases hz with he|he
  · left
    linarith only [he,hpos, show 0 ≤ (l a*l b + l a*l c + l b*l c)*f p by positivity]
  · right
    have hpre' : -(l a*l b*l c*l d)*f (p-2) ≤ l a*l b*l c*l d/s*f (p-1) := by
      field_simp
      linarith only [hpre]
    unfold cubicSum
    linarith only [he,hpos,hpre',show 0 ≤ (l a*l b + l a*l c + l a*l d +
      l b*l c + l b*l d + l c*l d)*f p by positivity]

theorem sym_bounds (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    16*cubicSum a b c d ≤ (a+b+c+d)^3 ∧ 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have h1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*((a+b)*(c+d)) ≤ (a+b+c+d)^2 := by nlinarith [sq_nonneg (a+b-(c+d))]
  constructor
  · unfold cubicSum
    linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c+d),
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a+b),
      mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ a+b+c+d)]
  · have hu := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [hu,pow_le_pow_left₀ (by positivity) h3 2]

theorem scalar_loss (a b c d s x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : 0 < s) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) (hyz : s*y ≤ z)
    (hxs : x ≤ s*z)
    (he : (s+a+b+c)*x ≤ a*b*c*y ∨ (s+a+b+c+d)*x ≤ (cubicSum a b c d+a*b*c*d/s)*y) :
    16*s*x ≤ (a+b+c+d)^2*z := by
  let R := a+b+c+d
  have hr : 0 < R := by unfold R; positivity
  rcases le_total (4*s) R with h|h
  · have hh := pow_le_pow_left₀ (by positivity) h 2
    change 16*s*x ≤ R^2*z
    linarith only [mul_le_mul_of_nonneg_right hh hz.le,mul_le_mul_of_nonneg_left hxs hs.le]
  have hbig : (s+R)*x ≤ (cubicSum a b c d+a*b*c*d/s)*y := by
    unfold R
    rw [show s+(a+b+c+d)=s+a+b+c+d by ring]
    rcases he with h1|h1
    · have h2 : x ≤ a*b*y := by
        apply le_of_mul_le_mul_left _ hc
        linarith only [h1,mul_nonneg (by positivity : 0 ≤ s+a+b) hx.le]
      unfold cubicSum
      linarith only [h1,mul_le_mul_of_nonneg_left h2 hd.le,
        show 0 ≤ (a*c*d+b*c*d+a*b*c*d/s)*y by positivity]
    · exact h1
  obtain ⟨h3,h4⟩ := sym_bounds a b c d ha hb hc hd
  have hh : 16*(cubicSum a b c d+a*b*c*d/s) ≤ (s+R)*R^2 := by
    change 16*cubicSum a b c d ≤ R^3 at h3
    change 256*(a*b*c*d) ≤ R^4 at h4
    have hm : 16*(a*b*c*d/s) ≤ s*R^2 := by
      rw [← mul_div_assoc,div_le_iff₀ hs]
      linarith only [h4,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h 2) (sq_nonneg R)]
    linarith only [hm,h3]
  apply le_of_mul_le_mul_left _ (add_pos hs hr)
  change _ ≤ (s+R)*(R^2*z)
  linarith only [mul_le_mul_of_nonneg_left hbig hs.le,
    mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le hy),
    mul_le_mul_of_nonneg_left hyz (by positivity : 0 ≤ (s+R)*R^2)]

theorem small_loss {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6) {p q : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hnp : lev S l s (p+1) i j < 0) (hnq : lev S l s (q+1) i j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    16*s*(-lev S l s (p+1) i j) ≤ (l a+l b+l c+l d)^2*(A^(p-1)) i j := by
  have hf : 0 ≤ lev S l s (p-1) i j := by
    rw [show p-1=p-2+1 by omega]
    by_contra! hn
    let t : Finset ℕ := {p-2,p,q}
    have hneg (m) (hm : m ∈ t) : lev S l s (m+1) i j < 0 := by
      simp [t] at hm
      rcases hm with rfl|rfl|rfl <;> assumption
    have hi := lev_capacity ha hd hl hs i j t hneg (by simp [t])
    have hu : (univ.image l).card ≤ 6 := card_image_le.trans (by simp)
    have ht : t.card = 3 := by simp [t,show p-2 ≠ p by omega,hq.ne,show p-2 ≠ q by omega]
    omega
  have hh := lev_pair hd hs (p-1) i j
  rw [show p-1+1=p by omega] at hh
  have hi := lev_pair hd hs p i j
  have hfp : 0 < lev S l s p i j :=
    pos_of_mul_pos_right (by linarith [powers_nn ha p i j] : 0 < s*lev S l s p i j) hs.le
  refine scalar_loss _ _ _ _ _ _ _ _ (hl a) (hl b) (hl c) (hl d) hs (neg_pos.mpr hnp) hf
    ?_ ?_ ?_ (loss_terms ha hd hl hs i j hp hq hnp hnq a b c d hab hac had hbc hbd hcd)
  · linarith [mul_nonneg hs.le hf]
  · linarith
  · linarith only [hi,powers_nn ha p i j,
      mul_le_mul_of_nonneg_left (show lev S l s p i j ≤ (A^(p-1)) i j by
        linarith only [hh,mul_nonneg hs.le hf]) hs.le]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

theorem lead_pos (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (i j u : Fin 6) (hm : ∀ r, r ≠ u → l r < l u) :
    0 ≤ S i u * S⁻¹ u j := by
  have hn (n : ℕ) : 0 ≤ ∑ r, (S i r * S⁻¹ r j) * (l r / l u)^n := by
    have h := div_nonneg (powers_nn ha n i j) (pow_pos (hl u) n).le
    rw [hd.2.2,conj_pow_aux S _ hd.1,diagonal_pow,spec_apply,sum_div] at h
    simpa only [div_pow,Pi.pow_apply,mul_div_assoc] using h
  have he : (∑ r : Fin 6, if r = u then S i r * S⁻¹ r j else 0) = S i u * S⁻¹ u j := by simp
  rw [← he]
  refine ge_of_tendsto ?_ (show ∀ᶠ n : ℕ in atTop, 0 ≤ ∑ r, (S i r * S⁻¹ r j) * (l r / l u)^n from Eventually.of_forall hn)
  refine tendsto_finsetSum _ fun r _ => ?_
  by_cases h : r = u
  · subst r
    simpa [(hl u).ne'] using
      (tendsto_const_nhds (x := S i u * S⁻¹ u j) (f := (atTop : Filter ℕ)))
  · have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hl r).le (hl u).le)
      ((div_lt_one (hl u)).mpr (hm r h))
    simpa [h] using h0.const_mul (S i r * S⁻¹ r j)

noncomputable def diff4 (a b c d : ℝ) (f : ℕ → ℝ) :=
  dropTerm d (dropTerm c (dropTerm b (dropTerm a f)))

noncomputable def pairSum (a b c d : ℝ) := a*b+a*c+a*d+b*c+b*d+c*d

theorem diff4_apply (a b c d : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    diff4 a b c d f m = f (m+4) - (a+b+c+d)*f (m+3) +
      pairSum a b c d*f (m+2) - cubicSum a b c d*f (m+1) + a*b*c*d*f m := by
  unfold diff4 dropTerm pairSum cubicSum
  ring

theorem diff4_step (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) :
    let g := diff4 (l a) (l b) (l c) (l d) (fun k => lev S l s k i j)
    0 < g m → 0 < g (m+1) := by
  let f := fun k => lev S l s k i j
  let z := fun r => S i r * S⁻¹ r j / (s+l r)
  have hf (k : ℕ) : f k = ∑ r ∈ univ, z r*l r^k := by
    rw [show f k = _ from spec_apply S (fun r => l r^k/(s+l r)) i j]
    exact sum_congr rfl fun r _ => by unfold z; ring
  have hd4 := erase_drop (erase_drop (erase_drop (erase_drop hf a) b) c) d
  let V := (((univ.erase a).erase b).erase c).erase d
  have hV : V.card = 2 := by
    simp [V,card_erase_of_mem,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hv : u ∈ V := by simp [V,hua,hub,huc,hud]
  obtain ⟨v,hv'⟩ := card_eq_one.mp (show (V.erase u).card = 1 by rw [card_erase_of_mem hv,hV])
  have hve := (mem_erase.mp (hv'.symm ▸ mem_singleton_self v : v ∈ V.erase u)).1
  have he : (V.erase v) = {u} := by
    rw [← insert_erase hv,hv',erase_insert_of_ne hve.symm,erase_singleton]
    simp
  have h5 := erase_drop hd4 v
  rw [show ((((univ.erase a).erase b).erase c).erase d).erase v = {u} from he] at h5
  intro g hg
  have hn : 0 ≤ g (m+1) - l v * g m := by
    change 0 ≤ dropTerm (l v) (diff4 (l a) (l b) (l c) (l d) f) m
    unfold diff4
    rw [h5,sum_singleton]
    by_cases hm : ∀ r, r ≠ u → l r < l u
    · have hz : 0 ≤ z u := div_nonneg (lead_pos ha hd hl i j u hm) (add_pos hs (hl u)).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg hz (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _)))
        (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _))) (sub_nonneg.mpr (hu _)))
        (pow_pos (hl _) _).le
    · push Not at hm
      obtain ⟨r,hr,hr'⟩ := hm
      have eq := (hu r).antisymm hr'
      have hmem : r = a ∨ r = b ∨ r = c ∨ r = d ∨ r = v := by
        have ht : r ∉ V.erase v := by simp [he,hr]
        simp [V] at ht
        grind
      rcases hmem with rfl|rfl|rfl|rfl|rfl <;> simp [eq]
  exact (mul_pos (hl v) hg).trans_le (sub_nonneg.mp hn)

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

def HeavyDip (A S : Matrix (Fin 6) (Fin 6) ℝ) (l : Fin 6 → ℝ) (s : ℝ)
    (j : Fin 6) (m : ℕ) (T H : ℝ) (i : Fin 6) : Prop :=
  2*s*lev S l s (m+1) i j + 2*T*(A^m) i j + (T^2+H)*(A^(m-1)) i j < 0

theorem HeavyDip.neg (ha : ∀ i j, 0 ≤ A i j) (hs : 0 < s)
    {i j : Fin 6} {m : ℕ} {T H : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ H) (h : HeavyDip A S l s j m T H i) :
    lev S l s (m+1) i j < 0 := by
  unfold HeavyDip at h
  by_contra! hn
  exact h.not_ge (add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (powers_nn ha _ _ _)))
    (mul_nonneg (add_nonneg (sq_nonneg _) hh) (powers_nn ha _ _ _)))

noncomputable def futureD (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6) (m M : ℕ) :=
  ∑ k ∈ Ioc m M, A (v k) (v k)

theorem future_nn (ha : ∀ i j, 0 ≤ A i j) (v : ℕ → Fin 6) (m M : ℕ) :
    0 ≤ futureD A v m M := sum_nonneg fun _ _ => ha _ _

noncomputable def futureH (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6) (m M : ℕ) :=
  ∑ k ∈ Ioc m M, A (v k) (v k)^2

theorem future_sq (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6) (m M : ℕ) :
    0 ≤ futureH A v m M := sum_nonneg fun _ _ => sq_nonneg _

theorem heavy_return (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) {j : Fin 6} {p q M : ℕ} (hp : 2 ≤ p) (hq : p < q)
    (hm : q ≤ M) (v : ℕ → Fin 6) (hv : v q = v p)
    (h : HeavyDip A S l s j p (futureD A v p M) (futureH A v p M) (v p))
    (hnq : lev S l s (q+1) (v q) j < 0)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    8*(∑ m ∈ Icc p M, A (v m) (v m))^2 < (l a+l b+l c+l d)^2 := by
  rw [hv] at hnq
  have ht := future_nn ha v p M
  have he := small_loss ha hd hl hs (v p) j hp hq (h.neg ha hs ht (future_sq A v p M)) hnq
    a b c d hab hac had hbc hbd hcd
  have hu : A (v p) (v p)^2 ≤ futureH A v p M := by
    rw [← hv]
    exact single_le_sum (f := fun k => A (v k) (v k)^2)
      (fun k _ => sq_nonneg _) (mem_Ioc.mpr ⟨hq,hm⟩)
  have hh : A (v p) (v p)*(A^(p-1)) (v p) j ≤ (A^p) (v p) j := by
    have h1 := single_le_sum (s := univ) (f := fun k => A (v p) k*(A^(p-1)) k j)
      (fun k _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ (v p))
    rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at h1
    exact h1
  rw [← Ioc_insert_left (hq.le.trans hm),sum_insert (by simp)]
  change 8*(A (v p) (v p)+futureD A v p M)^2 < _
  by_contra! hz
  unfold HeavyDip at h
  linarith only [h,he,mul_le_mul_of_nonneg_left hh ht,
    mul_le_mul_of_nonneg_right hu (powers_nn ha (p-1) (v p) j),
    mul_le_mul_of_nonneg_right hz (powers_nn ha (p-1) (v p) j)]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ} {s : ℝ}

theorem shifted_diag (hd : IsNonnegDiagonalization A S l) {e : ℝ} (he : 0 < e) :
    IsNonnegDiagonalization (A + e • (1 : Matrix (Fin n) (Fin n) ℝ)) S (fun i => l i + e) := by
  refine ⟨hd.1, fun i => add_nonneg (hd.2.1 i) he.le, ?_⟩
  have heq : diagonal (fun i : Fin n => l i + e) = diagonal l + e • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hd.2.2, heq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hd.1)]

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix MeasureTheory
variable {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}

theorem level_to_power (hl : ∀ i, 0 ≤ l i) (m : ℕ) (i j : Fin n)
    (hk : ∀ s : ℝ, 0 < s → 0 ≤ lev S l s (m+1) i j)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ powAlong S l (m+p) i j := by
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  let F := fun a : Fin n => fun s : ℝ =>
    ((S i a * S⁻¹ a j) * l a ^ m) * Real.rpowIntegrand₀₁ p s (l a)
  have hi (a : Fin n) (_ : a ∈ univ) : Integrable (F a) (μ.restrict (Set.Ioi 0)) :=
    (hμ (l a) (hl a)).1.integrable.const_mul _
  have he : powAlong S l (m+p) i j = ∫ s in Set.Ioi 0, ∑ a, F a s ∂μ := by
    rw [integral_finsetSum _ hi, powAlong, spec_apply]
    apply sum_congr rfl
    intro a _
    unfold F
    rw [integral_const_mul, ← (hμ (l a) (hl a)).2,
      Real.rpow_add_of_nonneg (hl a) (Nat.cast_nonneg _) hp.1.le, Real.rpow_natCast]
    simp only [mul_assoc]
  rw [he]
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  refine le_trans (mul_nonneg (Real.rpow_nonneg hs'.le (p-1)) (hk s hs')) (le_of_eq ?_)
  rw [lev, spec_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  unfold F
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp hs'.le (hl a), pow_succ]
  ring

theorem power_tail (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (M : ℕ) (hk : ∀ s : ℝ, 0 < s → ∀ i j, 0 ≤ lev S l s (M+1) i j)
    (t : ℝ) (ht : (M : ℝ) ≤ t) (i j : Fin n) :
    0 ≤ powAlong S l t i j := by
  let m := ⌊t⌋₊
  have ht0 := (Nat.cast_nonneg M (α := ℝ)).trans ht
  have hm : M ≤ m := (Nat.le_floor ht)
  have htm : (m : ℝ) ≤ t := Nat.floor_le ht0
  rcases htm.eq_or_lt with h|h
  · rw [← h, powAlong]
    have e : (fun a => l a ^ (m : ℝ)) = l ^ m := by ext; simp
    rw [e, ← diagonal_pow, ← conj_pow_aux _ _ hd.1, ← hd.2.2]
    exact powers_nn ha m i j
  have hp : t - m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by
    have : t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith⟩
  have hk' (s : ℝ) (hs : 0 < s) : ∀ a, 0 ≤ lev S l s (m+1) a j := by
    suffices ∀ k, M ≤ k → ∀ a, 0 ≤ lev S l s (k+1) a j from this m hm
    intro k hkM
    induction k, hkM using Nat.le_induction with
    | base => exact fun a => hk s hs a j
    | succ m hm ih =>
      intro a
      rw [lev_next hd s (m+1), Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ha _ _) (ih k)
  simpa using level_to_power hd.2.1 m i j (fun s hs => hk' s hs i) hp

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}

theorem shift_limit (_hl : ∀ i, 0 ≤ l i) (t : ℝ) (ht : 0 < t) (i j : Fin n)
    (h : ∀ e : ℝ, 0 < e → 0 ≤ powAlong S (fun a => l a + e) t i j) :
    0 ≤ powAlong S l t i j := by
  have hc : Continuous (fun e => powAlong S (fun a => l a + e) t i j) := by
    simp only [powAlong,spec_apply]
    fun_prop (disch := first | exact ht.le | positivity)
  have h0 := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  simpa using ge_of_tendsto h0 (eventually_mem_nhdsWithin.mono (fun e he => h e he))

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ} {s : ℝ}

theorem diag_le_max (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (z : Fin 6) (hz : ∀ i, l i ≤ l z) (i : Fin 6) :
    A i i ≤ l z := by
  have ht (n : ℕ) : (A^n).trace = ∑ a, l a^n := by
    have hinv := nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hd.1)
    rw [hd.2.2, conj_pow_aux S _ hd.1, diagonal_pow, trace_mul_comm, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul, trace_diagonal]
    rfl
  have hp (n : ℕ) : (A i i)^n ≤ (A^n) i i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_apply]
      exact (mul_le_mul_of_nonneg_left ih (ha i i)).trans
        (single_le_sum (f := fun k => A i k*(A^n) k i)
          (fun k _ => mul_nonneg (ha _ _) (powers_nn ha _ _ _)) (mem_univ i))
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (6:ℝ) ((one_lt_div (hl z)).mpr h)
  rw [div_pow,lt_div_iff₀ (pow_pos (hl z) n)] at hn
  have hh : (A i i)^n ≤ (A^n).trace := (hp n).trans
    (single_le_sum (f := fun k => (A^n) k k) (fun k _ => powers_nn ha n k k) (mem_univ i))
  rw [ht] at hh
  have he : ∑ a, l a^n ≤ ∑ _a : Fin 6, l z^n :=
    sum_le_sum fun a _ => pow_le_pow_left₀ (hl a).le (hz a) n
  exact hn.not_ge (hh.trans (by simpa using he))

noncomputable def dips (S : Matrix (Fin 6) (Fin 6) ℝ) (l : Fin 6 → ℝ) (s : ℝ)
    (j : Fin 6) (m : ℕ) := univ.filter (fun i => lev S l s (m+1) i j < 0)

noncomputable def costB (A S : Matrix (Fin 6) (Fin 6) ℝ) (l : Fin 6 → ℝ) (s : ℝ)
    (j : Fin 6) (m : ℕ) (T H : ℝ) (i : Fin 6) : ℝ :=
  2*s*lev S l s (m+1) i j +
    if m = 0 then 0 else 2*T*(A^m) i j + (T^2+H)*(A^(m-1)) i j

theorem costB_lo (ha : ∀ i j, 0 ≤ A i j) (S : Matrix (Fin 6) (Fin 6) ℝ)
    (l : Fin 6 → ℝ) (s : ℝ) (j : Fin 6) (m : ℕ) {T H : ℝ}
    (ht : 0 ≤ T) (hh : 0 ≤ H) (i : Fin 6) :
    2*s*lev S l s (m+1) i j ≤ costB A S l s j m T H i := by
  unfold costB
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg (by positivity) (powers_nn ha _ _ _))
    (mul_nonneg (by positivity) (powers_nn ha _ _ _))

theorem score_step (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hs : 0 < s) {i j : Fin 6} {m : ℕ} {T H : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ H)
    (h : costB A S l s j (m+1) T H i < 0) :
    ∃ k, 0 < A i k ∧ costB A S l s j m (T+A i i) (H+(A i i)^2) k < 0 := by
  let d := A i i
  let B := costB A S l s j m (T+d) (H+d^2)
  let f := fun k => A i k * B k
  have hneg := neg_of_mul_neg_right ((costB_lo ha S l s j (m+1) ht hh i).trans_lt h)
    (by positivity : 0 ≤ 2*s)
  have hsum : (∑ k ∈ univ.erase i, f k) ≤ costB A S l s j (m+1) T H i := by
    rw [sum_erase_eq_sub (mem_univ i)]
    by_cases hm : m = 0
    · subst m
      have he : ∑ k, f k = 2*s*lev S l s (1+1) i j := by
        rw [lev_next hd s 1,Matrix.mul_apply,mul_sum]
        apply sum_congr rfl
        intro k _
        simp only [f,B,costB,ite_true,add_zero]
        ring
      rw [he]
      have hp : 0 ≤ lev S l s 1 i j := by
        by_contra! hh'
        linarith only [lev_pair hd hs 1 i j,hneg,mul_neg_of_pos_of_neg hs hh',powers_nn ha 1 i j]
      have hf : 0 ≤ f i := by
        simp only [f,B,costB,ite_true,add_zero]
        exact mul_nonneg (ha _ _) (mul_nonneg (by positivity) hp)
      exact (sub_le_self _ hf).trans (costB_lo ha S l s j 1 ht hh i)
    have he : ∑ k, f k = 2*s*lev S l s (m+1+1) i j +
        2*(T+d)*(A^(m+1)) i j + ((T+d)^2+(H+d^2))*(A^m) i j := by
      have eq (k) : f k = 2*s*(A i k*lev S l s (m+1) k j) +
          2*(T+d)*(A i k*(A^m) k j) + ((T+d)^2+(H+d^2))*(A i k*(A^(m-1)) k j) := by
        simp only [f,B,costB,ite_eq_right hm]
        ring
      simp_rw [eq]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
        ← Matrix.mul_apply,← Matrix.mul_apply,← Matrix.mul_apply,
        ← lev_next hd,← pow_succ',← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [he]
    simp only [f,B,d,costB,ite_eq_right hm,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    linarith only [congrArg (fun z => 2*A i i*z) (lev_pair hd hs (m+1) i j),
      mul_nonpos_of_nonneg_of_nonpos (ha i i) hneg.le,
      mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg (T+A i i)) (add_nonneg hh (sq_nonneg (A i i)))) (ha i i)) (powers_nn ha (m-1) i j)]
  by_contra! hn
  apply h.not_ge
  apply le_trans _ hsum
  refine sum_nonneg fun k _ => ?_
  rcases (ha i k).eq_or_lt with h0|hpos
  · simp [f,← h0]
  exact mul_nonneg hpos.le (hn k hpos)

theorem two_dips (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (hs : 0 < s) (i j : Fin 6)
    (t : Finset ℕ) (ht : ∀ m ∈ t, lev S l s (m+1) i j < 0) : t.card ≤ 2 := by
  by_cases h : t.Nonempty
  · have := lev_capacity ha hd hl hs i j t ht h
    have h6 : (univ.image l).card ≤ 6 := card_image_le.trans (by simp)
    omega
  simp [not_nonempty_iff_eq_empty.mp h]

noncomputable def pathW (A : Matrix (Fin 6) (Fin 6) ℝ) (v : ℕ → Fin 6) (a b : ℕ) :=
  ∏ m ∈ Ico a b, A (v (m+1)) (v m)

end NLA.Statements.MF15
