import MF15Proof.FreshDips

/-! Combine gains for different return lengths.
Compare elementary symmetric functions for the four residual roots. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma fourthCycles {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    {i : Fin 6} {q : ℕ} (hi : i ∈ W.N 4) (hj : i ∈ W.N q) (hq : 4 < q) (hm : q ≤ 8)
    (hs : W.s ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)/5) :
    let R := ∑ i ∈ (univ.erase z).erase x, W.l i
    (W.A^4) i i ≤ R^4/32 ∧ (W.A^5) i i ≤ R^5/20 := by
  obtain ⟨h,-⟩ := W.duoAt hz hx hx'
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
  rw [hEq] at hs h ⊢
  let f := fun n => lev W.S W.l W.s n i W.j
  have h4 := W.inN.mp hi
  have hq' := W.inN.mp hj
  have hr := h.pos
  have hp : 0 < f 4 := pos_of_mul_pos_right
    (by unfold f; linarith only [lev_pair W.hd W.hs 4 i W.j,h4,powers_nn W.ha 4 i W.j] :
      0 < W.s*f 4) W.hs.le
  obtain ⟨h1,_,h3,_⟩ := tight_local W.ha W.hd W.hl W.hs i W.j (by decide : 3 ≤ 4)
    hq h4 hq' a b c d hab hac had hbc hbd hcd
  change 6*f 4 ≤ R*f 3 at h1
  change 16*f 6 ≤ R^3*f 3 at h3
  have hpos := pos_of_mul_pos_right ((by positivity : 0 < 6*f 4).trans_le h1) hr.le
  obtain ⟨u,v,huv,hu⟩ := h.duo
  have h2 : f 3 ≤ (W.l u+W.l v)*f 2 :=
    pre_ratio W.ha W.hd W.hl W.hs (by decide : 3 ≤ 4) hq h4 hq' u v huv le_rfl (by decide)
  have hp2 := pos_of_mul_pos_right (hpos.trans_le h2) (add_pos (W.hl u) (W.hl v)).le
  have hR := h2.trans (mul_le_mul_of_nonneg_right hu hp2.le)
  have h7 : 12*f 7 ≤ R^4*f 3 := by
    by_cases he : 4+2 < q
    · exact (lateFourTerms W.ha W.hd W.hl W.hs i W.j (by decide : 3 ≤ 4) hq hm
        h4 hq' a b c d z hab hac had hbc hbd hcd ha hb hc' hd hz he).1
    have he' : q = 6 := by
      have h5 : q ≠ 5 := by rintro rfl; exact W.near hi hj
      omega
    subst q
    change f 7 < 0 at hq'
    linarith only [hq',mul_pos (pow_pos hr 4) hpos]
  have pair (k) : f (k+1)+W.s*f k = (W.A^k) i W.j := lev_pair W.hd W.hs _ _ _
  have h0 : 0 ≤ f 1 := no_third W.ha W.hd W.hl W.hs h4 hq' hq.ne 0 (by decide) (by omega)
  have hy : f 2 ≤ (W.A^1) i W.j := by linarith only [pair 1,mul_nonneg W.hs.le h0]
  have push (k : ℕ) : (W.A^k) i i*f 2 ≤ (W.A^(k+1)) i W.j := by
    rw [pow_add, Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_left hy (powers_nn W.ha _ _ _)).trans
      (single_le_sum (f := fun r => (W.A^k) i r*(W.A^1) r W.j)
        (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ i))
  constructor
  · apply le_of_mul_le_mul_right _ hp2
    change f 5 < 0 at h4
    linarith only [push 4,pair 5,mul_neg_of_pos_of_neg W.hs h4,h3,
      mul_le_mul_of_nonneg_left hR (pow_pos hr 3).le]
  apply le_of_mul_le_mul_right _ hp2
  linarith only [push 5,pair 6,h7,mul_le_mul_of_nonneg_left h3 W.hs.le,
    mul_le_mul_of_nonneg_right hs (mul_pos (pow_pos hr 3) hpos).le,
    mul_le_mul_of_nonneg_left hR (pow_pos hr 4).le,mul_pos (pow_pos hr 5) hp2]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma shortEntryAny {R ρ : ℝ} (h : W.Spectral R ρ)
    {p L : ℕ} (hL : 2 ≤ L) (hlp : L < p)
    {i : Fin 6} (hi : i ∈ W.N p) {q : ℕ} (hpq : p < q) (hj : i ∈ W.N q) :
    0 < (W.A^(p-L)) i W.j ∧
    (W.A^p) i W.j ≤ W.s*(R*(R/2)^(L-2)/6)*(W.A^(p-L)) i W.j := by
  let f := fun n => lev W.S W.l W.s n i W.j
  let y := fun n => (W.A^n) i W.j
  have hn := W.inN.mp hi
  have hn' := W.inN.mp hj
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
      f (n+1+k) ≤ (R/2)^k * f (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      have hh := step (n+1+k) (by omega) (by omega)
      exact (show f (n+1+k+1) ≤ R/2*f (n+1+k) by
        linarith only [hh]).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have hu' := hb (L-2) (by omega)
  rw [show n+1+(L-2)=p-1 by omega] at hu'
  have hk : f (n+1) ≤ y n := by
    linarith only [pair n,mul_nonneg W.hs.le (hf n hn (by omega))]
  have hh : f p ≤ (R*(R/2)^(L-2)/6)*y n := by
    linarith only [hx, mul_le_mul_of_nonneg_left
      (hu'.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hr.le]
  exact ⟨pos_of_mul_pos_right (ht.trans_le hh) (by positivity),
    le_trans ha.le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh W.hs.le)⟩

lemma mixLoop (h : W.Spectral R ρ) {m : ℕ} (hm : 1 ≤ m) {r : Fin 6} (hr : r ∈ W.N (m+3))
    {q : ℕ} (hq : m+3 < q) (hr' : r ∈ W.N q) :
    (W.A^2) r r ≤ W.s*(R/6) ∧ (W.A^3) r r ≤ W.s*(R^2/12) := by
  have cost (L : ℕ) (hl : 2 ≤ L) (hp : L < m+3) :
      (W.A^L) r r ≤ W.s*(R*(R/2)^(L-2)/6) := by
    obtain ⟨hy,he⟩ := W.shortEntryAny h hl hp hr hq hr'
    apply le_of_mul_le_mul_right _ hy
    refine le_trans ?_ he
    have hh := single_le_sum (f:=fun i => (W.A^L) r i*(W.A^(m+3-L)) i W.j)
      (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (powers_nn W.ha _ _ _)) (mem_univ r)
    rw [← Matrix.mul_apply,← pow_add,Nat.add_sub_of_le hp.le] at hh
    exact hh
  constructor
  · simpa using cost 2 le_rfl (by omega)
  refine (cost 3 (by decide) (by omega)).trans_eq ?_
  ring

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma mixSum (m L : ℕ) (i : Fin 6) :
    ∑ j, (W.A^L) i j*W.col8 m j = W.col8 (m+L) i := by
  unfold col8
  rw [← Matrix.mul_apply,← W.lev_long,show m+1+L=m+L+1 by omega]

lemma rotatePush {a p r L t : ℕ} (hap : a < p) (hpr : p ≤ r) (hr : r ≤ a+L) (ht : L < t)
    {d M : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ M)
    (hout : ∀ v ∈ W.N a, d ≤ W.A v v)
    (hgain : ∀ v ∈ W.N a, d^(r-a-1)*(W.s*(-W.col8 a v)) ≤ W.col8 r v)
    (hnon : ∀ x, 0 ≤ W.col8 r x+M*(W.A^(t-L)) x W.j)
    (hret : W.N p ⊆ W.N (p+L)) (i : Fin 6) :
    -(W.s*d^(L-1))*W.col8 p i ≤ M*(W.A^(p+t-r)) i W.j := by
  let bnd := W.s*d^(L-1)
  let D := p+L-r
  have hbnd : 0 ≤ bnd := mul_nonneg W.hs.le (pow_nonneg hd _)
  by_cases hi : i ∈ W.N p
  case neg =>
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbnd)
      (le_of_not_gt fun h => hi (W.inN.mpr h))).trans (mul_nonneg hm (powers_nn W.ha _ _ _))
  have hjump (x : Fin 6) {k : ℕ} (hx : x ∈ W.N a) :
      (W.A^(p-a)) i x*d^k ≤ (W.A^(p-a+k)) i x := by
    have he : d ≤ W.A x x := hout x hx
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ d,← mul_assoc,← Nat.add_assoc (p-a) k 1,pow_succ W.A (p-a+k),Matrix.mul_apply]
      exact (mul_le_mul ih he (by positivity) (powers_nn W.ha _ _ _)).trans
        (single_le_sum (f:=fun j => (W.A^(p-a+k)) i j*W.A j x)
          (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ x))
  have term (x : Fin 6) :
      -bnd*((W.A^(p-a)) i x*W.col8 a x) ≤
        (W.A^D) i x*(W.col8 r x+M*(W.A^(t-L)) x W.j) := by
    rcases le_or_gt 0 (W.col8 a x) with hprev|hprev
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbnd)
        (mul_nonneg (powers_nn W.ha _ _ _) hprev)).trans (mul_nonneg (powers_nn W.ha _ _ _) (hnon x))
    have hj := hjump (k:=a+L-r) x (W.inN.mpr hprev)
    rw [show p-a+(a+L-r)=D by unfold D; omega] at hj
    have hg := (hgain x (W.inN.mpr hprev)).trans (le_add_of_nonneg_right
      (mul_nonneg hm (powers_nn W.ha (t-L) x W.j)))
    refine (le_of_eq ?_).trans (mul_le_mul hj hg
      (mul_nonneg (pow_nonneg hd _) (mul_nonneg W.hs.le (neg_nonneg.mpr hprev.le)))
      (powers_nn W.ha _ _ _))
    unfold bnd
    rw [show L-1=a+L-r+(r-a-1) by omega,pow_add]
    ring
  have hall := sum_le_sum (s:=univ) (fun x _ => term x)
  simp only [mul_add,sum_add_distrib,mul_left_comm ((W.A^D) i _) M,← mul_sum] at hall
  rw [W.mixSum,W.mixSum,← Matrix.mul_apply,← pow_add,show a+(p-a)=p by omega,
    show r+D=p+L by unfold D; omega,show D+(t-L)=p+t-r by unfold D; omega] at hall
  exact hall.trans (add_le_of_nonpos_left (W.inN.mp (hret hi)).le)

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma rotateCommon (h : W.Spectral R ρ) {a p r L t : ℕ}
    (hap : a < p) (hpr : p ≤ r) (hr : r ≤ a+L) (ht : L < t)
    (hL : 2 ≤ L) (hL' : L ≤ 5) (hp : p+L ≤ 8)
    (hout : ∀ v ∈ W.N a, 2/5*R ≤ W.A v v)
    (hgain : ∀ v ∈ W.N a, (2/5*R)^(r-a-1)*(W.s*(-W.col8 a v)) ≤ W.col8 r v)
    (hlate : ∀ x ∈ W.N r, x ∈ W.N t ∧ ∃ q, t < q ∧ x ∈ W.N q)
    (hret : W.N p ⊆ W.N (p+L)) : False := by
  let d := 2/5*R
  let c := W.s*d^(L-1)
  have hR := h.pos
  have hd : 0 < d := by unfold d; positivity
  have hc : R*(R/2)^(L-2)/6 < d^(L-1) := by
    unfold d
    interval_cases L <;> norm_num <;>
      linarith only [hR,pow_pos hR 2,pow_pos hR 3,pow_pos hR 4]
  let g := fun x => -W.col8 r x / (W.A^(t-L)) x W.j
  have hN : (W.N r).Nonempty := ⟨W.v r, W.v_in r (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (W.N r) g hN
  let M := g i
  have hY (x : Fin 6) (hx : x ∈ W.N r) :
      0 < (W.A^(t-L)) x W.j ∧ (W.A^t) x W.j < c*(W.A^(t-L)) x W.j := by
    obtain ⟨htx,q,hq,hq'⟩ := hlate x hx
    obtain ⟨h1,h2⟩ := W.shortEntryAny h hL ht htx hq hq'
    exact ⟨h1,h2.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc W.hs) h1)⟩
  have hMpos : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hi)) (hY i hi).1
  have eqi : W.col8 r i = - M * (W.A^(t-L)) i W.j := by
    dsimp [M,g]
    rw [neg_div, neg_neg,div_mul_cancel₀ _ (hY i hi).1.ne']
  have hnon (x : Fin 6) : 0 ≤ W.col8 r x + M*(W.A^(t-L)) x W.j := by
    by_cases hx : x ∈ W.N r
    · have hh := (div_le_iff₀ (hY x hx).1).mp (hmax x hx)
      linarith only [hh]
    refine add_nonneg (le_of_not_gt fun hn => hx (W.inN.mpr hn)) (mul_nonneg hMpos.le ?_)
    exact powers_nn W.ha _ _ _
  have hc' := W.rotatePush hap hpr hr ht hd.le hMpos.le hout hgain hnon hret
  have hh := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hc' x) (powers_nn W.ha (r-p) i x)
  change (∑ x, (W.A^(r-p)) i x*(-c*W.col8 p x)) ≤ _ at hh
  simp only [mul_left_comm ((W.A^(r-p)) i _) (-c),mul_left_comm ((W.A^(r-p)) i _) M,
    ← mul_sum] at hh
  rw [W.mixSum,← Matrix.mul_apply,← pow_add,show p+(r-p)=r by omega,
    show r-p+(p+t-r)=t by omega,eqi] at hh
  linarith only [hh,mul_lt_mul_of_pos_left (hY i hi).2 hMpos]

lemma rotatePair (_h : W.Spectral R ρ) {m : ℕ} {v : Fin 6} (_hv : v ∈ W.N (m+1))
    (hd : 2/5*R ≤ W.A v v) (hs : W.s ≤ 2/5*R)
    (hg : 2/5*R*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+3) v) (k : ℕ) :
    (2/5*R)^k*(W.s*(-W.col8 (m+1) v)) ≤ W.col8 (m+2+k) v := by
  let d := 2/5*R
  have hp : 0 ≤ d := W.hs.le.trans hs
  have hh (n : ℕ) : (d-W.s)*W.col8 (n+1) v+d*W.s*W.col8 n v ≤ W.col8 (n+2) v := by
    have h' : d*(W.A^(n+1)) v W.j ≤ (W.A^(n+2)) v W.j := by
      refine le_trans (mul_le_mul_of_nonneg_right hd (powers_nn W.ha _ _ _)) ?_
      rw [pow_succ' W.A (n+1),Matrix.mul_apply]
      exact single_le_sum (f:=fun i => W.A v i * (W.A^(n+1)) i W.j)
        (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
    unfold col8
    linarith only [h',lev_pair W.hd W.hs (n+2) v W.j,
      congrArg (fun x => d*x) (lev_pair W.hd W.hs (n+1) v W.j)]
  let C := W.s*(-W.col8 (m+1) v)
  have h1 : C ≤ W.col8 (m+2) v := by
    unfold C col8
    linarith only [lev_pair W.hd W.hs (m+2) v W.j,powers_nn W.ha (m+2) v W.j]
  suffices h : d^k*C ≤ W.col8 (m+2+k) v ∧ d^(k+1)*C ≤ W.col8 (m+2+k+1) v from h.1
  induction k with
  | zero =>
    simp only [pow_zero,one_mul,pow_one,Nat.add_zero,Nat.zero_add]
    exact ⟨h1,hg⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h1 := mul_le_mul_of_nonneg_left ih.1 (mul_nonneg hp W.hs.le)
    have h2 := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr (show W.s ≤ d from hs))
    rw [pow_succ d k] at h2
    rw [pow_succ,pow_succ,← Nat.add_assoc (m+2) k 1]
    linarith only [h1,h2,hh (m+2+k)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15
open Finset Matrix

set_option maxHeartbeats 800000 in
lemma cubeScalar8 {R E F G s B l a b c x y w : ℝ}
    (hr : 0 < R) (hs : 0 < s) (hs' : s ≤ R/5)
    (hE : 0 ≤ E) (he : 8*E ≤ 3*R^2)
    (hF : 0 ≤ F) (hf : 16*F ≤ R^3) (hef : 6*F ≤ R*E)
    (hG : 0 ≤ G) (hg : 256*G ≤ R^4)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hw : 0 ≤ w)
    (hax : B*a ≤ x) (hby : B*b ≤ y) (hcw : B*c ≤ w)
    (hd : w < s*y)
    (hstep : (x-R*c+E*b-F*a+G*l ≤ 0 ∧ y-R*x+E*c-F*b+G*a ≤ 0) ∨
      (0 ≤ y-R*x+E*c-F*b+G*a ∧ 0 ≤ w-R*y+E*x-F*c+G*b))
    (hB : s*R^2 ≤ B) (hB' : R^3/16 ≤ B)
    (hcst : s*R^2+R^3/16 ≤ B ∨ 11/48*R^3 ≤ B) : False := by
  have hc' : R^2*c < y := by
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [hd,hcw,mul_le_mul_of_nonneg_right hB hc]
  have hy' : 0 < y := (mul_nonneg (sq_nonneg R) hc).trans_lt hc'
  rcases hstep with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h3 : x ≤ R*c+F*a := by linarith only [h1,mul_nonneg hE hb,mul_nonneg hG hl]
    have h4 : y ≤ R^2*c-E*c+R*F*a := by
      linarith only [h2,mul_le_mul_of_nonneg_left h1 hr.le,mul_le_mul_of_nonneg_right hef hb,
        mul_nonneg hF hb,mul_nonneg hG ha,mul_nonneg hr.le (mul_nonneg hG hl)]
    rcases hcst with h|h
    · have h5 : s*R*a ≤ c := by
        apply le_of_mul_le_mul_left _ hr
        linarith only [h3,hax,mul_le_mul_of_nonneg_right h ha,mul_le_mul_of_nonneg_right hf ha]
      linarith only [hcw,hd,mul_le_mul_of_nonneg_left h4 hs.le,
        mul_le_mul_of_nonneg_left h5 hF,mul_le_mul_of_nonneg_right h hc,
        mul_le_mul_of_nonneg_right hf hc,mul_nonneg hs.le (mul_nonneg hE hc)]
    have h5 : R^2*a ≤ 6*c := by
      apply le_of_mul_le_mul_left _ hr
      linarith only [h3,hax,mul_le_mul_of_nonneg_right h ha,mul_le_mul_of_nonneg_right hf ha]
    have h6 : y ≤ R^2*c := by
      linarith only [h4,mul_le_mul_of_nonneg_left h5 hE,mul_le_mul_of_nonneg_right hef (mul_nonneg hr.le ha)]
    exact hc'.not_ge h6
  have hGa : 16*(G*a) ≤ R*x := by
    linarith only [mul_le_mul_of_nonneg_right hg ha,mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hB' ha).trans hax) hr.le]
  have hGb : 16*(G*b) ≤ R*y := by
    linarith only [mul_le_mul_of_nonneg_right hg hb,mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hB' hb).trans hby) hr.le]
  have h3 : 2*(R*x) ≤ 3*y := by
    linarith only [h1,hGa,mul_le_mul_of_nonneg_right he hc,hc',mul_nonneg hF hb,hy']
  linarith only [h2,hd,hGb,mul_le_mul_of_nonneg_right hs' hy,mul_le_mul_of_nonneg_right he hx,
    mul_le_mul_of_nonneg_left h3 hr.le,mul_nonneg hF hc,mul_pos hr hy']

end NLA.Statements.MF15

namespace NLA.Statements.MF15
open Finset Matrix Filter Topology
variable {A S : Matrix (Fin 6) (Fin 6) ℝ} {l : Fin 6 → ℝ}

theorem powerDiffStep8 (ha : ∀ i j, 0 ≤ A i j) (hd : IsNonnegDiagonalization A S l)
    (hl : ∀ i, 0 < l i) (i j : Fin 6)
    (a b c d u : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d) (hu : ∀ r, l r ≤ l u)
    (m : ℕ) :
    let g := diff4 (l a) (l b) (l c) (l d) (fun k => (A^k) i j)
    0 < g m → 0 < g (m+1) := by
  let f := fun k => (A^k) i j
  let z := fun r => S i r * S⁻¹ r j
  have hf (k : ℕ) : f k = ∑ r ∈ univ, z r*l r^k := by
    unfold f
    rw [hd.2.2,conj_pow_aux S _ hd.1,diagonal_pow,spec_apply]
    rfl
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
    · have hz : 0 ≤ z u := lead_pos ha hd hl i j u hm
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
open Finset Matrix Filter Topology
set_option maxHeartbeats 600000 in
lemma feedbackPoly8 {R σ E F G : ℝ} (hR : 0 < R) (hσ : R/4 ≤ σ)
    (he : E ≤ 3*R^2/8) (hf : F ≤ R^3/16) (hg : G ≤ R^4/256) :
    let D := σ + 0.64*R
    (E + σ*R)*D^2 + (G + σ*F) ≤ (σ + 0.48*R)*D^3 := by
  intro D
  have hs : 0 < σ := by linarith
  have ht : 0 ≤ σ - R/4 := by linarith
  let t := σ - R/4
  have h : 0 ≤ t^4 + 12/5*t^3*R + 4801/2500*t^2*R^2 +
      59071/125000*t*R^3 + 1681/50000000*R^4 := by
    unfold t
    positivity
  unfold t at h
  unfold D
  linear_combination h + (σ + 0.64*R)^2 * he + σ * hf + hg

set_option maxHeartbeats 600000 in
lemma feedbackPolyAlt8 {R σ E F G : ℝ} (hR : 0 < R) (hσ : R/4 ≤ σ)
    (he : E ≤ 3*R^2/8) (hf : F ≤ R^3/16) (hg : G ≤ R^4/256) :
    let D := σ + 0.6*R
    (E + σ*R)*D^2 + (G + σ*F) ≤ (σ + 0.52*R)*D^3 := by
  intro D
  have hs : 0 < σ := by linarith
  have ht : 0 ≤ σ - R/4 := by linarith
  let t := σ - R/4
  have h : 0 ≤ t^4 + 58/25*t^3*R + 903/500*t^2*R^2 +
      1089/2500*t*R^3 + 713/400000*R^4 := by
    unfold t
    positivity
  unfold t at h
  unfold D
  linear_combination h + (σ + 0.6*R)^2 * he + σ * hf + hg

set_option maxHeartbeats 800000 in
lemma feedbackScalar8 {B C : ℝ} (hBC : B=0.64 ∧ C=0.52 ∨ B=0.6 ∧ C=0.48) {R σ E F G s y z b c : ℝ}
    (hR : 0 < R) (hσ : R/4 ≤ σ)
    (he : E ≤ 3*R^2/8) (hf : F ≤ R^3/16) (hg : G ≤ R^4/256)
    (he0 : 0 ≤ E) (hf0 : 0 ≤ F) (hg0 : 0 ≤ G)
    (hy : 0 < y) (hz : z < s*y)
    (hrec : (R+σ)*y ≤ z + (E+σ*R)*b + (G+σ*F)*c)
    (hb : (σ+B*R)*b ≤ y) (hc : (σ+B*R)^3*c ≤ y) :
    C*R < s := by
  have hs : 0 < σ := by linarith
  let D := σ + B*R
  have hB : 0 < B := by rcases hBC with h|h <;> linarith
  have hd : 0 < D := by unfold D; positivity
  have hp : (E + σ*R)*D^2 + (G + σ*F) ≤ (σ + (1-C)*R)*D^3 := by
    rcases hBC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (1:ℝ)-0.52=0.48 by norm_num]; exact feedbackPoly8 hR hσ he hf hg
    · rw [show (1:ℝ)-0.48=0.52 by norm_num]; exact feedbackPolyAlt8 hR hσ he hf hg
  change D*b ≤ y at hb
  change D^3*c ≤ y at hc
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ y*D^3 by positivity)
  linear_combination y * hp + D^3 * hz + D^3 * hrec +
    (E+σ*R)*D^2 * hb + (G+σ*F) * hc

end NLA.Statements.MF15
