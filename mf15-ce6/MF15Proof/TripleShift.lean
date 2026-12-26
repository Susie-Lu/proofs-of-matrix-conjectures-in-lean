import MF15Proof.SeparatedRows

/-! Use two repeated rows in a triple to constrain its third cube moment. -/

namespace NLA.Statements.MF15.Eight

set_option maxHeartbeats 1000000 in
lemma shiftCofactor {a p f w c k g l b s H J V X Y Z ρ R : ℝ}
    (hR : 0 ≤ R) (ha : a ≤ ρ) (hc : c ≤ ρ) (hp : 0 ≤ p) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hs : 0 < s) (hρ : 0 ≤ ρ) (hV : 0 < V)
    (hd : 0 < a*(c*b-k*l)-p*(w*b-k*g)+f*(w*l-c*g))
    (he : ρ*R ≤ a*c-p*w+b*(a+c)-g*f-l*k)
    (ht : R ≤ a+c+b-ρ)
    (hm : 0 ≤ a*c-p*w+b*ρ)
    (hu : -s*H ≤ a*H+p*J-f*V ∧ a*H+p*J-f*V ≤ X)
    (hv : -s*J ≤ w*H+c*J-k*V ∧ w*H+c*J-k*V ≤ Y)
    (hz : s*V ≤ g*H+l*J-b*V ∧ g*H+l*J-b*V ≤ Z) :
    s*R*V < g*X+l*Y+b*Z := by
  have h1 := add_nonneg (mul_nonneg (sub_nonneg.mpr hc) hg) (mul_nonneg hl hw)
  have h2 := add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hl) (mul_nonneg hg hp)
  have h3 := add_nonneg hm (mul_nonneg hs.le (hR.trans ht))
  have h4 := add_pos_of_nonneg_of_pos hρ hs
  refine lt_of_mul_lt_mul_left ?_ h4.le
  linarith only [mul_pos hd hV,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le) hV.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg s)) hV.le,
    mul_le_mul_of_nonneg_left hu.1 h1,mul_le_mul_of_nonneg_left hv.1 h2,
    mul_le_mul_of_nonneg_left hz.1 h3,
    mul_le_mul_of_nonneg_left hu.2 (mul_nonneg h4.le hg),
    mul_le_mul_of_nonneg_left hv.2 (mul_nonneg h4.le hl),
    mul_le_mul_of_nonneg_left hz.2 (mul_nonneg h4.le hb)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

structure ShiftBlock (W : Eight) (R ρ : ℝ) (u v t : Fin 6) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  bound : 53/100*R ≤ ρ → ∀ T : ℝ, 1-18/100*R ≤ T →
    3/2*R^3 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace
  hs : W.s ≤ R/5
  huv : u ≠ v
  hut : u ≠ t
  hvt : v ≠ t
  budget : ∀ i ∉ ({u,v,t} : Finset (Fin 6)),
    W.A i i ≤ 6/100*R
  cube : (∑ i ∈ ({u,v,t} : Finset (Fin 6))ᶜ, (W.A^3) i i) ≤ R^3/4

namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma card : ({u,v,t} : Finset (Fin 6))ᶜ.card = 3 := by
  rw [card_compl]
  simp [D.huv,D.hut,D.hvt]

lemma mass : 1-18/100*R ≤ W.A u u+W.A v v+W.A t t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh : ∑ i ∈ Bᶜ, W.A i i ≤ ∑ _i ∈ Bᶜ, 6/100*R := by
    refine sum_le_sum fun i hi => ?_
    exact D.budget i (mem_compl.mp hi)
  have ht := sum_add_sum_compl B (fun i => W.A i i)
  rw [W.tr] at ht
  unfold B at hh ht
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  simp only [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset (Fin 6))),sum_pair D.hvt] at ht
  linarith only [hh,ht,D.spec.pos]

lemma top : 53/100*R ≤ ρ := by
  linarith only [D.mass,D.spec.small,D.spec.diag u,D.spec.diag v,D.spec.diag t,D.spec.pos]

lemma coeff :
    ρ*R ≤ W.A u u*W.A v v-W.A u v*W.A v u+W.A t t*(W.A u u+W.A v v)-
      W.A t u*W.A u t-W.A t v*W.A v t ∧
    0 ≤ W.A u u*W.A v v-W.A u v*W.A v u+W.A t t*ρ := by
  have hr := D.spec.pos
  have hh := D.square
  unfold SquareBound at hh
  let T := W.A u u+W.A v v+W.A t t
  have ht : 1-ρ-18/100*R ≤ T-ρ := by unfold T; linarith only [D.mass]
  have h0 : 0 ≤ 1-ρ-18/100*R := by linarith only [D.spec.small,hr]
  have hl : 0 ≤ (T-ρ)^2+ρ^2-(W.A^2).trace := by
    linarith only [hh,pow_le_pow_left₀ h0 ht 2,
      mul_le_mul_of_nonneg_right D.spec.small hr.le,sq_nonneg R]
  have hsq := W.triSquare u v t D.huv D.hut D.hvt
  have hU := mul_nonneg (sub_nonneg.mpr (D.spec.diag t)) (h0.trans ht)
  have hr' : R ≤ T-ρ := by linarith only [ht,D.spec.small,hr]
  have hV := mul_le_mul_of_nonneg_left hr' ((W.ha _ _).trans (D.spec.diag t))
  unfold T at hl hU hV
  constructor
  · linarith only [hsq,hV,hl]
  linarith only [hsq,hU,hl,sq_nonneg (W.A t t),mul_nonneg (W.ha t u) (W.ha u t),
    mul_nonneg (W.ha t v) (W.ha v t)]

lemma positive : 0 < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh := D.cube
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hl
  have hg := D.bound D.top _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left (W.triSquare u v t D.huv D.hut D.hvt) hp]

lemma step {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (i : Fin 6) :
    -W.s*W.col8 (m+1) i ≤ W.A i u*W.col8 (m+1) u+(W.A i v*W.col8 (m+1) v+W.A i t*W.col8 (m+1) t) ∧
    W.A i u*W.col8 (m+1) u+(W.A i v*W.col8 (m+1) v+W.A i t*W.col8 (m+1) t) ≤ W.col8 (m+2) i := by
  rw [← sum_pair (f:=fun j => W.A i j*W.col8 (m+1) j) D.hvt,
    ← sum_insert (f:=fun j => W.A i j*W.col8 (m+1) j) (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _))]
  have hsum (k : ℕ) (hk : m ≤ k) (hk' : k ≤ m+1) :
      (∑ j ∈ ({u,v,t} : Finset (Fin 6)), W.A i j*W.col8 k j) ≤ W.col8 (k+1) i := by
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
      mul_nonneg (W.ha _ _) (le_of_not_gt fun hneg => hj ?_)
    exact hearly _ hk hk' (W.inN.mpr hneg)
  refine ⟨?_,hsum (m+1) (by omega) le_rfl⟩
  refine le_trans (mul_le_mul_of_nonpos_left (hsum m le_rfl (by omega)) (neg_nonpos.mpr W.hs.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp : -W.s*W.col8 m j ≤ W.col8 (m+1) j := by
    unfold col8
    linarith only [lev_pair W.hd W.hs (m+1) j W.j,powers_nn W.ha (m+1) j W.j]
  linarith only [mul_le_mul_of_nonneg_left hp (W.ha i j)]

set_option maxHeartbeats 800000 in
lemma rise {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hn : t ∈ W.N (m+1)) (he : W.N (m+2) ⊆ ({u,v,t} : Finset (Fin 6))) :
    W.s*R*(-W.col8 (m+1) t) < W.col8 (m+3) t := by
  have hc : R ≤ W.A u u+W.A v v+W.A t t-ρ := by
    linarith only [D.spec.small,D.mass,D.spec.pos]
  have h3 : (∑ i ∈ ({u,v,t} : Finset (Fin 6)), W.A t i * W.col8 (m+2) i) ≤ W.col8 (m+3) t := by
    unfold col8
    conv_rhs => rw [lev_next W.hd,Matrix.mul_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ hi => mul_nonneg (W.ha _ _) (le_of_not_gt fun h => hi (he (W.inN.mpr h))))
  rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt,← add_assoc] at h3
  refine lt_of_lt_of_le (shiftCofactor (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v) (V:=-W.col8 (m+1) t)
    D.spec.pos.le (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
    (W.ha t t) W.hs ((W.ha _ _).trans (D.spec.diag t)) (neg_pos.mpr (W.inN.mp hn))
    (f:=W.A u t) (k:=W.A v t) D.positive D.coeff.1 hc D.coeff.2 ?_ ?_ ?_) h3
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly u
  · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly v
  simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using D.step hearly t

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma shiftRise {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+2 → W.N k ⊆ Uᶜ)
    {t : Fin 6} (hn : t ∈ W.N (m+1)) :
    W.s*(∑ i ∈ (univ.erase z).erase x, W.l i)*(-W.col8 (m+1) t) < W.col8 (m+3) t := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have ht' := hearly (m+1) (by omega) (by omega) hn
  have hh : (Uᶜ.erase t).card = 2 := by
    rw [card_erase_of_mem ht',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hut : u ≠ t := (mem_erase.mp (show u ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have hvt : v ≠ t := (mem_erase.mp (show v ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have heq : Uᶜ = ({u,v,t} : Finset (Fin 6)) := by
    calc
      _ = insert t (Uᶜ.erase t) := (insert_erase ht').symm
      _ = _ := by rw [hpair]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have D : W.ShiftBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.shiftSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      intro i hi
      exact (W.cutRowBound hz hx hx' hs (he i (by simpa using hi))).1.le.trans hs
    rw [← heq,compl_compl]
    exact hcube
  refine D.rise ?_ hn ?_
  · rw [← heq]
    exact fun k hk hk' => hearly k hk (by omega)
  rw [← heq]
  exact hearly _ (by omega) le_rfl

lemma shiftSquareReturn {R ρ : ℝ} (h : W.Spectral R ρ)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4)
    (hg : ∀ i ∈ W.N k, W.s*R*(-W.col8 k i) < W.col8 (k+2) i)
    (hret : W.N (k+2) ⊆ W.N (k+2+2)) : False := by
  have hp := h.pos
  let Y := fun i => (W.A^k) i W.j
  let g := fun i => -W.col8 (k+2) i/Y i
  obtain ⟨r,h4,hm⟩ := exists_max_image (W.N (k+2)) g ⟨W.v (k+2),W.v_in (k+2) (by omega)⟩
  let M := g r
  have hY (i) (hi : i ∈ W.N (k+2)) : 0 < Y i ∧ (W.A^(k+2)) i W.j ≤ W.s*(R/6)*Y i := by
    simpa [Y] using W.shortEntry h (L:=2) (p:=k+2) le_rfl (by omega) hi (hret hi)
  have hM : 0 < M := div_pos (neg_pos.mpr (W.inN.mp h4)) (hY r h4).1
  have hMr : M*Y r = -W.col8 (k+2) r := div_mul_cancel₀ _ (hY r h4).1.ne'
  let d := W.s*(R/6)
  have hs := W.hs
  have hd : 0 ≤ d := by unfold d; positivity
  have non (i) : d*(-W.col8 k i) ≤ W.col8 (k+2) i+M*Y i := by
    have hMY : 0 ≤ M*Y i := mul_nonneg hM.le (powers_nn W.ha _ _ _)
    by_cases hi : i ∈ W.N k
    · have hn : 0 < -W.col8 k i := neg_pos.mpr (W.inN.mp hi)
      have hd' : d ≤ W.s*R := by unfold d; linarith only [mul_pos hs hp]
      exact (mul_le_mul_of_nonneg_right hd' hn.le).trans ((hg i hi).le.trans (le_add_of_nonneg_right hMY))
    have hn : 0 ≤ W.col8 k i := le_of_not_gt fun hneg => hi (W.inN.mpr hneg)
    refine (mul_nonpos_of_nonneg_of_nonpos hd (neg_nonpos.mpr hn)).trans ?_
    by_cases hj : i ∈ W.N (k+2)
    · have hh : -W.col8 (k+2) i ≤ M*Y i := (div_le_iff₀ (hY i hj).1).mp (hm i hj)
      linarith only [hh]
    exact add_nonneg (le_of_not_gt fun hneg => hj (W.inN.mpr hneg)) hMY
  have hh : (∑ i, (W.A^2) r i*(d*(-W.col8 k i))) ≤
      ∑ i, (W.A^2) r i*(W.col8 (k+2) i+M*Y i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (non i) (powers_nn W.ha _ _ _)
  have he : ∑ i, (W.A^2) r i*Y i = (W.A^(k+2)) r W.j := by
    unfold Y
    rw [← Matrix.mul_apply,← pow_add,show 2+k=k+2 by omega]
  simp only [mul_add,mul_left_comm ((W.A^2) r _) d,mul_left_comm ((W.A^2) r _) M,
    sum_add_distrib,← mul_sum,mul_neg,sum_neg_distrib,W.mixSum,he] at hh
  have hneg : W.col8 (k+2+2) r < 0 := W.inN.mp (hret h4)
  have hb : M*(W.A^(k+2)) r W.j ≤ M*(d*Y r) := mul_le_mul_of_nonneg_left (hY r h4).2 hM.le
  change -(d*W.col8 (k+2) r) ≤ W.col8 (k+2+2) r+M*(W.A^(k+2)) r W.j at hh
  linarith only [hh,hneg,hb,congrArg (fun z => d*z) hMr]

def shiftDouble (i : Fin 6) : Prop := ∃ p q, 3 ≤ p ∧ p < q ∧ i ∈ W.N p ∧ i ∈ W.N q

lemma shiftCubes {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i) {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i) :
    (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4 := by
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have h := (W.duoAt hz hx hx').1
  have h1 : (W.A^3) y y ≤ R^3/8 := (W.cutRowBound hz hx hx' hs (he y hy)).2
  have h2 : (∑ i ∈ U.erase y, (W.A^3) i i) ≤ ∑ _i ∈ U.erase y, R^3/16 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨p,q,hp,hq,hi1,hi2⟩ := hd i (mem_erase.mp hi).2 (mem_erase.mp hi).1
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hR⟩ := h.quart
    have hh := cube_cost W.ha W.hd W.hl W.hs i W.j hp hq (W.inN.mp hi1) (W.inN.mp hi2)
      a b c d hab hac had hbc hbd hcd
    change R = _ at hR
    rw [← hR] at hh
    linarith only [hh]
  rw [sum_const,card_erase_of_mem hy,hc,nsmul_eq_mul] at h2
  norm_num at h2
  rw [← add_sum_erase U _ hy]
  change _ ≤ R^3/4
  linarith only [h1,h2]

lemma shiftEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i) {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+2 → W.N k ⊆ Uᶜ) :
    Disjoint (W.N (m+1)) (W.N (m+3)) ∧
    (m ≤ 3 → ¬W.N (m+3) ⊆ W.N (m+5)) := by
  have h := (W.duoAt hz hx hx').1
  have hcub := W.shiftCubes hz hx hx' hs hc he hy hd
  constructor
  · rw [disjoint_left]
    intro i hi hi'
    have hh := W.shiftRise hz hx hx' hs hc he hcub hearly hi
    have hn : 0 < -W.col8 (m+1) i := neg_pos.mpr (W.inN.mp hi)
    exact (W.inN.mp hi').not_ge (le_trans (mul_nonneg (mul_nonneg W.hs.le h.pos.le) hn.le) hh.le)
  intro hm hret
  exact W.shiftSquareReturn h (k:=m+1) (by omega) (by omega)
    (fun i hi => W.shiftRise hz hx hx' hs hc he hcub hearly hi) hret

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight

set_option maxHeartbeats 1000000 in
lemma shiftKeepCoef {a p f w c k g l b s H J V X Y Z ρ R E : ℝ}
    (hR : 0 ≤ R) (ha : a ≤ ρ) (hc : c ≤ ρ) (hp : 0 ≤ p) (hw : 0 ≤ w) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hs : 0 < s) (hρ : 0 ≤ ρ) (hV : 0 < V)
    (hd : (ρ+s)*E < a*(c*b-k*l)-p*(w*b-k*g)+f*(w*l-c*g))
    (he : ρ*R ≤ a*c-p*w+b*(a+c)-g*f-l*k)
    (ht : R ≤ a+c+b-ρ)
    (hm : 0 ≤ a*c-p*w+b*ρ)
    (hu : -s*H ≤ a*H+p*J-f*V ∧ a*H+p*J-f*V ≤ X)
    (hv : -s*J ≤ w*H+c*J-k*V ∧ w*H+c*J-k*V ≤ Y)
    (hz : s*V ≤ g*H+l*J-b*V ∧ g*H+l*J-b*V ≤ Z) :
    s*R*V+E*V < g*X+l*Y+b*Z := by
  have h1 := add_nonneg (mul_nonneg (sub_nonneg.mpr hc) hg) (mul_nonneg hl hw)
  have h2 := add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hl) (mul_nonneg hg hp)
  have h3 := add_nonneg hm (mul_nonneg hs.le (hR.trans ht))
  have h4 := add_pos_of_nonneg_of_pos hρ hs
  refine lt_of_mul_lt_mul_left ?_ h4.le
  linarith only [mul_lt_mul_of_pos_right hd hV,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le) hV.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg s)) hV.le,
    mul_le_mul_of_nonneg_left hu.1 h1,mul_le_mul_of_nonneg_left hv.1 h2,
    mul_le_mul_of_nonneg_left hz.1 h3,
    mul_le_mul_of_nonneg_left hu.2 (mul_nonneg h4.le hg),
    mul_le_mul_of_nonneg_left hv.2 (mul_nonneg h4.le hl),
    mul_le_mul_of_nonneg_left hz.2 (mul_nonneg h4.le hb)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
namespace ShiftBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} (D : W.ShiftBlock R ρ u v t)
include D

lemma keepSquare :
    W.A u u^2 + W.A v v^2 + W.A t t^2 +
      2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u) +
      2*(∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t) ≤ (W.A^2).trace := by
  let B : Finset (Fin 6) := {u,v,t}
  let f := fun (i j : Fin 6) => W.A i j*W.A j i
  have hx (i j) : 0 ≤ f i j := mul_nonneg (W.ha _ _) (W.ha _ _)
  have ht : t ∈ B := by simp [B]
  have hi : ∑ r ∈ Bᶜ, f t r ≤ ∑ i ∈ B, ∑ r ∈ Bᶜ, f i r :=
    single_le_sum (f:=fun i => ∑ r ∈ Bᶜ, f i r) (fun _ _ => sum_nonneg fun _ _ => hx _ _) ht
  have ho : ∑ r ∈ Bᶜ, f t r ≤ ∑ r ∈ Bᶜ, ∑ j, f r j := by
    refine sum_le_sum fun r _ => ?_
    rw [show f t r = f r t from mul_comm _ _]
    exact single_le_sum (f:=f r) (fun _ _ => hx _ _) (mem_univ _)
  have htr : (W.A^2).trace =
      (∑ i ∈ B, ∑ j ∈ B, f i j) + (∑ i ∈ B, ∑ j ∈ Bᶜ, f i j) + ∑ i ∈ Bᶜ, ∑ j, f i j := by
    rw [← sum_add_distrib]
    simp_rw [sum_add_sum_compl]
    simp [f,sq,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [htr]
  have hm := add_le_add (add_le_add (le_refl (∑ i ∈ B, ∑ j ∈ B, f i j)) hi) ho
  refine le_trans (le_of_eq ?_) hm
  simp [B,f,D.huv,D.hut,D.hvt]
  ring

lemma keepDet :
    (ρ+W.s)*(∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t) < W.detOut u v t := by
  let B : Finset (Fin 6) := {u,v,t}
  have hh := D.cube
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hl
  have hg := D.bound D.top _ D.mass
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hx : 0 ≤ W.A u u+W.A v v+W.A t t-(ρ+W.s) := by
    linarith only [D.mass,D.hs,D.spec.pos,D.spec.small]
  have he : 0 ≤ ∑ r ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A t r*W.A r t :=
    sum_nonneg fun r _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left D.keepSquare hp,mul_nonneg hx he]

set_option maxHeartbeats 800000 in
lemma keepRise {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ ({u,v,t} : Finset (Fin 6)))
    (hsing : W.N (m+1) = {t}) :
    W.s*R*(-W.col8 (m+1) t) < W.col8 (m+3) t := by
  have hn : t ∈ W.N (m+1) := by rw [hsing]; simp
  have hc : R ≤ W.A u u+W.A v v+W.A t t-ρ := by
    linarith only [D.spec.small,D.mass,D.spec.pos]
  let B := ({u,v,t} : Finset (Fin 6))
  let E := ∑ r ∈ Bᶜ, W.A t r*W.A r t
  let V := -W.col8 (m+1) t
  have hcore : W.s*R*V+E*V < W.A t u*W.col8 (m+2) u+W.A t v*W.col8 (m+2) v+
      W.A t t*W.col8 (m+2) t := by
    unfold V
    refine shiftKeepCoef (H:=W.col8 (m+1) u) (J:=W.col8 (m+1) v)
      D.spec.pos.le (D.spec.diag u) (D.spec.diag v) (W.ha u v) (W.ha v u) (W.ha t u) (W.ha t v)
      (W.ha t t) W.hs ((W.ha _ _).trans (D.spec.diag t)) (neg_pos.mpr (W.inN.mp hn))
      (f:=W.A u t) (k:=W.A v t) D.keepDet D.coeff.1 hc D.coeff.2 ?_ ?_ ?_
    · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly u
    · simpa only [mul_neg,sub_neg_eq_add,add_assoc] using D.step hearly v
    simpa only [mul_neg,neg_mul,sub_neg_eq_add,add_assoc] using D.step hearly t
  have hout : -(E*V) ≤ ∑ r ∈ Bᶜ, W.A t r*W.col8 (m+2) r := by
    unfold E V
    rw [mul_neg,neg_neg,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (W.chainSingle hsing i) (W.ha _ _)
  have hh : (∑ r ∈ B, W.A t r*W.col8 (m+2) r)+(∑ r ∈ Bᶜ, W.A t r*W.col8 (m+2) r) =
      W.col8 (m+3) t := by
    rw [sum_add_sum_compl]
    unfold col8
    conv_rhs => rw [lev_next W.hd, Matrix.mul_apply]
  have he : (∑ r ∈ B, W.A t r*W.col8 (m+2) r) =
      W.A t u*W.col8 (m+2) u+(W.A t v*W.col8 (m+2) v+W.A t t*W.col8 (m+2) t) := by
    unfold B
    rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset _)),sum_pair D.hvt]
  rw [he] at hh
  change W.s*R*V < _
  linarith only [hcore,hout,hh]

end ShiftBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma shiftKeepRise {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i)
    (hcube : (∑ i ∈ U, (W.A^3) i i) ≤ (∑ i ∈ (univ.erase z).erase x, W.l i)^3/4)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {t : Fin 6} (hn : W.N (m+1) = {t}) :
    W.s*(∑ i ∈ (univ.erase z).erase x, W.l i)*(-W.col8 (m+1) t) < W.col8 (m+3) t := by
  obtain ⟨h,-,hj,-⟩ := W.duoAt hz hx hx'
  let R := ∑ i ∈ (univ.erase z).erase x, W.l i
  have hr : 0 < R := h.pos
  have ht' := hearly (m+1) (by omega) le_rfl (show t ∈ W.N (m+1) by rw [hn]; simp)
  have hh : (Uᶜ.erase t).card = 2 := by
    rw [card_erase_of_mem ht',card_compl,hc]
    decide
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp hh
  have hut : u ≠ t := (mem_erase.mp (show u ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have hvt : v ≠ t := (mem_erase.mp (show v ∈ Uᶜ.erase t by rw [hpair]; simp)).1
  have heq : Uᶜ = ({u,v,t} : Finset (Fin 6)) := by
    calc
      _ = insert t (Uᶜ.erase t) := (insert_erase ht').symm
      _ = _ := by rw [hpair]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have D : W.ShiftBlock R (W.l z) u v t := by
    refine ⟨h,hj,fun hr _ hT => W.shiftSpectral hx (hz x) hx' rfl hr h.pos hT,
      ?_,huv,hut,hvt,?_,?_⟩
    · change W.s ≤ 6/100*R at hs
      linarith only [hs,hr]
    · rw [← heq]
      intro i hi
      exact (W.cutRowBound hz hx hx' hs (he i (by simpa using hi))).1.le.trans hs
    rw [← heq,compl_compl]
    exact hcube
  refine D.keepRise ?_ hn
  rw [← heq]
  exact hearly

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

set_option maxHeartbeats 800000 in
lemma shiftEither (h : W.Spectral R ρ) {t : Fin 6}
    {k : ℕ} (h2 : W.N k = {t}) {J : ℕ} (hj : J = 1 ∨ J = 2)
    (hp' : 2 < k+J) (hm' : k+J ≤ 6)
    (hgain : W.s*(R/6)*(-W.col8 k t) ≤ W.col8 (k+2) t)
    (hret : W.N (k+J) ⊆ W.N (k+J+2)) : False := by
  let p := k+J
  have hp : 2 < p := by unfold p; omega
  have hm : p ≤ 8 := by unfold p; omega
  have hne : (W.N p).Nonempty := ⟨_,W.v_in p hm⟩
  let Y := fun i => (W.A^(p-2)) i W.j
  have hb (i) (hi : i ∈ W.N p) : 0 < Y i ∧ (W.A^p) i W.j ≤ W.s*(R/6)*Y i := by
    simpa only [Nat.sub_self,pow_zero,mul_one] using W.shortEntry h (L:=2) le_rfl hp hi (hret hi)
  obtain ⟨r,hr,hmax⟩ := exists_max_image (W.N p) (fun i => -W.col8 p i/Y i) hne
  let M := -W.col8 p r/Y r
  have hM : 0 < M := div_pos (neg_pos.mpr (W.inN.mp hr)) (hb r hr).1
  have heq : M*Y r = -W.col8 p r := div_mul_cancel₀ _ (hb r hr).1.ne'
  have hpos (i) : 0 ≤ W.col8 p i+M*Y i := by
    by_cases hi : i ∈ W.N p
    · have hd : -W.col8 p i/Y i ≤ M := hmax i hi
      linarith only [(div_le_iff₀ (hb i hi).1).mp hd]
    exact add_nonneg (le_of_not_gt fun hn => hi (W.inN.mpr hn))
      (mul_nonneg hM.le (powers_nn W.ha _ _ _))
  have h4 (i) : 0 ≤ W.col8 (k+2) i+M*(W.A^k) i W.j := by
    have hn : 0 ≤ ∑ j, (W.A^(k+2-p)) i j*(W.col8 p j+M*Y j) := sum_nonneg
      fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (hpos j)
    unfold Y at hn
    simp_rw [mul_add,mul_left_comm ((W.A^(k+2-p)) i _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show p+(k+2-p)=k+2 by unfold p; omega,
      show k+2-p+(p-2)=k by unfold p; omega] at hn
    exact hn
  have hl : (W.A^J) r t*W.col8 k t ≤ W.col8 p r := by
    have hh : (∑ j ∈ ({t} : Finset (Fin 6)), (W.A^J) r j*W.col8 k j) ≤ W.col8 p r := by
      rw [show W.col8 p r = _ from (W.mixSum k J r).symm]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hneg => hj ?_)
      rw [← h2]
      exact W.inN.mpr hneg
    simpa only [sum_singleton] using hh
  let F := fun i => (W.A^J) r i*(W.col8 (k+2) i+M*(W.A^k) i W.j)
  have hsum : F t ≤ ∑ i, F i := single_le_sum (f:=F)
    (fun i _ => mul_nonneg (powers_nn W.ha _ _ _) (h4 i)) (mem_univ t)
  have he : ∑ i, F i = W.col8 (p+2) r+M*(W.A^p) r W.j := by
    unfold F
    simp_rw [mul_add,mul_left_comm ((W.A^J) r _) M,sum_add_distrib,← mul_sum,
      W.mixSum,← Matrix.mul_apply,← pow_add,show k+2+J=p+2 by unfold p; omega,
      show J+k=p by unfold p; omega]
  rw [he] at hsum
  have hneg : W.col8 (p+2) r < 0 := W.inN.mp (hret hr)
  have hs := W.hs
  have hR := h.pos
  have hz : 0 ≤ W.s*(R/6) := by positivity
  unfold F at hsum
  linarith only [hsum,hneg,mul_le_mul_of_nonneg_left (hb r hr).2 hM.le,
    congrArg (fun x => W.s*(R/6)*x) heq,mul_le_mul_of_nonneg_left hl hz,
    mul_le_mul_of_nonneg_left hgain (powers_nn W.ha J r t),
    mul_nonneg (powers_nn W.ha J r t) (mul_nonneg hM.le (powers_nn W.ha k t W.j))]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma shiftKeepEnd {z x : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hx : x ∈ univ.erase z)
    (hx' : ∀ i ∈ univ.erase z, W.l i ≤ W.l x)
    (hs : W.s ≤ 6/100*(∑ i ∈ (univ.erase z).erase x, W.l i))
    {U : Finset (Fin 6)} (hc : U.card = 3)
    (he : ∀ i ∈ U, W.cutRow i) {y : Fin 6} (hy : y ∈ U)
    (hd : ∀ i ∈ U, i ≠ y → W.shiftDouble i)
    {m : ℕ} (hearly : ∀ k, m ≤ k → k ≤ m+1 → W.N k ⊆ Uᶜ)
    {t : Fin 6} (hn : W.N (m+1) = {t}) :
    t ∉ W.N (m+3) ∧ ∀ J : ℕ, (J = 1 ∨ J = 2) → 2 < m+1+J → m+1+J ≤ 6 →
      ¬ W.N (m+1+J) ⊆ W.N (m+1+J+2) := by
  have h := (W.duoAt hz hx hx').1
  have hcub := W.shiftCubes hz hx hx' hs hc he hy hd
  have hg := W.shiftKeepRise hz hx hx' hs hc he hcub hearly hn
  have ht : 0 < -W.col8 (m+1) t := neg_pos.mpr (W.inN.mp (show t ∈ W.N (m+1) by rw [hn]; simp))
  constructor
  · exact fun hi => (W.inN.mp hi).not_ge ((mul_pos (mul_pos W.hs h.pos) ht).trans hg).le
  intro J hJ hp hm hret
  refine W.shiftEither h hn hJ hp hm (le_trans (mul_le_mul_of_nonneg_right ?_ ht.le) hg.le) hret
  exact mul_le_mul_of_nonneg_left (by linarith only [h.pos]) W.hs.le

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma thirdScalar {R r x m T : ℝ} (hr : 92/100*R ≤ r) (hR : 0 < R) (hx0 : R ≤ 4*x)
    (hxr : x ≤ r) (hm : m = min x R) (ht : r+x+82/100*R ≤ T) :
    156/100*R^3+r*R^2 < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
  have hx : 0 ≤ x := by linarith only [hx0,hR]
  let L := r+x+82/100*R
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have hm' : m ≤ x := hm.le.trans (min_le_left _ _)
  have he : r^2+x^2+m*R ≤ L^2 := by
    unfold L
    linarith only [mul_nonneg hp.le hx,mul_nonneg hx hR.le,mul_pos hp hR,
      mul_le_mul_of_nonneg_right hm' hR.le,sq_nonneg R]
  have hlow : 156/100*R^3+r*R^2 < L^3 - 3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hx0)) hR.le,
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
lemma thirdSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 92/100*R ≤ W.l z) (hR : 0 < R)
    (ht : 1-18/100*R ≤ T) :
    156/100*R^3+W.l z*R^2 < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace := by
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
  have hx0 : R ≤ 4*W.l u := by
    have h := sum_le_sum (s:=B) (f:=W.l) (g:=fun _ => W.l u)
      (fun i hi => hx i (mem_erase.mp hi).2)
    have hc : B.card = 4 := by
      unfold B
      rw [card_erase_of_mem hu,card_erase_of_mem (mem_univ z)]
      decide
    rw [sum_const,hc,nsmul_eq_mul] at h
    change ∑ i ∈ (univ.erase z).erase u, W.l i ≤ _ at h
    rw [he] at h
    norm_num at h
    exact h
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [W.powerTrace,W.powerTrace,hsum,hsum (fun i => W.l i^3)]
  linarith only [hs,thirdScalar hr hR hx0 hz (show m = min (W.l u) R from rfl) ht']

end NLA.Statements.MF15.Eight
