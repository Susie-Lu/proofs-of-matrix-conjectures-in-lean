import MF15Proof.FirstReturn

/-! Control a triple with small diagonal sum and two returning rows.
Track a singleton return through preceding layers. -/

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure WideFrame8 (W : Eight) (B : Finset (Fin 6)) (z y : Fin 6) (R : ℝ) : Prop where
  card : B.card = 3
  mass : (∑ i ∈ B, W.A i i) ≤ 0.31*R
  twice : ∀ i ∈ B, W.TwiceFrom8 i
  hz : ∀ i, W.l i ≤ W.l z
  hy : y ∈ univ.erase z
  hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y
  hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i

namespace WideFrame8
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.WideFrame8 B z y R)
noncomputable def c (_ : W.WideFrame8 B z y R) := R-∑ i ∈ B,W.A i i
noncomputable def γ (D : W.WideFrame8 B z y R) := W.l y+D.c
include D

lemma spec : W.Spectral R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').1

lemma norm : W.l z+W.l y+R=1 := by
  linarith only [D.hR,add_sum_erase univ W.l (mem_univ z), W.norm,add_sum_erase _ W.l D.hy]
lemma secondRoot : R/4 ≤ W.l y := by linarith only [D.spec.small,D.norm]
lemma light : 0.69*R ≤ D.c := by unfold c; linarith only [D.mass]
lemma large : 0.94*R ≤ D.γ := by unfold γ; linarith only [D.light,D.secondRoot]
lemma pos : 0 < D.γ := by linarith only [D.large,D.spec.pos]

lemma early {m : ℕ} (hm : m < 3) : W.N m ⊆ Bᶜ := by
  intro i hi
  refine mem_compl.mpr fun hb => ?_
  obtain ⟨k,l,hk,hkl,_,hn,ht⟩ := D.twice i hb
  have := twiceOnly8 hkl hn ht hi
  omega

lemma complete {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ B) (hu : u ∉ B) :
    ∃ a, w ≠ a ∧ u ≠ a ∧ (B)ᶜ = {w,u,a} := by
  have hc : (B)ᶜ.card=3 := by rw [card_compl,D.card];decide
  have h : ¬ (B)ᶜ ⊆ {w,u} := by
    intro h
    have h' := card_le_card h
    rw [hc,card_pair hwu] at h'
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h
  simp only [mem_insert,mem_singleton,not_or] at ha'
  change a ≠ w ∧ a ≠ u at ha'
  refine ⟨a,ha'.1.symm,ha'.2.symm,?_⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hw)
    (insert_subset (mem_compl.mpr hu) (singleton_subset_iff.mpr ha))) ?_
  simp [hc,hwu,ha'.1.symm,ha'.2.symm]

lemma trace {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) :
    W.A w w+W.A u u+W.A a a = W.l z+D.γ := by
  have h := sum_add_sum_compl (B) (fun i => W.A i i)
  rw [hq,W.tr,sum_insert (show w ∉ ({u,a} : Finset _) by simp [hwu,hwa]),sum_pair hua] at h
  unfold γ c
  linarith only [h,D.norm]

lemma pair {w u : Fin 6} (hwu : w ≠ u) (hw : w ∉ B) (hu : u ∉ B) :
    D.γ ≤ W.A w w+W.A u u := by
  obtain ⟨a,hwa,hua,hq⟩ := D.complete hwu hw hu
  linarith only [D.trace hwu hwa hua hq,D.spec.diag a]

lemma coeff {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) :
    let E := W.blockE8 w u a
    let F := W.detOut w u a
    W.l z*D.γ ≤ E ∧ W.l z*R^2/15 < F ∧ F < (D.c+0.1*R)*E ∧
      R^3/16 < D.γ*E-F := by
  refine W.wideDet8 hwu hwa hua D.hz D.hy D.hy' D.hR D.light ?_ ?_
  · rw [D.trace hwu hwa hua hq,γ,add_assoc]
  intro i hi
  exact D.twice i (by rwa [← hq,compl_compl] at hi)

lemma support {w u a : Fin 6} (hq : (B)ᶜ = {w,u,a}) (m : ℕ) (hm : m ≤ 2) :
    W.N m ⊆ {w,u,a} := hq ▸ D.early (by omega : m < 3)
end WideFrame8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.WideFrame8
open Finset Matrix
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.WideFrame8 B z y R)
include D
lemma gain {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) (hw : w ∈ W.N 1) :
    0 < W.col8 3 w ∧ (D.γ ≤ W.A w w → D.γ*(W.s*(-W.col8 1 w)) ≤ W.col8 3 w) := by
  obtain ⟨he,hf,_,_⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  obtain ⟨h1,h2⟩ := W.satGain8 hwu hwa hua hr D.pos (D.trace hwu hwa hua hq) he
    (lt_trans (by positivity) hf) (W.col8 1) W.hs (W.inN.mp hw)
    (W.blockPos8 (D.support hq 0 (by decide)))
  have h3 := W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl) w
  exact ⟨h1.trans_le h3,fun hh => (h2 hh).trans h3⟩

lemma noOne {w : Fin 6} (hw : w ∈ W.N 1) : w ∉ W.N 3 := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hw (e.symm ▸ hu)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he (mem_compl.mp (D.early (by decide : 1 < 3) hw))
    (mem_compl.mp (D.early (by decide : 2 < 3) hu))
  exact fun hn => (W.inN.mp hn).not_ge (D.gain he hwa hua hq hw).1.le

lemma outside {w : Fin 6} (hw : w ∈ W.N 3) (hb : w ∉ B) :
    W.A w w < W.s*(D.c+0.1*R)/(W.s+(D.c+0.1*R)) ∧
      -W.col8 3 w ≤ (W.s*(D.c+0.1*R)/(W.s+(D.c+0.1*R))-W.A w w)*((W.A^2) w W.j) := by
  have hu := W.v_in 2 (by decide)
  have he : w ≠ W.v 2 := fun e => W.near hu (e ▸ hw)
  obtain ⟨a,hwa,hua,hq⟩ := D.complete he hb (mem_compl.mp (D.early (by decide : 2 < 3) hu))
  obtain ⟨hE,hF,hh,_⟩ := D.coeff he hwa hua hq
  have hr := W.hl z
  have hR := D.spec.pos
  exact W.satOutside8 he hwa hua (by linarith only [D.light,hR])
    ((mul_pos hr D.pos).trans_le hE) (lt_trans (by positivity) hF) hh (D.support hq) hw
end NLA.Statements.MF15.Eight.WideFrame8

namespace NLA.Statements.MF15.Eight.WideFrame8
open Finset Matrix
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.WideFrame8 B z y R)
include D

lemma cube {i : Fin 6} (hi : i ∈ B) : (W.A^3) i i ≤ R^3/16 := by
  obtain ⟨k,j,hk,hj,_,hn,hm⟩ := D.twice i hi
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hh⟩ := D.spec.quart
  have hs := (chargedCube W.ha W.hd W.hl W.hs i W.j hk hj (W.inN.mp hn)
    (W.inN.mp hm) a b c d hab hac had hbc hbd hcd).1
  rw [← hh] at hs
  linarith only [hs,mul_nonneg (sq_nonneg R) (W.ha i i)]

lemma keep {w u a : Fin 6} (hwu : w ≠ u) (hwa : w ≠ a) (hua : u ≠ a)
    (hq : (B)ᶜ = {w,u,a}) {i : Fin 6} (hib : i ∈ B)
    (h3 : W.N 3 ⊆ insert i {w,u,a}) (h1 : W.N 1 = {w}) (hb : W.A w w ≤ W.s) :
    0 ≤ W.col8 4 w := by
  let Q : Finset _ := {w,u,a}
  let C := W.blockAct8 Q
  let V := -W.col8 1 w
  have hx : 0 < V := neg_pos.mpr (W.inN.mp (by simp [h1]))
  obtain ⟨he,hf,_,hm⟩ := D.coeff hwu hwa hua hq
  have hr := W.hl z
  have hr' := D.spec.pos
  have hρ : 0.94*R ≤ 2*W.l z := by
    linarith only [D.trace hwu hwa hua hq,D.spec.diag w,D.spec.diag u,D.spec.diag a,D.large,hr']
  have hg : R^3/16*V ≤ C (C (C (W.col8 1))) w :=
    W.wideFourth8 hwu hwa hua hr' hρ (by linarith only [D.large,hr']) (D.trace hwu hwa hua hq)
      (D.spec.diag u) (D.spec.diag a) ((mul_pos hr D.pos).trans_le he) hf.le hm.le
      (W.col8 1) W.hs hb (W.blockPos8 (D.support hq 0 (by decide)))
  have hl : R^3/16*V ≤ C (W.col8 3) w :=
    hg.trans (W.satMono8 (W.satThird8 (D.support hq 1 (by decide)) (D.support hq 2 le_rfl)) w)
  have hcost : W.A w i*(-W.col8 3 i) ≤ R^3/16*V := by
    have hp : (W.A^2) i w*W.A w i ≤ (W.A^3) i i := by
      rw [pow_succ,Matrix.mul_apply]
      exact single_le_sum (f:=fun j => (W.A^2) i j*W.A j i)
        (fun j _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ _)
    have hu : -W.col8 3 i ≤ (W.A^2) i w*V := W.freshOne (k:=2) h1 i
    have hh : (W.A^2) i w*W.A w i ≤ R^3/16 := hp.trans (D.cube hib)
    linarith only [mul_le_mul_of_nonneg_left hu (W.ha w i),mul_le_mul_of_nonneg_right hh hx.le]
  have hi : i ∉ Q := by unfold Q; rw [← hq,notMem_compl]; exact hib
  have hh := W.blockStep8 h3 w
  unfold blockAct8 at hh
  rw [sum_insert hi] at hh
  change W.A w i*W.col8 3 i+C (W.col8 3) w ≤ W.col8 4 w at hh
  linarith only [hh,hl,hcost]

lemma start (hb : W.v 3 ∉ B) :
    W.N 1 = {W.v 1} ∧ W.N 2 = {W.v 2} ∧ Bᶜ = {W.v 1,W.v 2,W.v 3} := by
  have h1 := W.v_in 1 (by decide)
  have h2 := W.v_in 2 (by decide)
  have h3 := W.v_in 3 (by decide)
  have h12 := (W.different 1 (by decide)).symm
  have h13 : W.v 1 ≠ W.v 3 := fun e => D.noOne h1 (e.symm ▸ h3)
  have h23 := (W.different 2 (by decide)).symm
  have hc : Bᶜ = {W.v 1,W.v 2,W.v 3} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (D.early (by decide) h1)
      (insert_subset (D.early (by decide) h2) (singleton_subset_iff.mpr (mem_compl.mpr hb)))) ?_
    rw [card_compl,D.card]
    simp [h12,h13,h23]
  refine ⟨?_,?_,hc⟩
  · ext r
    rw [mem_singleton]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ h1⟩
    have h := D.early (by decide) hr
    rw [hc,mem_insert,mem_insert,mem_singleton] at h
    exact h.resolve_right (fun h => h.elim (fun e => W.near hr (e.symm ▸ h2))
      (fun e => D.noOne hr (e.symm ▸ h3)))
  ext r
  rw [mem_singleton]
  refine ⟨fun hr => ?_,fun e => e.symm ▸ h2⟩
  have h := D.early (by decide) hr
  rw [hc,mem_insert,mem_insert,mem_singleton] at h
  exact (h.resolve_left (fun e => W.near h1 (e ▸ hr))).resolve_right (fun e => W.near hr (e.symm ▸ h3))

lemma noFourth (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1) : W.v 1 ∉ W.N 4 := by
  intro h4
  obtain ⟨h1,h2,hq⟩ := D.start hb
  have he : W.v 1 ≠ W.v 3 := fun e => D.noOne (W.v_in 1 (by decide)) (e.symm ▸ W.v_in 3 (by decide))
  have hf := W.fresh_lt (m:=2) h4 (by simp [h2,(W.different 1 (by decide)).symm])
  obtain ⟨i,hib,hs⟩ : ∃ i ∈ B, W.N 3 ∩ B ⊆ {i} := by
    by_cases h : (W.N 3 ∩ B).Nonempty
    · obtain ⟨i,he⟩ := card_eq_one.mp (show (W.N 3 ∩ B).card=1 by have := card_pos.mpr h;omega)
      exact ⟨i,(mem_inter.mp (show i ∈ W.N 3 ∩ B by simp [he])).2,he.subset⟩
    obtain ⟨i,hi⟩ := card_pos.mp (by rw [D.card];decide : 0 < B.card)
    exact ⟨i,hi,fun x hx => (h ⟨x,hx⟩).elim⟩
  refine (W.inN.mp h4).not_ge (D.keep (W.different 1 (by decide)).symm he
    (W.different 2 (by decide)).symm hq hib ?_ h1 hf.le)
  intro x hx
  rw [← hq,mem_insert]
  by_cases h : x ∈ B
  · exact .inl (mem_singleton.mp (hs (mem_inter.mpr ⟨hx,h⟩)))
  exact .inr (mem_compl.mpr h)

lemma within (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1)
    (two : W.v 2 ∉ W.N 4) : W.N 4 ⊆ B := by
  intro i hi'
  by_contra hh
  have hm := mem_compl.mpr hh
  rw [(D.start hb).2.2,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact D.noFourth hb hi hi'
  · exact two hi'
  exact W.near (W.v_in 3 (by decide)) hi'
end NLA.Statements.MF15.Eight.WideFrame8

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma deepBand8 {R s a P : ℝ} (hr : 0 < R) (hs : 0 < s)
    (ha : 0.15*R ≤ a) (hh : (0.79*R)^2 ≤ (a-0.15*R)*(s+0.79*R))
    (hp : 0.5*R^2 ≤ P) (hg : 0.5*R^2+0.94*R*(s-1.1*R) ≤ P) :
    s*R/6 ≤ P ∧ R^3/16 ≤ P*a ∧ R^4/12 ≤ P*a^2 := by
  have h1 : s*R/6 ≤ P := by linarith only [hp,hg,sq_nonneg R]
  have h2 : R^3/16 ≤ P*a := by linarith only [mul_le_mul hp ha (by positivity) (by linarith only [hp,sq_nonneg R]),pow_pos hr 3]
  refine ⟨h1,h2,?_⟩
  have lim {t d : ℝ} (ht : s ≤ t*R) (hd : (0.79:ℝ)^2 ≥ (d-0.15)*(t+0.79)) :
      d*R ≤ a := by
    apply le_of_mul_le_mul_right _ (show 0 < t*R+0.79*R by linarith only [ht,hs,hr])
    linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add_left ht (0.79*R)) (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_right hd (sq_nonneg R)]
  have finish {d g : ℝ} (hd : d*R ≤ a) (h0 : 0 ≤ d) (hg : g*R^2 ≤ P)
      (hc : (1:ℝ)/12 ≤ g*d^2) : R^4/12 ≤ P*a^2 := by
    linarith only [mul_le_mul hg (pow_le_pow_left₀ (by positivity) hd 2)
      (sq_nonneg _) (by linarith only [hp,sq_nonneg R]),
      mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le 4)]
  rcases le_total s (1.5*R) with h|h
  · exact finish (lim (d:=0.42) h (by norm_num)) (by norm_num) hp (by norm_num)
  rcases le_total s (2.5*R) with h'|h'
  · exact finish (lim (d:=0.33) h' (by norm_num)) (by norm_num) (g:=0.876)
      (by linarith only [hg,mul_le_mul_of_nonneg_left h hr.le]) (by norm_num)
  rcases le_total s (4*R) with h''|h''
  · exact finish (lim (d:=0.28) h'' (by norm_num)) (by norm_num) (g:=1.816)
      (by linarith only [hg,mul_le_mul_of_nonneg_left h' hr.le]) (by norm_num)
  rcases le_total s (6*R) with h3|h3
  · exact finish (lim (d:=0.24) h3 (by norm_num)) (by norm_num) (g:=3.226)
      (by linarith only [hg,mul_le_mul_of_nonneg_left h'' hr.le]) (by norm_num)
  exact finish ha (by norm_num) (g:=5.106)
    (by linarith only [hg,mul_le_mul_of_nonneg_left h3 hr.le]) (by norm_num)

lemma deepWidth8 {R s a b c : ℝ} (hr : 0 < R) (hs : 0 < s) (hb0 : 0 ≤ b) (hc : 0.69*R ≤ c)
    (hu : c ≤ R) (ha : R/4+c ≤ a+b)
    (hb : b < s*(c+0.1*R)/(s+(c+0.1*R))) :
    b ≤ s ∧ b ≤ 1.1*R ∧ 0.15*R ≤ a ∧ (0.79*R)^2 ≤ (a-0.15*R)*(s+0.79*R) := by
  have hh : 0 < s+(c+0.1*R) := by linarith
  have h := (lt_div_iff₀ hh).mp hb
  have he : b ≤ s := by apply le_of_mul_le_mul_right _ hh; linarith only [h,sq_nonneg s]
  have hd : b ≤ c+0.1*R := by apply le_of_mul_le_mul_right _ hh; linarith only [h,sq_nonneg (c+0.1*R)]
  refine ⟨he,by linarith,by linarith,?_⟩
  have hl : 0.79*R ≤ c+0.1*R := by linarith
  have hk : b ≤ s*(0.79*R)/(s+0.79*R)+(c+0.1*R-0.79*R) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [h,mul_nonneg (sub_nonneg.mpr hl) hb0,
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 0.79*R by positivity)]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)] at hk
  linarith only [hk,mul_le_mul_of_nonneg_right ha (show 0 ≤ s+0.79*R by positivity)]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

set_option maxHeartbeats 750000 in
lemma skipCore8 {m : ℕ} {u v : Fin 6} (hmu : u ∈ W.N m) (hv : W.N (m+1) = {v})
    (h₁ : (W.s+W.A v v)*(-W.col8 (m+1) v) ≤ W.A v u*W.col8 (m+1) u)
    : (W.A u u+W.A v v)*(W.s*(-W.col8 (m+1) v)) +
        (W.A v v*(W.A u u+W.A v v)-(W.A^2) v v)*(-W.col8 (m+1) v) ≤ W.col8 (m+3) v := by
  have hmv : v ∈ W.N (m+1) := by rw [hv]; simp
  have hne : v ≠ u := by rintro rfl; exact W.near hmu hmv
  have hn : W.col8 (m+1) v < 0 := W.inN.mp hmv
  have hp : 0 ≤ W.col8 (m+1) u := le_of_not_gt fun h => W.near hmu (W.inN.mpr h)
  have hD := add_nonneg (W.ha u u) (W.ha v v)
  have h₂ : W.A v u*(W.A u u+W.A v v) ≤ (W.A^2) v u := by
    have hh := pair_lower (fun i => W.A v i*W.A i u) v u hne
      (fun i _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
    rw [sq W.A,Matrix.mul_apply]
    linarith only [hh]
  have h₃ := pair_lower (fun i => (W.A^2) v i*W.col8 (m+1) i) v u hne (by
    intro i hi _
    refine mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun hn => hi ?_)
    have hj := W.inN.mpr hn
    rwa [hv,mem_singleton] at hj)
  rw [W.mixSum] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hp,mul_le_mul_of_nonneg_left h₁ hD]

set_option maxHeartbeats 750000 in
lemma skipStart8 {m : ℕ} {u v : Fin 6} (hu : W.N m = {u}) (hv : W.N (m+1) = {v})
    : (W.A u u+W.A v v)*(W.s*(-W.col8 (m+1) v)) +
        (W.A v v*(W.A u u+W.A v v)-(W.A^2) v v)*(-W.col8 (m+1) v) ≤ W.col8 (m+3) v := by
  have hmu : u ∈ W.N m := by rw [hu]; simp
  have hmv : v ∈ W.N (m+1) := by rw [hv]; simp
  have hne : v ≠ u := by rintro rfl; exact W.near hmu hmv
  have h₁ : (W.s+W.A v v)*(-W.col8 (m+1) v) ≤ W.A v u*W.col8 (m+1) u := by
    have hh := W.only_lower hmu (by rw [hu]; simp) hne
    unfold col8
    linarith only [mul_le_mul_of_nonneg_left hh W.hs.le,
      congrArg (fun z => W.A v u*z) (lev_pair W.hd W.hs (m+1) u W.j),
      congrArg (fun z => W.A v v*z) (lev_pair W.hd W.hs (m+1) v W.j),
      mul_nonneg (W.ha v u) (powers_nn W.ha (m+1) u W.j),
      mul_nonneg (W.ha v v) (powers_nn W.ha (m+1) v W.j)]
  exact W.skipCore8 hmu hv h₁

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset

set_option maxHeartbeats 1600000 in
lemma chargedScalar {R r x m T M : ℝ}
    (hr : x+22/100*R ≤ r) (hR : 0 < R) (hx0 : R ≤ 4*x)
    (hm : m = min x R) (ht : T+M = r+x+R) (hM : M ≤ 48/100*R) :
    9/8*R^3-9/4*R^2*M < T^3 - 3*T*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R)
      + T*(3/5*R*M-9/100*R^2) := by
  let L := r+x+52/100*R
  have hx : 0 ≤ x := by linarith only [hR,hx0]
  have hL : L ≤ T := by unfold L; linarith only [ht,hM]
  have hY := sub_nonneg.mpr hr
  have hbound :
      0 ≤ 3*(L^2-(r^2+x^2+m*R))+198/1000*R^2-9/4*R^2-3/5*L*R ∧
      9/8*R^3-9/4*R^2*(48/100*R) <
        L^3-3*L*(r^2+x^2+m*R)+2*(r^3+x^3+m^2*R)+L*(198/1000*R^2) := by
    unfold L
    rcases le_total x R with h|h
    · rw [hm,min_eq_left h]
      have hX : 0 ≤ x-R/4 := by linarith only [hx0]
      constructor
      · linarith only [sq_nonneg (x-R/4),mul_nonneg hX hY,mul_nonneg hX hR.le,
          mul_nonneg hY hR.le,sq_nonneg R]
      linarith only [mul_nonneg (mul_nonneg hX (sub_nonneg.mpr h)) hR.le,
        mul_nonneg (mul_nonneg hX hY) hR.le,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg R),
        mul_nonneg hY (sq_nonneg R),pow_pos hR 3]
    rw [hm,min_eq_right h]
    have hX := sub_nonneg.mpr h
    constructor
    · linarith only [sq_nonneg (x-R),mul_nonneg hX hY,mul_nonneg hX hR.le,
        mul_nonneg hY hR.le,sq_nonneg R]
    linarith only [mul_nonneg (sq_nonneg (x-R)) hR.le,mul_nonneg (mul_nonneg hX hY) hR.le,
      mul_nonneg hX (sq_nonneg R),mul_nonneg hY (sq_nonneg R),pow_pos hR 3]
  have he : M = 48/100*R-(T-L) := by unfold L; linarith only [ht]
  have hp : 0 ≤ 3*L-3/5*R := by unfold L; linarith only [hr,hx,hR]
  rw [he]
  linarith only [hbound.2,mul_nonneg (sub_nonneg.mpr hL) hbound.1,
    mul_nonneg (sq_nonneg (T-L)) hp,pow_nonneg (sub_nonneg.mpr hL) 3]

variable (W : Eight)
lemma chargedSpectral {z u : Fin 6} (hu : u ∈ univ.erase z)
    (hz : W.l u ≤ W.l z) (hx : ∀ i ∈ univ.erase z, W.l i ≤ W.l u)
    {R T : ℝ} (he : ∑ i ∈ (univ.erase z).erase u, W.l i = R)
    (hr : 1-W.l z-R+22/100*R ≤ W.l z) (hR : 0 < R)
    {M : ℝ} (ht : T+M = 1) (hM : M ≤ 48/100*R) :
    9/8*R^3-9/4*R^2*M < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace
      + T*(3/5*R*M-9/100*R^2) := by
  let B := (univ.erase z).erase u
  let m := min (W.l u) R
  have hsum (f : Fin 6 → ℝ) : ∑ i, f i = f z+f u+∑ i ∈ B, f i := by
    rw [← add_sum_erase _ f (mem_univ z),← add_sum_erase _ f hu,add_assoc]
  have hn := hsum W.l
  change _ = _ + ∑ i ∈ (univ.erase z).erase u, W.l i at hn
  rw [W.norm,he] at hn
  have ht' : W.l z+W.l u+52/100*R ≤ T := by linarith only [ht,hn,hM]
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
  linarith only [hs,chargedScalar (show W.l u+22/100*R ≤ W.l z by linarith only [hr,hn]) hR hx0
    (show m = min (W.l u) R from rfl) (show T+M=W.l z+W.l u+R by linarith only [ht,hn]) hM]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma chargedSquare (u v t : Fin 6) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    let B := ({u,v,t} : Finset (Fin 6))ᶜ
    W.A u u^2+W.A v v^2+W.A t t^2+2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u)+
      (∑ i ∈ B, W.A i i^2)+2*(∑ i ∈ B, W.A t i*W.A i t) ≤ (W.A^2).trace := by
  let P : Finset (Fin 6) := {u,v,t}
  have hu : u ∉ ({v,t} : Finset (Fin 6)) := by simp [huv,hut]
  have hh (x : Fin 6) : (W.A^2) x x =
      W.A x u*W.A u x+(W.A x v*W.A v x+W.A x t*W.A t x)+
        ∑ i ∈ Pᶜ, W.A x i*W.A i x := by
    rw [sq, Matrix.mul_apply,← sum_add_sum_compl P]
    unfold P
    rw [sum_insert hu,sum_pair hvt]
  have hn (x) : 0 ≤ ∑ i ∈ Pᶜ, W.A x i*W.A i x :=
    sum_nonneg fun i _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hl : ∑ i ∈ Pᶜ, (W.A i i^2+W.A t i*W.A i t) ≤ ∑ i ∈ Pᶜ, (W.A^2) i i := by
    refine sum_le_sum fun i hi => ?_
    have hne : i ≠ t := by intro he; exact mem_compl.mp hi (by simp [P,he])
    have ha := pair_lower (fun j => W.A i j*W.A j i) i t hne
      (fun j _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
    rw [sq W.A,Matrix.mul_apply]
    linarith only [ha]
  rw [sum_add_distrib] at hl
  have ht : (W.A^2).trace = (W.A^2) u u+((W.A^2) v v+(W.A^2) t t)+∑ i ∈ Pᶜ, (W.A^2) i i := by
    change ∑ i, (W.A^2) i i = _
    rw [← sum_add_sum_compl P]
    unfold P
    rw [sum_insert hu,sum_pair hvt]
  intro B
  change W.A u u^2+W.A v v^2+W.A t t^2+2*(W.A u v*W.A v u+W.A v t*W.A t v+W.A u t*W.A t u)+
      (∑ i ∈ Pᶜ, W.A i i^2)+2*(∑ i ∈ Pᶜ, W.A t i*W.A i t) ≤ (W.A^2).trace
  linarith only [ht,hh u,hh v,hh t,hn u,hn v,hl]

structure ChargedBlock (W : Eight) (R ρ : ℝ) (u v t : Fin 6) (m : ℕ) : Prop where
  spec : W.Spectral R ρ
  square : W.SquareBound R ρ
  bound : 1-ρ-R+22/100*R ≤ ρ → ∀ T M : ℝ, T+M = 1 → M ≤ 48/100*R →
    9/8*R^3-9/4*R^2*M < T^3-3*T*(W.A^2).trace+2*(W.A^3).trace
      + T*(3/5*R*M-9/100*R^2)
  huv : u ≠ v
  hut : u ≠ t
  hvt : v ≠ t
  low : W.A t t ≤ 3/10*R
  budget : ∀ i ∉ ({u,v,t} : Finset (Fin 6)),
    16*(W.A^3) i i+6*R^2*W.A i i ≤ R^3 ∧ W.A i i < 16/100*R
  early : ∀ k, k ≤ 1 → W.N (m+k) ⊆ ({u,v,t} : Finset (Fin 6))

namespace ChargedBlock
variable {W : Eight} {R ρ : ℝ} {u v t : Fin 6} {m : ℕ} (D : W.ChargedBlock R ρ u v t m)
include D

lemma card : ({u,v,t} : Finset (Fin 6))ᶜ.card = 3 := by
  rw [card_compl]
  simp [D.huv,D.hut,D.hvt]

lemma mass :
    W.A u u+W.A v v+W.A t t+(∑ i ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A i i) = 1 ∧
    (∑ i ∈ ({u,v,t} : Finset (Fin 6))ᶜ, W.A i i) ≤ 48/100*R := by
  let B := ({u,v,t} : Finset (Fin 6))
  have ht := sum_add_sum_compl B (fun i => W.A i i)
  rw [W.tr] at ht
  have hh : ∑ i ∈ Bᶜ, W.A i i ≤ ∑ _i ∈ Bᶜ, 16/100*R := by
    exact sum_le_sum fun i hi => (D.budget i (mem_compl.mp hi)).2.le
  unfold B at hh ht
  rw [sum_const,D.card,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [sum_insert (by simp [D.huv,D.hut] : u ∉ ({v,t} : Finset (Fin 6))),sum_pair D.hvt] at ht
  constructor <;> linarith only [ht,hh]

lemma diag : 1-ρ-R+22/100*R ≤ W.A u u+W.A v v-ρ := by
  linarith only [D.mass.1,D.mass.2,D.low]

set_option maxHeartbeats 1000000 in
lemma positive : 0 < W.detOut u v t := by
  let B := ({u,v,t} : Finset (Fin 6))
  have hh : ∑ i ∈ Bᶜ, (16*(W.A^3) i i+6*R^2*W.A i i) ≤ ∑ _i ∈ Bᶜ, R^3 :=
    sum_le_sum fun i hi => (D.budget i (mem_compl.mp hi)).1
  have hs : ∑ i ∈ Bᶜ, (3/5*R*W.A i i-3/100*R^2) ≤ ∑ i ∈ Bᶜ, 3*W.A i i^2 := by
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (W.A i i-R/10)]
  have hn : 0 ≤ ∑ i ∈ Bᶜ, W.A t i*W.A i t :=
    sum_nonneg fun i _ => mul_nonneg (W.ha _ _) (W.ha _ _)
  have hl := W.triCut Bᶜ
  rw [compl_compl] at hl
  unfold B at hh hl hs hn
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,D.card,nsmul_eq_mul] at hh
  rw [sum_sub_distrib,← mul_sum,sum_const,D.card,nsmul_eq_mul,← mul_sum] at hs
  norm_num only [Nat.cast_ofNat] at hh hs
  have hg := D.bound (by linarith only [D.diag,D.spec.diag u,D.spec.diag v]) _ _ D.mass.1 D.mass.2
  have hp := add_nonneg (add_nonneg (W.ha u u) (W.ha v v)) (W.ha t t)
  have hsq := W.chargedSquare u v t D.huv D.hut D.hvt
  dsimp only at hsq
  linarith only [hg,hl,hh,W.triFormula u v t D.huv D.hut D.hvt,
    mul_le_mul_of_nonneg_left hsq hp,mul_le_mul_of_nonneg_left hs hp,mul_nonneg hp hn]

end ChargedBlock
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma deepSquare8 {R ρ S : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    (hm : 1-0.31*R ≤ S) : (W.A^2).trace + R^2 ≤ S^2 := by
  have hr : 0 ≤ ρ-R/4 := by linarith only [h.rho,h.small]
  have hx : 0 ≤ 1-ρ-R-R/4 := by linarith only [h.small]
  have ht : 0 ≤ 1-0.31*R := by linarith only [h.small,h.rho]
  unfold SquareBound at hs
  linarith only [pow_le_pow_left₀ ht hm 2,hs,mul_nonneg hr hx,mul_nonneg hr h.pos.le,
    mul_nonneg hx h.pos.le,sq_nonneg R]

lemma deepGain8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : 1-0.31*R ≤ W.A a a+W.A b b+W.A c c) (hc : W.A c c ≤ W.s)
    (ha : W.N 1 = {a}) (hb : W.N 2 = {b}) :
    (0.5*R^2+0.94*R*(W.s-W.A c c))*(-W.col8 2 b) ≤ W.col8 4 b := by
  have hsq := W.deepSquare8 h hs hm
  let B := ({a,c,b} : Finset (Fin 6))ᶜ
  have hB : 0 ≤ ∑ i ∈ B, W.A i i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := W.chargedSquare a c b hac hab hbc.symm
  have he : (W.A^2) b b = W.A b a*W.A a b+(W.A b c*W.A c b+W.A b b*W.A b b)+
      ∑ i ∈ B, W.A b i*W.A i b := by
    rw [sq, Matrix.mul_apply,← sum_add_sum_compl ({a,c,b} : Finset _),
      sum_insert (by simp [hac,hab]),sum_pair hbc.symm]
  have hab' : 0.94*R ≤ W.A a a+W.A b b := by
    linarith only [hm,h.small,h.diag c]
  have hl : 0.5*R^2+0.94*R*(W.s-W.A c c) ≤
      W.s*(W.A a a+W.A b b)+W.A b b*(W.A a a+W.A b b)-(W.A^2) b b := by
    unfold B at hB he
    dsimp only at ht
    linarith only [hsq,ht,hB,he,mul_nonneg (W.ha a c) (W.ha c a),
      mul_le_mul_of_nonneg_right hab' (sub_nonneg.mpr hc)]
  have hpos : 0 < -W.col8 2 b := neg_pos.mpr (W.inN.mp (by simp [hb]))
  have hg := W.skipStart8 ha hb
  change _ + _ ≤ W.col8 4 b at hg
  linarith only [hg,mul_le_mul_of_nonneg_right hl hpos.le]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.WideFrame8
open Finset Matrix
variable {W : Eight} {B : Finset (Fin 6)} {z y : Fin 6} {R : ℝ} (D : W.WideFrame8 B z y R)
include D

lemma close (hb : W.v 3 ∉ B) (hi : (W.N 3 ∩ B).card ≤ 1)
    (two : W.v 2 ∉ W.N 4)
    (hret : ∀ r ∈ W.N 4 ∩ B, ∃ q, 4 < q ∧ q ≤ 8 ∧ r ∈ W.N q) : False := by
  have h := D.spec
  have hr := h.pos
  obtain ⟨h1,h2,hq⟩ := D.start hb
  have h12 := (W.different 1 (by decide)).symm
  have h23 := (W.different 2 (by decide)).symm
  have h13 : W.v 1 ≠ W.v 3 := fun e => D.noOne (W.v_in 1 (by decide)) (e.symm ▸ W.v_in 3 (by decide))
  let a := W.A (W.v 2) (W.v 2)
  let b := W.A (W.v 3) (W.v 3)
  let P := 0.5*R^2+0.94*R*(W.s-b)
  have hc : D.c ≤ R := sub_le_self _ (sum_nonneg fun i _ => W.ha i i)
  have hab := D.pair h23 (mem_compl.mp (D.early (by decide) (W.v_in 2 (by decide)))) hb
  obtain ⟨hbs,hb',ha,hw⟩ := deepWidth8 hr W.hs (W.ha _ _) D.light hc
    ((add_le_add_left D.secondRoot D.c).trans hab) (D.outside (W.v_in 3 (by decide)) hb).1
  have hp : 0.5*R^2 ≤ P := le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hbs))
  have hp' : 0.5*R^2+0.94*R*(W.s-1.1*R) ≤ P :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hb' W.s) (by positivity)) _
  obtain ⟨hp2,hp3,hp4⟩ := deepBand8 hr W.hs ha hw hp hp'
  have hs : W.SquareBound R (W.l z) := D.hR.symm ▸ (W.duoAt D.hz D.hy D.hy').2.2.1
  have ht := D.trace h12 h13 h23 hq
  unfold γ at ht
  have hg := W.deepGain8 h hs h12 h13 h23 (by linarith only [ht,D.norm,D.light]) hbs h1 h2
  exact W.deepMaximum8 D.hz D.hy D.hy' D.hR (by linarith only [ha,hr]) hp2 hp3 hp4 h2
    le_rfl hg (fun r h => hret r (mem_inter.mpr ⟨h,D.within hb hi two h⟩))

end NLA.Statements.MF15.Eight.WideFrame8

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)

lemma backwardRebound8 {k q : ℕ} {r : Fin 6} (hk : k < q)
    (h1 : r ∈ W.N k) (h2 : r ∈ W.N q)
    {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i) :
    W.s*(R/2)*(-W.col8 q r) ≤ W.col8 (q+2) r ∧
    W.s*(3*R^2/16)*(-W.col8 q r) ≤ W.col8 (q+3) r := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hza,hzb,hzc,hzd,he,_⟩ := W.backwardQuart8 hy hR
  have hr : 0 < R := he.symm ▸ add_pos (add_pos (add_pos (W.hl a) (W.hl b)) (W.hl c)) (W.hl d)
  rcases le_total (W.l a+W.l b) (W.l c+W.l d) with h|h
  · exact W.backwardPair8 hk h1 h2 hz hcd hac.symm hbc.symm had.symm hbd.symm hab
      hzc hzd hza hzb hr (by linarith only [he,h])
  exact W.backwardPair8 hk h1 h2 hz hab hac had hbc hbd hcd hza hzb hzc hzd hr
    (by linarith only [he,h])

lemma backwardTwice8 {p q k : ℕ} (hq : 3 ≤ q) (hqp : q ≤ p) (hpq : p ≤ q+2)
    (hkq : k ≤ q) (hqk : q ≤ k+2) {i j : Fin 6}
    (hi : W.N p = {i}) (hit : i ∈ W.N (p+2)) (hj : W.N q = {j}) :
    ∃ r ∈ W.N k, 0 < (W.A^(q-k)) j r ∧ ∀ t < k, r ∉ W.N t := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ W.l univ_nonempty
  obtain ⟨y,hy,hy'⟩ := exists_max_image (univ.erase z) W.l (card_pos.mp (by simp))
  let R := ∑ a ∈ (univ.erase z).erase y,W.l a
  have hez (a) := hz a (mem_univ a)
  have hr : 0 < R := (W.duoAt hez hy hy').1.pos
  obtain ⟨hc,u,hu,_,hret,hch⟩ := W.backwardReturn8 hez hy (R:=R) rfl (hq.trans hqp)
    (by omega : p-q ≤ 2) (Nat.add_sub_of_le hqp) hi hit
  rw [hj,mem_singleton] at hu
  subst u
  have ht := ((hch.2 hq).1)
  have hN : W.N (k+(q-k)) = {j} := by rwa [Nat.add_sub_of_le hkq]
  obtain ⟨r,hr',hw,hb⟩ := W.backwardWeight8 (by omega : q-k ≤ 2) hN
    (powers_nn W.ha 2 i i) (by rwa [Nat.add_sub_of_le hkq])
  refine ⟨r,hr',hw,?_⟩
  intro t ht' hn
  have hlow := (W.backwardRebound8 ht' hn hr' hez hy (R:=R) rfl).1
  have hcoeff : (W.A^2) j j+(W.A^2) i i ≤ W.s*(R/2) := by
    linarith only [hc,ht,mul_pos W.hs hr]
  exact hb.not_ge ((mul_le_mul_of_nonneg_right hcoeff (neg_nonneg.mpr (W.inN.mp hr').le)).trans hlow)

end NLA.Statements.MF15.Eight
