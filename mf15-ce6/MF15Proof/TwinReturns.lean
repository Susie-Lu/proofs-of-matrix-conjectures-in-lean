import MF15Proof.SplitRecovery

/-! Track a pair of returning rows in the final triple.
Recover from early negatives and close the geometry with a first return at four. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
lemma twinSquare8 {R ρ S : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    (hm : 1-0.31*R ≤ S) : (W.A^2).trace + 2*(0.94*ρ*R+0.28*R^2) ≤ S^2 := by
  have hr : 0 ≤ ρ-R/4 := by linarith only [h.rho,h.small]
  have hx : 0 ≤ 1-ρ-R-R/4 := by linarith only [h.small]
  have ht : 0 ≤ 1-0.31*R := by linarith only [h.small,h.rho]
  unfold SquareBound at hs
  linarith only [pow_le_pow_left₀ ht hm 2,hs,mul_nonneg hr hx,mul_nonneg hr h.pos.le,
    mul_nonneg hx h.pos.le,sq_nonneg R]

lemma twinTrace8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : 1-0.31*R ≤ W.A a a+W.A b b+W.A c c) :
    0.94*ρ*R+0.28*R^2-W.A c c*(W.A a a+W.A b b) ≤
      W.A b b*(W.A a a+W.A b b)-(W.A^2) b b := by
  have hsq := W.twinSquare8 h hs hm
  let B := ({a,c,b} : Finset (Fin 6))ᶜ
  have hB : 0 ≤ ∑ i ∈ B, W.A i i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := W.chargedSquare a c b hac hab hbc.symm
  have he : (W.A^2) b b = W.A b a*W.A a b+(W.A b c*W.A c b+W.A b b*W.A b b)+
      ∑ i ∈ B, W.A b i*W.A i b := by
    rw [sq, Matrix.mul_apply,← sum_add_sum_compl ({a,c,b} : Finset _),
      sum_insert (by simp [hac,hab]),sum_pair hbc.symm]
  unfold B at hB he
  dsimp only at ht
  linarith only [hsq,ht,hB,he,mul_nonneg (W.ha a c) (W.ha c a)]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Finset Matrix
variable (W : Eight)

lemma twinRelay8 {n k L : ℕ} {i u : Fin 6} {g d : ℝ}
    (hk : k ≤ 2) (hu : W.N n = {u}) (hi : W.N (n+k) = {i}) (ht : i ∈ W.N (n+k+(2+L)))
    (hd : 0 ≤ d) (hg : 0 < g)
    (hrec : g*(-W.col8 n u) ≤ W.col8 (n+2) u)
    (hp : (W.A^k) i u*d^L ≤ (W.A^(k+L)) i u)
    (hl : (W.A^(2+L)) i i ≤ g*d^L) : False := by
  let X := -W.col8 (n+k) i
  let Y := -W.col8 n u
  have hx : 0 < X := neg_pos.mpr (W.inN.mp (by simp [hi]))
  have hy : 0 < Y := neg_pos.mpr (W.inN.mp (by simp [hu]))
  have hh (r) : 0 ≤ W.col8 (n+2) r+(W.A^(2-k)) r i*X := by
    have hf := W.freshOne (k:=2-k) hi r
    rw [Nat.add_assoc,Nat.add_sub_of_le hk] at hf
    unfold X
    linarith only [hf]
  have hraise : g*Y ≤ W.col8 (n+2) u+(W.A^(2-k)) u i*X :=
    hrec.trans (le_add_of_nonneg_right (mul_nonneg (powers_nn W.ha _ _ _) hx.le))
  have ht' := mul_le_mul hp hraise (mul_pos hg hy).le (powers_nn W.ha _ _ _)
  have hsum := single_le_sum (s:=univ)
    (f:=fun r => (W.A^(k+L)) i r*(W.col8 (n+2) r+(W.A^(2-k)) r i*X))
    (fun r _ => mul_nonneg (powers_nn W.ha _ _ _) (hh r)) (mem_univ u)
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul] at hsum
  rw [W.mixSum,← Matrix.mul_apply,← pow_add,show n+2+(k+L)=n+k+(2+L) by omega,
    show k+L+(2-k)=2+L by omega] at hsum
  have hneg : W.col8 (n+k+(2+L)) i < 0 := W.inN.mp ht
  have hf : X ≤ (W.A^k) i u*Y := W.freshOne hu i
  linarith only [ht',hsum,hneg,mul_le_mul_of_nonneg_right hl hx.le,
    mul_le_mul_of_nonneg_left hf (mul_nonneg hg.le (pow_nonneg hd L))]

lemma twinLoop8 {z y : Fin 6} (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hy' : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    {R : ℝ} (hR : R = ∑ i ∈ (univ.erase z).erase y,W.l i)
    {p L : ℕ} (hp : 4 ≤ p) (hL : L ≤ 2)
    {i : Fin 6} (hi : i ∈ W.N p) (ht : i ∈ W.N (p+(2+L))) :
    (W.A^(2+L)) i i ≤ 0.5*R^2*(0.41*R)^L ∧
    (W.A^(2+L)) i i ≤ 0.31*R^2*(0.53*R)^L := by
  have h : W.Spectral R (W.l z) := hR.symm ▸ (W.duoAt hz hy hy').1
  have hr := h.pos
  rcases (show L=0 ∨ L=1 ∨ L=2 by omega) with rfl|rfl|rfl
  · have hs : W.SquareLow R := hR.symm ▸ (W.duoAt hz hy hy').2.2.2.1
    have hh := hs i p _ (by omega) (by omega) hi ht
    change (W.A^2) i i ≤ _ ∧ (W.A^2) i i ≤ _
    constructor <;> linarith only [hh,sq_nonneg R]
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := h.quart
    have hh := (chargedCube W.ha W.hd W.hl W.hs i W.j (by omega : 3 ≤ p)
      (by omega : p < p+(2+1)) (W.inN.mp hi) (W.inN.mp ht) a b c d hab hac had hbc hbd hcd).1
    rw [← he] at hh
    change (W.A^3) i i ≤ _ ∧ (W.A^3) i i ≤ _
    constructor <;> linarith only [hh,pow_pos hr 3,mul_nonneg (sq_nonneg R) (W.ha i i)]
  obtain ⟨n,rfl⟩ : ∃ n, p=n+3 := ⟨p-3,by omega⟩
  have hh := (W.returnLoop8 hz hy hy' hR (by omega : 1 ≤ n)
    hi (q:=n+3+(2+2)) (by omega) (by omega) ht).1
  have hl : (W.A^4) i i ≤ R^4/12 := by
    apply le_of_mul_le_mul_left _ (show 0 < R+2*W.s by have := W.hs;positivity)
    linarith only [hh,mul_nonneg W.hs.le (pow_nonneg hr.le 4)]
  change (W.A^4) i i ≤ _ ∧ (W.A^4) i i ≤ _
  constructor <;> linarith only [hl,pow_pos hr 4]

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight)
set_option maxHeartbeats 1300000 in
lemma twinExtra8 {R ρ : ℝ} (h : W.Spectral R ρ) (hs : W.SquareBound R ρ)
    {m : ℕ} {u v : Fin 6} (hm : 2 ≤ m) (hu : u ∈ W.N m)
    (he : ∀ x ∈ W.N m, x ≠ u → ∃ q, m < q ∧ x ∈ W.N q)
    (hv : W.N (m+1) = {v})
    {w : Fin 6} (huw : u ≠ w) (hvw : v ≠ w)
    (ht : 1-0.31*R ≤ W.A u u+W.A v v+W.A w w) (hw : W.A w w ≤ W.s)
    (hd : 1-3/4*R ≤ W.A u u+W.A v v)
    : 0.5*R^2*(-W.col8 (m+1) v) ≤ W.col8 (m+3) v := by
  have hv' : 2/5*R ≤ W.A v v := by linarith only [hd,h.diag u,h.small,h.pos]
  have hmv : v ∈ W.N (m+1) := by rw [hv]; simp
  have hne : v ≠ u := by rintro rfl; exact W.near hu hmv
  have hh := W.omittedStep h ({u,v} : Finset (Fin 6)) hm
    (fun j hj hj' => he j hj (by intro e; apply hj'; simp [e])) v
  rw [sum_pair hne.symm] at hh
  have hy : (∑ i ∈ ({u,v} : Finset (Fin 6))ᶜ, W.A v i*(W.A^(m-1)) i W.j) ≤
      (W.A^m) v W.j := by
    have hsum := sum_le_sum_of_subset_of_nonneg
      (f:=fun i => W.A v i*(W.A^(m-1)) i W.j)
      (subset_univ ({u,v} : Finset (Fin 6))ᶜ)
      (fun i _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _))
    rw [← Matrix.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)] at hsum
    exact hsum
  have hloop : W.A v v*(W.A^m) v W.j ≤ (W.A^(m+1)) v W.j := by
    rw [pow_succ',Matrix.mul_apply]
    exact single_le_sum (f:=fun i => W.A v i*(W.A^m) i W.j)
      (fun i _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ v)
  have hc : R^2 ≤ 16*(W.A v v)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity [h.pos.le] : 0 ≤ 2/5*R) hv' 2,sq_nonneg R]
  have h₁ : (W.s+W.A v v)*(-W.col8 (m+1) v) ≤ W.A v u*W.col8 (m+1) u := by
    unfold col8
    linarith only [hh,mul_le_mul_of_nonneg_left hy (sq_nonneg R),
      mul_le_mul_of_nonneg_right hc (powers_nn W.ha m v W.j),
      mul_le_mul_of_nonneg_left hloop (W.ha v v),
      congrArg (fun z => W.A v u*z) (lev_pair W.hd W.hs (m+1) u W.j),
      congrArg (fun z => W.A v v*z) (lev_pair W.hd W.hs (m+1) v W.j),
      mul_nonneg (W.ha v u) (powers_nn W.ha (m+1) u W.j)]
  have hr : R/4 ≤ ρ := by linarith only [h.rho,h.small]
  have hl : 0.5*R^2 ≤ W.s*(W.A u u+W.A v v)+W.A v v*(W.A u u+W.A v v)-(W.A^2) v v := by
    linarith only [W.twinTrace8 h hs hne.symm huw hvw ht,mul_le_mul_of_nonneg_right hr h.pos.le,
      mul_le_mul_of_nonneg_right hw (add_nonneg (W.ha u u) (W.ha v v)),sq_nonneg R]
  have hpos : 0 < -W.col8 (m+1) v := neg_pos.mpr (W.inN.mp hmv)
  linarith only [W.skipCore8 hu hv h₁,mul_le_mul_of_nonneg_right hl hpos.le]
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.CommonPlace8
open Matrix Finset
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} (D : W.CommonPlace8 4 j z y R)
include D

lemma fifth (h3 : W.N 3 = {W.v 3}) (h4 : W.N 4 = {W.v 4}) : W.N 5 ⊆ W.suffix 5 := by
  intro w hw
  by_contra ho
  have ha : W.v 2 ≠ w := fun e => D.two 5 (by decide) (by decide) (e.symm ▸ hw)
  have hb : W.v 3 ≠ w := fun e => D.three 5 (by decide) (by decide) (e.symm ▸ hw)
  have ht := D.trace ho ha hb
  have hsp := D.spec
  have hr := hsp.pos
  have hh := W.afterAll hsp (by decide : 2 ≤ 4) (by
    intro r h
    rw [h4,mem_singleton] at h
    exact ⟨j,D.P.lt,h.symm ▸ D.returnAt⟩) (by decide : 4 < 5) hw
  have hsum : 1-3/4*R ≤ W.A (W.v 2) (W.v 2)+W.A (W.v 3) (W.v 3) :=
    by linarith only [ht,hh,hr]
  have he (r) (h : r ∈ W.N 2) (hn : r ≠ W.v 2) : ∃ q, 2 < q ∧ r ∈ W.N q := by
    by_cases hm : r ∈ W.suffix 5
    · obtain ⟨q,hq,e⟩ := mem_image.mp hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hq
      exact ⟨q,by omega,e ▸ W.v_in q hu⟩
    have hf := mem_compl.mpr hm
    rw [D.triple ho ha hb,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf.resolve_left hn with rfl|rfl
    · exact (W.near h (W.v_in 3 (by decide))).elim
    exact ⟨5,by decide,hw⟩
  have hs := W.fresh_lt (m:=3) hw (by simp [h3,hb.symm])
  have hg := W.twinExtra8 hsp D.square le_rfl (W.v_in 2 (by decide)) he h3 ha hb ht hs.le hsum
  have hd : 0.41*R ≤ W.A (W.v 3) (W.v 3) := by linarith only [hsum,hsp.small,hsp.diag (W.v 2),hr]
  have hj := D.P.lt
  have hu := D.P.hi
  have hn : j ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) D.returnAt
  let L := j-6
  have hit : W.v 4 ∈ W.N (4+(2+L)) := by rw [show 4+(2+L)=j by unfold L;omega];exact D.returnAt
  have hl := (W.twinLoop8 D.hz D.hy D.hy' D.hR le_rfl (show L ≤ 2 by unfold L;omega)
    (W.v_in 4 (by decide)) hit).1
  have hp := W.growEdge (i:=W.v 4) (by positivity) hd L
  rw [Nat.add_comm L 1] at hp
  exact W.twinRelay8 (k:=1) (by decide) h3 h4 hit (by positivity) (by positivity)
    hg (by rw [pow_one]; exact hp) hl
end NLA.Statements.MF15.Eight.CommonPlace8

namespace NLA.Statements.MF15.Eight
open Finset Matrix
structure LastPlace8 (W : Eight) (j : ℕ) (z y : Fin 6) (R : ℝ) (x t w : Fin 6) (k l : ℕ)
    : Prop extends W.CommonPlace8 4 j z y R where
  hx : x ∈ W.suffix 5
  hk : k=5 ∨ k=6
  hkl : k+2 ≤ l
  hl : l ≤ 8
  vx : W.v k = x
  vx' : W.v l = x
  nx : x ∈ W.N k
  nx' : x ∈ W.N l
  hix : W.v 4 ≠ x
  ht : ¬ W.TwiceFrom8 t
  hB : W.suffix 5 = {W.v 4,x,t}
  hw : w ∉ W.suffix 5
  haw : W.v 2 ≠ w
  hbw : W.v 3 ≠ w

lemma CommonPlace8.lastPlace {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ}
    (D : W.CommonPlace8 4 j z y R) :
    ∃ x t w k l, W.LastPlace8 j z y R x t w k l := by
  have h : ∃ k l, 5 ≤ k ∧ k < l ∧ l ≤ 8 ∧ W.v l = W.v k := by
    by_contra! hn
    have hi : Set.InjOn W.v ↑(Icc 5 8) := by
      intro a ha b hb he
      obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
      obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
      rcases lt_trichotomy a b with hl|hl|hl
      · exact (hn a b ha1 hl hb2 he.symm).elim
      · exact hl
      exact (hn b a hb1 hl ha2 he).elim
    have hc := D.card
    rw [suffix,card_image_of_injOn hi,Nat.card_Icc] at hc
    omega
  obtain ⟨k,l,hk,hkl,hl,e⟩ := h
  have hnx := W.v_in k (by omega)
  have hnx' : W.v k ∈ W.N l := e ▸ W.v_in l hl
  have hxl : k+2 ≤ l := by
    by_contra! hh
    exact W.near hnx (by rwa [show k+1=l by omega])
  have hx : W.v k ∈ W.suffix 5 := mem_image_of_mem _ (mem_Icc.mpr ⟨hk,by omega⟩)
  have hi : W.v 4 ∈ W.suffix 5 := mem_image.mpr ⟨j,mem_Icc.mpr ⟨D.P.lt,D.P.hi⟩,D.P.eq⟩
  have hix : W.v 4 ≠ W.v k := by
    intro e
    have := twiceOnly8 hkl hnx hnx' (e ▸ W.v_in 4 (by decide) : W.v k ∈ W.N 4)
    omega
  obtain ⟨t,hB,_,_,ht⟩ := D.fullB hi hx hix ⟨4,j,by decide,D.P.lt,D.P.hi,W.v_in 4 (by decide),D.returnAt⟩
    ⟨k,l,by omega,hkl,hl,hnx,hnx'⟩
  have hn : ¬ (W.suffix 5)ᶜ ⊆ {W.v 2,W.v 3} := by
    intro hh
    have hc := card_le_card hh
    rw [card_compl,Fintype.card_fin,D.card,card_pair (W.different 2 (by decide)).symm] at hc
    omega
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hw'
  exact ⟨W.v k,t,w,k,l,D,hx,by omega,hxl,hl,rfl,e,hnx,hnx',hix,ht,hB,mem_compl.mp hw,
    Ne.symm hw'.1,Ne.symm hw'.2⟩

namespace LastPlace8
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D
lemma ix : W.TwiceFrom8 (W.v 4) ∧ W.TwiceFrom8 x :=
  ⟨⟨4,j,by decide,D.P.lt,D.P.hi,W.v_in 4 (by decide),D.toCommonPlace8.returnAt⟩,
   ⟨k,l,by have := D.hk;omega,by have := D.hkl;omega,D.hl,D.nx,D.nx'⟩⟩

lemma late {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 8) {r : Fin 6} (hr : r ∈ W.N m) :
    r=W.v m ∨ r=w ∨ (r=W.v 3 ∧ m=3) ∨ (r=W.v 4 ∧ (m=4 ∨ m=j)) ∨ (r=x ∧ (m=k ∨ m=l)) := by
  by_cases h : r ∈ W.suffix 5
  · rw [D.hB,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact .inr (.inr (.inr (.inl ⟨rfl,twiceOnly8 D.P.lt (W.v_in 4 (by decide)) D.toCommonPlace8.returnAt hr⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl,twiceOnly8 (by have := D.hkl;omega : k<l) D.nx D.nx' hr⟩)))
    have ht : r ∈ W.suffix 5 := by rw [D.hB];simp
    obtain ⟨q,hq,e⟩ := mem_image.mp ht
    obtain ⟨h1,h2⟩ := mem_Icc.mp hq
    have he := onlyOne8 D.ht hm hu (by omega : 3 ≤ q) h2 hr (e ▸ W.v_in q h2)
    exact .inl (he.symm ▸ e.symm)
  rcases D.toCommonPlace8.fullOut D.hw D.haw D.hbw h with rfl|rfl|rfl
  · exact (D.two m (by omega) hu hr).elim
  · exact .inr (.inr (.inl ⟨rfl,by by_contra hn;exact D.three m (by omega) hu hr⟩))
  exact .inr (.inl rfl)
end LastPlace8
end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight.LastPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D
lemma oneOf {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 8) {r : Fin 6} (hr : r ∈ W.N m) :
    r=W.v m ∨ r=w := by
  rcases D.late hm hu hr with h|h|⟨h,rfl⟩|⟨h,rfl|rfl⟩|⟨h,rfl|rfl⟩
  · exact .inl h
  · exact .inr h
  · exact .inl h
  · exact .inl h
  · exact .inl (h.trans D.P.eq.symm)
  · exact .inl (h.trans D.vx.symm)
  exact .inl (h.trans D.vx'.symm)
lemma single {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 8) (hw : w ∉ W.N m) : W.N m = {W.v m} := by
  ext r
  rw [mem_singleton]
  exact ⟨fun hr => (D.oneOf hm hu hr).resolve_right (fun e => hw (e ▸ hr)),fun e => e.symm ▸ W.v_in m hu⟩

lemma mass3 : 1-0.31*R ≤ W.A (W.v 2) (W.v 2)+W.A (W.v 3) (W.v 3)+W.A w w :=
  D.toCommonPlace8.trace D.hw D.haw D.hbw

lemma within {r : Fin 6} (ho : r ∉ W.suffix 5) (h : W.Omit8 R r) {u : Fin 6} (hu : u ∈ W.N 3) :
    W.A u u+W.A (W.v 2) (W.v 2) < 1-0.48*R :=
  D.toCommonPlace8.highTriple (k:=r) D.hix (fun e => ho (by rw [← e,D.hB];simp))
    (fun e => ho (e ▸ D.hx)) (D.toCommonPlace8.omitTwice D.ix.1)
    (D.toCommonPlace8.omitTwice D.ix.2) h hu

lemma notW : ¬ W.TwiceFrom8 w := by
  intro h
  have hr := D.toCommonPlace8.omitTwice h
  have hs := D.within D.hw hr (W.v_in 3 (by decide))
  have hR := D.toCommonPlace8.spec.pos
  have hg : 0.17*R ≤ W.A w w := by linarith only [hs,D.mass3]
  linarith only [hr.1.2,powers_nn W.ha 3 w w,mul_le_mul_of_nonneg_left hg (sq_nonneg R),
    pow_pos hR 3]

lemma single5 : W.N 5 = {W.v 5} := by
  apply D.single (by decide) (by decide)
  intro h
  have h3 := D.single (m:=3) le_rfl (by decide) fun h3 => D.notW
    ⟨3,5,by decide,by decide,by decide,h3,h⟩
  have h4 := D.single (m:=4) (by decide) (by decide) fun h4 => W.near h4 h
  exact D.hw (D.toCommonPlace8.fifth h3 h4 h)

lemma noOmit {u : Fin 6} (hu : u ∈ W.suffix 5) (hui : u ≠ W.v 4) (hux : u ≠ x)
    (ho : W.Omit8 R u) : False := by
  have hd : W.DimFrame8 (W.suffix 5) z y R := by
    refine ⟨D.card,D.toCommonPlace8.mass.le,?_,D.hz,D.hy,D.hy',D.hR⟩
    intro r hr
    rw [D.hB,mem_insert,mem_insert,mem_singleton] at hu hr
    have he := (hu.resolve_left hui).resolve_left hux
    rcases hr with rfl|rfl|e
    · exact D.toCommonPlace8.omitTwice D.ix.1
    · exact D.toCommonPlace8.omitTwice D.ix.2
    exact (e.trans he.symm).symm ▸ ho
  apply hd.close D.toCommonPlace8.out3 _ (D.two 4 (by decide) (by decide))
  · intro r hr
    obtain ⟨m,hm,e⟩ := mem_image.mp (mem_inter.mp hr).2
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact ⟨m,hl,hu,e ▸ W.v_in m hu⟩
  have he : W.N 3 ∩ W.suffix 5 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨h1,h2⟩ := mem_inter.mp hr
    rcases D.oneOf le_rfl (by decide) h1 with rfl|rfl
    · exact D.toCommonPlace8.out3 h2
    exact D.hw h2
  simp [he]
end NLA.Statements.MF15.Eight.LastPlace8

namespace NLA.Statements.MF15.Eight.LastPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D
lemma jlo : 6 ≤ j := by
  have hj := D.P.lt
  have hn : j ≠ 5 := by rintro rfl; exact W.near (W.v_in 4 (by decide)) D.toCommonPlace8.returnAt
  omega
lemma disjoint : j ≠ k ∧ j ≠ l := by
  constructor
  · rintro rfl
    exact D.hix (D.P.eq.symm.trans D.vx)
  rintro rfl
  exact D.hix (D.P.eq.symm.trans D.vx')

lemma six (he : k=6) : w ∈ W.N 6 := by
  subst k
  have hl : l=8 := by have := D.hl;have := D.hkl;omega
  subst l
  by_contra hw
  obtain ⟨r,hr,ho⟩ := W.towerPredecessor8 D.hz D.hy D.hR (by decide : 4 ≤ 6)
    (by decide : 3 ≤ 5) (by decide : 1 ≤ 2) rfl (D.single (by decide) (by decide) hw)
    (.inl (D.vx.symm ▸ D.nx'))
  rw [D.single5,mem_singleton] at hr
  subst r
  exact D.noOmit (mem_image_of_mem W.v (by decide : 5 ∈ Icc 5 8)) (W.different 4 (by decide))
    (fun e => W.near (W.v_in 5 (by decide)) (e.symm ▸ D.nx)) (ho.omitEarly (by decide))

lemma thirdReady : ∃ b ∈ W.N 3, W.Ready8 R 3 b := by
  have hj := D.jlo
  have hj' := D.P.hi
  have hd := D.disjoint
  have hl := D.hl
  have hkl := D.hkl
  rcases D.hk with h|h
  · subst k
    have hr : W.v 5 ∈ W.N (5+2) ∨ W.v 5 ∈ W.N (5+3) := by
      rw [D.vx]
      rcases (show l=7 ∨ l=8 by omega) with rfl|rfl
      · exact .inl D.nx'
      exact .inr D.nx'
    exact W.towerPredecessor8 D.hz D.hy D.hR (by decide) le_rfl (m:=2) le_rfl rfl D.single5 hr
  have h6 := D.six h
  have h4 := D.single (by decide : 3 ≤ 4) (by decide)
    (fun h4 => D.notW ⟨4,6,by decide,by decide,by decide,h4,h6⟩)
  have hj7 : j=7 := by omega
  subst j
  exact W.towerPredecessor8 D.hz D.hy D.hR (by decide) le_rfl (m:=1) (by decide) rfl h4
    (.inr D.toCommonPlace8.returnAt)

lemma clean : W.N 3 = {W.v 3} ∧ W.Ready8 R 3 (W.v 3) ∧
    0.78*R ≤ W.A (W.v 2) (W.v 2) ∧ 0.78*R ≤ W.A w w ∧ ∀ m, 4 ≤ m → w ∉ W.N m := by
  obtain ⟨b,hb,h⟩ := D.thirdReady
  have ht := D.mass3
  have hr := D.toCommonPlace8.spec.pos
  have he : b=W.v 3 := by
    rcases D.oneOf le_rfl (by decide) hb with he|rfl
    · exact he
    linarith only [D.within D.hw (h.omitEarly le_rfl) (W.v_in 3 (by decide)),h.2.2.1,ht,hr]
  subst b
  have h3 : W.N 3 = {W.v 3} := by
    apply D.single le_rfl (by decide)
    intro hw
    linarith only [D.within D.toCommonPlace8.out3 (h.omitEarly le_rfl) hw,h.2.2.1,ht,hr]
  have hs := D.toCommonPlace8.spec
  have hw : 0.78*R ≤ W.A w w := by linarith only [ht,h.2.2.1,hs.small,hs.diag (W.v 2)]
  refine ⟨h3,h,by linarith only [ht,h.2.2.1,hs.small,hs.diag w],hw,?_⟩
  intro m hm hh
  linarith only [D.toCommonPlace8.afterReady h3 h hm hh,hw,hr]

lemma single4 : W.N 4 = {W.v 4} := D.single (by decide) (by decide) (D.clean.2.2.2.2 4 le_rfl)
lemma k5 : k=5 := D.hk.resolve_right (fun h => D.clean.2.2.2.2 6 (by decide) (D.six h))

end NLA.Statements.MF15.Eight.LastPlace8

namespace NLA.Statements.MF15.Eight.LastPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D

lemma early {m : ℕ} (hm : m ≤ 2) {r : Fin 6} (hr : r ∈ W.N m) :
    r=W.v 2 ∨ r=w ∨ r=t := by
  by_cases h : r ∈ W.suffix 5
  · rw [D.hB,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|e
    · exact (twiceEarly8 D.ix.1 hm hr).elim
    · exact (twiceEarly8 D.ix.2 hm hr).elim
    exact .inr (.inr e)
  rcases D.toCommonPlace8.fullOut D.hw D.haw D.hbw h with rfl|rfl|rfl
  · exact .inl rfl
  · exact (D.clean.2.1.1 m (by omega) hr).elim
  exact .inr (.inl rfl)

lemma noT : t ∉ W.N 2 := by
  intro ht
  have htl : t ∈ W.suffix 5 := by rw [D.hB];simp
  obtain ⟨q,hq,e⟩ := mem_image.mp htl
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have ht0 : t ∉ W.N 0 := by
    intro hh
    have := twiceOnly8 (by omega : 2 < q) ht (e ▸ W.v_in q hu : t ∈ W.N q) hh
    omega
  have h2 := W.v_in 2 (by decide)
  have h1 (r) (hr : r ∈ W.N 1) : r=w := by
    rcases D.early (by decide) hr with rfl|h|rfl
    · exact (W.near hr h2).elim
    · exact h
    exact (W.near hr ht).elim
  have h1' := h1 _ (W.v_in 1 (by decide))
  have hw : w ∈ W.N 1 := h1' ▸ W.v_in 1 (by decide)
  have h0 (r) (hr : r ∈ W.N 0) : r=W.v 2 := by
    rcases D.early (by decide) hr with e|rfl|rfl
    · exact e
    · exact (W.near hr hw).elim
    exact (ht0 hr).elim
  have h0' := h0 _ (W.v_in 0 (by decide))
  have hs := D.toCommonPlace8.spec
  have h := W.returnZ hs (by decide : 0+2 ≤ 8)
    (card_le_one.mpr fun a ha b hb => (h0 a ha).trans (h0 b hb).symm)
    (card_le_one.mpr fun a ha b hb => (h1 a ha).trans (h1 b hb).symm)
    (z:=0) le_rfl W.hs (by rw [h0',zero_mul,add_zero];exact W.inN.mp h2)
  change W.A (W.v 0) (W.v 0)+W.A (W.v 1) (W.v 1)+0 ≤ _ at h
  rw [h0',h1'] at h
  linarith only [h,D.mass3,D.clean.2.1.2.2.1,hs.small,hs.pos]

lemma high2 {r : Fin 6} (hr : r ∈ W.N 2) : 0.78*R ≤ W.A r r := by
  rcases D.early le_rfl hr with rfl|rfl|rfl
  · exact D.clean.2.2.1
  · exact D.clean.2.2.2.1
  exact (D.noT hr).elim

lemma shift : 0.78*R ≤ W.s := by
  have hf : W.freshLevel8 2 := by
    have hj := D.jlo
    have hu := D.P.hi
    rcases (show j=6 ∨ j=7 ∨ j=8 by omega) with rfl|rfl|rfl
    · exact W.freshDirect8 (by decide : 3 ≤ 4) (by decide) (by decide) D.single4 D.toCommonPlace8.returnAt
    · obtain ⟨r,hr,_,h⟩ := W.backwardThree8 (by decide : 4 ≤ 4) (by decide : 2 ≤ 3)
        (q:=2) rfl D.single4 D.toCommonPlace8.returnAt
      exact ⟨r,hr,h⟩
    have hl : l=7 := by have := D.disjoint;have := D.hkl;have := D.hl;have := D.k5;omega
    have he : W.v 5 ∈ W.N (5+2) := by
      rw [← D.k5,D.vx]
      exact by rw [show k+2=l by have := D.k5;omega];exact D.nx'
    exact W.freshTwice8 (by decide : 3 ≤ 4) (by decide : 4 ≤ 5) (by decide) (by decide)
      (by decide) D.single5 he D.single4
  obtain ⟨r,hr,h⟩ := hf
  exact (D.high2 hr).trans (W.fresh_lt (m:=0) hr (h 0 (by decide))).le

end NLA.Statements.MF15.Eight.LastPlace8

namespace NLA.Statements.MF15.Eight.LastPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D

lemma recover {r : Fin 6} (hr : r ∈ W.N 2) :
    0.5*R^2*(-W.col8 2 r) ≤ W.col8 4 r := by
  let d := W.A r r
  have hd : 0.78*R ≤ d := D.high2 hr
  have hr' := D.toCommonPlace8.spec.pos
  have hs := W.hs
  have hb : 0 ≤ d := W.ha _ _
  have hds : 0.5*R^2 ≤ d*W.s := by
    linarith only [mul_le_mul hd D.shift (by positivity) hb,sq_nonneg R]
  have hnn (i) : 0 ≤ W.col8 3 i+d*(W.A^2) i W.j := by
    by_cases hn : i ∈ W.N 3
    · rw [D.clean.1,mem_singleton] at hn
      subst i
      have he := D.clean.2.1.2.2.2
      change 16*W.s*(-W.col8 3 (W.v 3)) ≤ R^2*(W.A^2) (W.v 3) W.j at he
      apply nonneg_of_mul_nonneg_right _ hs
      linarith only [he,mul_le_mul_of_nonneg_right hds (powers_nn W.ha 2 (W.v 3) W.j),
        mul_nonneg (sq_nonneg R) (powers_nn W.ha 2 (W.v 3) W.j)]
    exact add_nonneg (le_of_not_gt fun h => hn (W.inN.mpr h)) (mul_nonneg hb (powers_nn W.ha _ _ _))
  let F := fun i => W.A r i*(W.col8 3 i+d*(W.A^2) i W.j)
  have hsum : F r ≤ ∑ i, F i :=
    single_le_sum (f:=F) (fun i _ => mul_nonneg (W.ha _ _) (hnn i)) (mem_univ r)
  have he : ∑ i, F i = W.col8 4 r+d*(W.A^3) r W.j := by
    unfold F col8
    simp_rw [mul_add,mul_left_comm (W.A r _) d,sum_add_distrib,← mul_sum,
      ← Matrix.mul_apply,← lev_next W.hd,← pow_succ']
  rw [he] at hsum
  have hp : W.col8 3 r+W.s*W.col8 2 r = (W.A^3) r W.j := lev_pair W.hd W.hs 3 r W.j
  change d*(W.col8 3 r+d*(W.A^2) r W.j) ≤ _ at hsum
  have hx : 0 < -W.col8 2 r := neg_pos.mpr (W.inN.mp hr)
  linarith only [hsum,congrArg (fun x => d*x) hp,mul_nonneg (sq_nonneg d) (powers_nn W.ha 2 r W.j),
    mul_le_mul_of_nonneg_right hds hx.le]

end NLA.Statements.MF15.Eight.LastPlace8

namespace NLA.Statements.MF15.Eight.LastPlace8
open Finset Matrix
variable {W : Eight} {j : ℕ} {z y : Fin 6} {R : ℝ} {x t w : Fin 6} {k l : ℕ}
  (D : W.LastPlace8 j z y R x t w k l)
include D

lemma close : False := by
  let L := j-6
  let i := W.v 4
  have hj := D.jlo
  have hu := D.P.hi
  have hr := D.toCommonPlace8.spec.pos
  have hi : i ∈ W.N 4 := W.v_in 4 (by decide)
  have ht : i ∈ W.N (4+(2+L)) := by
    rw [show 4+(2+L)=j by unfold L;omega]
    exact D.toCommonPlace8.returnAt
  have hcost := (W.twinLoop8 D.hz D.hy D.hy' D.hR le_rfl
    (show L ≤ 2 by unfold L;omega) hi ht).1
  let C := 0.5*R^2*(0.41*R)^L
  have hc : 0 ≤ C := by unfold C; positivity
  let X := -W.col8 4 i
  have hx : 0 < X := neg_pos.mpr (W.inN.mp hi)
  have hall (r) : 0 ≤ (W.A^(2+L)) i r*(W.col8 4 r+(W.A^0) r i*X) +
      C*((W.A^2) i r*W.col8 2 r) := by
    have h0 : 0 ≤ (W.A^0) r i*X := mul_nonneg (powers_nn W.ha _ _ _) hx.le
    by_cases hn : r ∈ W.N 2
    · have h1 := W.returnPad8 (t:=i) (show 0 ≤ 0.41*R by positivity)
        (show 0.41*R ≤ W.A r r by linarith only [D.high2 hn,hr]) L
      have h2 := (D.recover hn).trans (le_add_of_nonneg_right h0)
      have h3 : 0 < -W.col8 2 r := neg_pos.mpr (W.inN.mp hn)
      unfold C
      linarith only [mul_le_mul h1 h2 (by positivity) (powers_nn W.ha _ _ _)]
    have hh : 0 ≤ W.col8 4 r+(W.A^0) r i*X := by
      have h := W.freshOne (k:=0) D.single4 r
      unfold X i
      linarith only [h]
    exact add_nonneg (mul_nonneg (powers_nn W.ha _ _ _) hh)
      (mul_nonneg hc (mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h => hn (W.inN.mpr h))))
  have hh := sum_nonneg (s:=univ) (fun r _ => hall r)
  simp only [mul_add,sum_add_distrib,← mul_assoc] at hh
  have hs : ∑ r, C*(W.A^2) i r*W.col8 2 r = C*W.col8 4 i := by
    simp_rw [mul_assoc C,← mul_sum,W.mixSum]
  rw [hs,W.mixSum,← sum_mul,← Matrix.mul_apply,← pow_add,Nat.add_zero] at hh
  change (W.A^(2+L)) i i ≤ C at hcost
  have hg : W.col8 (4+(2+L)) i < 0 := W.inN.mp ht
  unfold X at *
  linarith only [hh,hg,mul_le_mul_of_nonneg_right hcost hx.le]
end NLA.Statements.MF15.Eight.LastPlace8
