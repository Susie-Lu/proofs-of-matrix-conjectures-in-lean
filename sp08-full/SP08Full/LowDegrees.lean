import CliquePlanes

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
open IntervalSpreadNeg (SideForm side_of_spectrum Forbids exclude_groups group_rule plane_pd mixed_det_pattern)
open SP08Neg (boxMatrix box_hermitian box_mulVec defect)

/-! # Short walks and the isolated clique comparison -/

/-! ## Residual -/
section
namespace IntervalSpread.Residual
open NLA.Statements.SP08 Matrix
noncomputable section

def poly (n b q t : ℝ) := (t-n)*(t+b*q)+b*q^2

variable {n : ℕ}
def mass (R : Fin n → Finset (Fin n)) (x : Fin n → ℝ) :=
  ∑ i, ∑ j ∈ R i, x j

def deg (R : Fin n → Finset (Fin n)) : ℝ := ∑ i, ((R i).card:ℝ)

theorem mass_sum (R : Fin n → Finset (Fin n)) {u : Fin n → ℝ} {r t c : ℝ}
    (h : ∀ i, ∀ j ∈ R i, r*u j ≤ c + t * ∑ k ∈ R j, u k) :
    r * mass R u ≤ deg R * c + t * mass R (fun j => ∑ k ∈ R j,u k) := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=R i) (fun j hj => h i j hj))
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    ←Finset.sum_mul,deg,mass] using H

variable {Q : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {b : ℝ}

def rows (Q : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (b r : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ i, r*x i = (∑ j,x j) - b*((if i ∈ Q then ∑ j∈Q,x j else 0) + ∑ j∈R i,x j)

theorem sums {r : ℝ} {x : Fin n → ℝ} (h : rows Q R b r x)
    (he : ∀ i∈Q, R i = ∅) :
    (r-n)*(∑ j,x j) = -b*((Q.card:ℝ)*(∑ j∈Q,x j)+mass R x) ∧
    poly n b Q.card r * (∑ j,x j) = -b*(r+b*Q.card)*mass R x := by
  have S := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  have T := Finset.sum_congr (s₁:=Q) rfl (fun i hi => show r*x i=(∑ j,x j)-b*(∑ j∈Q,x j)
    by rw [h i,if_pos hi,he i hi,Finset.sum_empty,add_zero])
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    show Finset.univ.filter (fun i => i ∈ Q)=Q by ext; simp] at S T
  unfold mass poly
  constructor
  · linear_combination S
  · linear_combination (r+b*Q.card)*S - b*Q.card*T

end
end IntervalSpread.Residual
end

/-! ## Isolated -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}

open Classical in
def lows (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n) :=
  Finset.univ.filter (fun j => A i j=a)

@[simp] theorem mem_lows {i j : Fin n} : j∈lows A a i ↔ A i j=a := by
  classical
  simp [lows]

theorem low_equation (ep : ∀ i j, A i j=a ∨ A i j=1) {x : Fin n → ℝ} {r : ℝ}
    (h : A *ᵥ x = r • x) (i) :
    r*x i = (∑ j,x j)-(1-a)*∑ j∈lows A a i,x j := by
  classical
  have row : ∑ j,A i j*x j=r*x i := congrFun h i
  rw [←row,lows,Finset.sum_filter,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _
  by_cases e : A i j=a
  · rw [if_pos e,e];ring
  · rw [if_neg e,(ep i j).resolve_left e];ring

end
end IntervalSpread
end

/-! ## Three Class -/
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix
noncomputable section

theorem class_three {n : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : EntryInterval a A) (h0 : 0≤a) (hu : a<1)
    (ep : ∀ i j, A i j=a ∨ A i j=1)
    (P : Finset (Fin n))
    (tiny : ∀ C : Finset (Fin n), (∀ i∈C, ∀ j∈C, A i j=a) → ∀ i k, A i i=1 → k∈C → A i k=a → C.card≤2)
    (mem : ∀ i, i∈P ↔ A i i=1)
    (pp : ∀ i∈P, ∀ j∈P, A i j=1)
    (sparse : ∀ j∉P, (P.filter fun v => A v j=a).card ≤ 1)
    (same : ∀ u, ∀ v∉P, ∀ w∉P, A u v=a → A u w=a → A v w=a)
    (two : ∀ u∉P, ∀ v∉P, ∀ w∉P, A u v=a ∨ A u w=a ∨ A v w=a)
    (large : ∃ i, 3<(lows A a i).card)
    (i k : Fin n) (hi : A i i=1) (hik : A i k=a) :
    ∃ Q : Finset (Fin n), 3<Q.card ∧ (∀ v∈Q, lows A a v=Q) ∧
      (∀ v∉Q, (lows A a v).card ≤ 3) ∧ ∃ v∉Q, (lows A a v).Nonempty := by
  classical
  have sy (u v) : A u v=A v u := (congrFun (congrFun ha.1 u) v).symm
  let D := lows A a
  let C := fun v => D v \ P
  have inC (v w) : w∈C v ↔ A v w=a ∧ w∉P := by simp [C,D]
  have cc (v) : ∀ j∈C v, ∀ l∈C v, A j l=a := by
    intro j hj l hl
    obtain ⟨vj,jp⟩ := (inC v j).mp hj
    obtain ⟨vl,lp⟩ := (inC v l).mp hl
    exact same v j jp l lp vj vl
  have np (j) (hj : j∈P) (l) (h : A j l=a) : l∉P := fun hl =>
    hu.ne (h.symm.trans (pp j hj l hl))
  have high (v) (hv : 3<(D v).card) : v∉P ∧ D v=C v := by
    have vp : v∉P := by
      intro hp
      have eq : D v=C v := by
        ext l; rw [inC];exact ⟨fun h => ⟨mem_lows.mp h,np v hp l (mem_lows.mp h)⟩,fun h => mem_lows.mpr h.1⟩
      rw [eq] at hv
      obtain ⟨l,hl⟩ := Finset.card_pos.mp (by omega : 0<(C v).card)
      have t := tiny _ (cc v) v l ((mem v).mp hp) hl ((inC v l).mp hl).1
      omega
    refine ⟨vp,?_⟩
    have is : (D v ∩ P).card≤1 := by
      apply le_trans _ (sparse v vp)
      apply Finset.card_le_card; intro j hj
      obtain ⟨h,hp⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_filter.mpr ⟨hp,(sy j v).trans (mem_lows.mp h)⟩
    have big : 3≤(C v).card := by
      have e := Finset.card_sdiff_add_card_inter (D v) P
      unfold C;omega
    have vc := (inC v v).mpr ⟨(ep v v).resolve_right (fun h => vp ((mem v).mpr h)),vp⟩
    have pure (j) (hj : j∈P) (l) (hl : l∈C v) (h : A j l=a) : False := by
      have t := tiny _ (cc v) j l ((mem j).mp hj) hl h
      omega
    ext j;rw [inC]
    exact ⟨fun h => ⟨mem_lows.mp h,fun hj => pure j hj v vc ((sy j v).trans (mem_lows.mp h))⟩,
      fun h => mem_lows.mpr h.1⟩
  have closed (v) (hv : 3<(D v).card) (w) (hw : w∈D v) : D w=D v := by
    obtain ⟨vp,eq⟩ := high v hv
    have sub : D v ⊆ D w := by
      intro j hj
      exact mem_lows.mpr (cc v w (eq ▸ hw) j (eq ▸ hj))
    obtain ⟨wp,ew⟩ := high w (hv.trans_le (Finset.card_le_card sub))
    apply Finset.Subset.antisymm _ sub
    intro l hl
    have lp := ((inC w l).mp (ew ▸ hl)).2
    exact mem_lows.mpr (same w v vp l lp ((sy w v).trans (mem_lows.mp hw)) (mem_lows.mp hl))
  have ip := (mem i).mpr hi
  have kp := np i ip k hik
  have avoid (v) (hv : 3<(D v).card) (h : A v k=a) : False := by
    have e := closed v hv k (mem_lows.mpr h)
    have ki : i∈D k := mem_lows.mpr ((sy k i).trans hik)
    rw [e,(high v hv).2] at ki
    exact ((inC _ _).mp ki).2 ip
  obtain ⟨v,hv⟩ := large
  refine ⟨D v,hv,closed v hv,?_,i,?_,k,mem_lows.mpr hik⟩
  · intro w hw
    by_contra! bad
    rcases two v (high v hv).1 w (high w bad).1 k kp with h|h|h
    · exact hw (mem_lows.mpr h)
    · exact avoid v hv h
    · exact avoid w bad h
  · rw [(high v hv).2,inC]
    exact fun h => h.2 ip

end
end IntervalSpread
end

/-! ## Sharp Isolated -/
section
namespace IntervalSpread.Residual
open NLA.Statements.SP08 Matrix
noncomputable section
variable {n : ℕ}
variable {d : ℕ}
theorem deg_mass_bound (R : Fin n → Finset (Fin n)) (hs : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (hd : ∀ i, (R i).card ≤ d) (x : Fin n → ℝ) (hx : ∀ i, 0≤x i) :
    mass R x ≤ (d:ℝ) * ∑ i,x i := by
  classical
  have eq : mass R x = ∑ i, ∑ j ∈ R i, x i := by
    have e (i) : R i = Finset.univ.filter (fun j => j ∈ R i) := by ext; simp
    unfold mass
    simp only [show ∀ i, ∑ j∈R i,x j = ∑ j, if j∈R i then x j else 0 from
      fun i => by rw [← Finset.sum_filter,← e]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [show ∀ j, (if i∈R j then x i else 0) = if j∈R i then x i else 0 from
      fun j => by by_cases h : i∈R j <;> simp [h,←hs j i]]
    rw [← Finset.sum_filter,← e]
  rw [eq,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (hx i)

variable {Q : Finset (Fin n)} {R : Fin n → Finset (Fin n)} {b : ℝ}

theorem deg_top {α : ℝ} {x : Fin n → ℝ} (hb : 0<b) (ha : 0<α)
    (hq : (d:ℝ)<Q.card) (hs : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (hd : ∀ i, (R i).card ≤ d) (he : ∀ i∈Q, R i = ∅)
    (h : rows Q R b α x) (hx : ∀ i, 0≤x i) (hx' : 0 < ∑ j,x j) :
    poly n b Q.card α ≤ -(b*deg R) := by
  have m0 (i) : 0≤∑ j∈R i,x j := Finset.sum_nonneg (fun j _ => hx j)
  have m := deg_mass_bound R hs hd _ m0
  have hM : 0≤ mass R x := Finset.sum_nonneg (fun i _ => m0 i)
  change mass R _ ≤ (d:ℝ) * mass R x at m
  have g := mass_sum R (u:=x) (r:=-α) (c:=-(∑ j,x j)) (t:=b) (by
    intro i j hj
    have nj : j∉Q := fun hq' => by
      have ht := (hs i j).mp hj
      rw [he j hq'] at ht
      exact Finset.notMem_empty _ ht
    rw [neg_mul,h j,if_neg nj,zero_add]; linarith)
  have base : deg R*(∑ j,x j) ≤ (α+b*Q.card)*mass R x := by
    nlinarith only [g,mul_le_mul_of_nonneg_left m hb.le,
      mul_le_mul_of_nonneg_left hq.le (mul_nonneg hb.le hM)]
  apply (mul_le_mul_iff_of_pos_right hx').mp
  rw [(sums h he).2]
  nlinarith only [mul_le_mul_of_nonneg_left base hb.le]

theorem deg_bottom {β : ℝ} {x : Fin n → ℝ} (hb : 0<b) (hβ : d*b<β)
    (hq : (d:ℝ)<Q.card) (hs : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (hd : ∀ i, (R i).card ≤ d) (he : ∀ i∈Q, R i = ∅)
    (h : rows Q R b (-β) x) (hx : x≠0) :
    (β-d*b)*|poly n b Q.card (-β)| ≤ b*deg R*|b*Q.card-β| := by
  let u := fun i => |x i|
  let S := ∑ j,x j
  have hp : 0<β := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb.le]
  have m0 (i) : 0≤∑ j∈R i,u j := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have m := deg_mass_bound R hs hd _ m0
  have hM : 0≤ mass R u := Finset.sum_nonneg (fun i _ => m0 i)
  change mass R _ ≤ (d:ℝ) * mass R u at m
  have row (i) : |∑ j∈R i,x j| ≤ ∑ j∈R i,u j := Finset.abs_sum_le_sum_abs _ _
  have g := mass_sum R (u:=u) (r:=β) (c:=|S|) (t:=b) (by
    intro i j hj
    have nj : j∉Q := fun hq' => by
      have ht := (hs i j).mp hj
      rw [he j hq'] at ht
      exact Finset.notMem_empty _ ht
    have eq := congrArg abs (h j)
    rw [if_neg nj,zero_add,abs_mul,abs_neg,abs_of_pos hp] at eq
    unfold u
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (row j) hb.le))
  have bound : (β-d*b)*mass R u ≤ deg R*|S| := by
    nlinarith only [g,mul_le_mul_of_nonneg_left m hb.le]
  have absM : |mass R x| ≤ mass R u :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => row i))
  have ns : 0 < |S| := by
    by_contra! bad
    have zero := abs_nonpos_iff.mp bad
    rw [zero,abs_zero,mul_zero] at bound
    have mz := le_antisymm (nonpos_of_mul_nonpos_right bound (by linarith : 0<β-d*b)) hM
    rw [mz] at absM
    have t := (sums h he).1
    change (-β-n)*S = _ at t
    rw [zero,mul_zero,abs_nonpos_iff.mp absM,add_zero] at t
    have qz : (∑ j∈Q,x j)=0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left (by linarith))).resolve_left (by linarith)
    apply hx
    ext i
    have rz : (∑ j∈R i,x j)=0 := abs_nonpos_iff.mp ((row i).trans
      ((Finset.single_le_sum (f:=fun k => ∑ j∈R k,u j) (fun k _ => m0 k)
        (Finset.mem_univ i)).trans mz.le))
    have hh := h i
    change -β*x i=S-_ at hh
    rw [zero,qz,ite_self,rz] at hh
    simp only [Pi.zero_apply]
    exact (mul_eq_zero.mp (show -β*x i=0 by simpa using hh)).resolve_left (by linarith)
  have t := congrArg abs (sums h he).2
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hb,show -β+b*Q.card=b*Q.card-β by ring] at t
  apply (mul_le_mul_iff_of_pos_right ns).mp
  rw [mul_assoc,show |poly n b Q.card (-β)| * |S|=_ from t]
  have bd := (mul_le_mul_of_nonneg_left absM (sub_nonneg.mpr hβ.le)).trans bound
  nlinarith only [mul_le_mul_of_nonneg_left bd (mul_nonneg hb.le (abs_nonneg (b*Q.card-β)))]

end
end IntervalSpread.Residual
end

/-! ## Degree Three -/
section
namespace IntervalSpread.Residual
open NLA.Statements.SP08 Matrix
noncomputable section
variable {n : ℕ} {R : Fin n → Finset (Fin n)} {b : ℝ}

theorem star_size (hs : ∀ i j, j ∈ R i ↔ i ∈ R j) (i : Fin n)
    (hi : 3 ≤ (R i).card) : 5 ≤ deg R := by
  classical
  let T := (R i).erase i
  have m : 2 ≤ T.card := by
    unfold T
    by_cases h : i ∈ R i
    · have eq := Finset.card_erase_add_one h
      omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have sm : (T.card:ℝ) ≤ ∑ j ∈ T, ((R j).card:ℝ) := by
    have H (j) (hj : j∈T) : 1 ≤ ((R j).card:ℝ) := by
      have hh := Finset.card_pos.mpr (show (R j).Nonempty from
        ⟨i,(hs i j).mp (Finset.mem_erase.mp hj).2⟩)
      exact_mod_cast hh
    simpa using Finset.sum_le_sum H
  have aux := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => ((R j).card:ℝ))
    (Finset.subset_univ (insert i T)) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_insert (show i∉T by simp [T])] at aux
  unfold deg
  linarith only [sm,aux,show (3:ℝ)≤(R i).card by exact_mod_cast hi,
    show (2:ℝ)≤T.card by exact_mod_cast m]

theorem large_row {d : ℕ} {β : ℝ} {x : Fin n → ℝ} (hb : 0<b) (hβ : d*b<β)
    (hs : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (h : ∀ i, -β*x i = (∑ j,x j)-b*∑ j∈R i,x j) (hx : ∑ i,(x i)^2=1) :
    ∃ i, d<(R i).card := by
  by_contra! hd
  have m := deg_mass_bound R hs hd _ (fun i => sq_nonneg (x i))
  rw [hx] at m
  have aux (i) : 2*x i*(∑ j∈R i,x j) ≤ d*(x i)^2 + ∑ j∈R i,(x j)^2 := by
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ j∈R i,((x i)^2+(x j)^2))
    · exact Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (x i-x j)])
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (sq_nonneg _)) le_rfl
  have aux' (i) : 2*(∑ j,x j)*x i + 2*β*(x i)^2 ≤ b*(d*(x i)^2 + ∑ j∈R i,(x j)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left (aux i) hb.le,congrArg (fun t => t*x i) (h i)]
  have U := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => aux' i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hx] at U
  unfold mass at m
  nlinarith only [U,mul_le_mul_of_nonneg_left m hb.le,hβ,sq_nonneg (∑ i,x i)]

theorem local_walks (hr : ∀ i j, j∈R i ↔ i∈R j)
    (hd : ∀ i,(R i).card ≤ 3) (r k : Fin n) (rr : r∉R r) (rk : k∈R r) (kk : k∈R k)
    (loop : ∀ j, 3≤(R j).card → j∈R j)
    (cl : ∀ i j l, j∈R i → l∈R i → j∈R j → l∈R l → l∈R j)
    (D : deg R < 12) :
    ∀ i, ∑ j∈R i,(R j).card ≤ 8 := by
  classical
  have d11 : ∑ j, (R j).card < 12 := by
    unfold deg at D
    exact_mod_cast D
  have local8 (i) : ∑ j∈R i, (R j).card ≤ 8 := by
    by_contra! bad
    have big : 3 ≤ (R i).card := by
      have h := Finset.sum_le_sum (s:=R i) (fun j _ => hd j)
      rw [Finset.sum_const,smul_eq_mul] at h
      omega
    have full (j) (hj : j∈R i) : j∈R j := by
      apply loop
      have h := Finset.sum_le_sum (s:=(R i).erase j) (fun l _ => hd l)
      rw [Finset.sum_const,smul_eq_mul] at h
      have eq := Finset.card_erase_add_one hj
      have e := Finset.sum_erase_add (R i) (fun l => (R l).card) hj
      have := hd i
      omega
    have ri : r∉R i := fun h => rr (full _ h)
    have kr := (hr r k).mp rk
    have ki : k∉R i := by
      intro h
      have sub : insert r (R i) ⊆ R k := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact kr
        · exact cl i k l h hl kk (full l hl)
      have c := (Finset.card_le_card sub).trans (hd k)
      rw [Finset.card_insert_of_notMem ri] at c
      omega
    have ne : r≠k := fun h => rr (h.symm ▸ rk)
    have dr : 1≤(R r).card := Finset.card_pos.mpr ⟨k,rk⟩
    have dk : 2≤(R k).card := by
      have h := Finset.card_le_card (show ({r,k} : Finset (Fin n)) ⊆ R k by
        intro l hl
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl
        · exact kr
        · exact kk)
      rwa [Finset.card_pair ne] at h
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => (R j).card)
      (Finset.subset_univ (insert r (insert k (R i)))) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simp [ri,ne] : r∉insert k (R i)),Finset.sum_insert ki] at h
    omega
  exact local8

theorem walks_two (hr : ∀ i j, j∈R i ↔ i∈R j)
    (hd : ∀ i,(R i).card ≤ 3) (r k : Fin n) (rr : r∉R r) (rk : k∈R r) (kk : k∈R k)
    (loop : ∀ j, 3≤(R j).card → j∈R j)
    (cl : ∀ i j l, j∈R i → l∈R i → j∈R j → l∈R l → l∈R j)
    (D : deg R < 12) (G : Fin n → ℝ) (hg : ∑ i,G i^2=1) :
    ∑ i,(∑ j∈R i,G j)^2 ≤ 8 := by
  classical
  have local8 := local_walks hr hd r k rr rk kk loop cl D
  have rev : (∑ i, ∑ j∈R i, ((R i).card:ℝ)*G j^2) =
      ∑ j, ∑ i∈R j, ((R i).card:ℝ)*G j^2 := by
    have ex (i) (f : Fin n → ℝ) : ∑ j∈R i,f j = ∑ j, if j∈R i then f j else 0 := by
      rw [←Finset.sum_filter,show Finset.univ.filter (fun j => j∈R i) = R i by ext; simp]
    simp_rw [ex]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases e : j∈R i <;> simp [e,←hr i j]
  calc
    _ ≤ ∑ i, ∑ j∈R i, ((R i).card:ℝ)*G j^2 := by
      apply Finset.sum_le_sum; intro i _
      rw [←Finset.mul_sum]
      exact sq_sum_le_card_mul_sum_sq
    _ = _ := rev
    _ ≤ ∑ j, 8*G j^2 := by
      apply Finset.sum_le_sum; intro j _
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast local8 j) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,hg,mul_one]

theorem star_six (hs : ∀ i j, j ∈ R i ↔ i ∈ R j) (i : Fin n)
    (hi : 3 ≤ (R i).card)
    (sp : i∈R i → ((R i).filter fun j => j∉R j).card ≤ 1) : 6 ≤ deg R := by
  classical
  let T := (R i).erase i
  have base (j) (hj : j∈T) : 1 ≤ (R j).card :=
    Finset.card_pos.mpr ⟨i,(hs i j).mp (Finset.mem_erase.mp hj).2⟩
  have sm : 3 ≤ ∑ j∈T, (R j).card := by
    by_cases ii : i∈R i
    · have eq := Finset.card_erase_add_one ii
      change T.card+1=_ at eq
      obtain ⟨j,hj,jj⟩ : ∃ j∈T, j∈R j := by
        by_contra! h
        have sub : T ⊆ (R i).filter fun j => j∉R j := fun j hj =>
          Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hj).2,h j hj⟩
        have := (Finset.card_le_card sub).trans (sp ii)
        omega
      have ij := (hs i j).mp (Finset.mem_erase.mp hj).2
      have two : 1 < (R j).card := by
        have h := Finset.card_le_card (show ({j,i} : Finset (Fin n)) ⊆ R j by intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu; rcases hu with rfl|rfl;exact jj;exact ij)
        rw [Finset.card_pair (Finset.mem_erase.mp hj).1] at h
        exact h
      have h := Finset.sum_lt_sum base ⟨j,hj,two⟩
      simp at h
      omega
    · have eq : T.card=(R i).card := congrArg Finset.card (Finset.erase_eq_of_notMem ii)
      have h := Finset.sum_le_sum base
      simp at h
      omega
  have aux := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => (R j).card)
    (Finset.subset_univ (insert i T)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (show i∉T by simp [T])] at aux
  unfold deg
  exact_mod_cast (show 6≤∑ j,(R j).card by omega)

set_option maxHeartbeats 900000 in
theorem degree_gt_three {α β : ℝ} {F G : Fin n → ℝ} (hn : 18≤n)
    (r k : Fin n) (rr : r∉R r) (rk : k∈R r) (kk : k∈R k)
    (loop : ∀ j, 3≤(R j).card → j∈R j)
    (cl : ∀ i j l, j∈R i → l∈R i → j∈R j → l∈R l → l∈R j)
    (hb : 9/20≤b) (hu : b≤1)
    (hr : ∀ i j, j∈R i ↔ i∈R j)
    (hf : ∀ i, 0≤F i) (sf : 0 < ∑ i,F i) (hg : ∑ i,(G i)^2=1)
    (ha : 0<α) (han : α≤n)
    (ef : ∀ i, α*F i = (∑ j,F j)-b*∑ j∈R i,F j)
    (eg : ∀ i, -β*G i = (∑ j,G j)-b*∑ j∈R i,G j)
    (hs : 2*(n:ℝ)*(n*(1+b/8+3*b^2/128)-(α+β))≤b)
    (gain : n=18 → 18+b*(227/100+2*b/5)≤α+β) :
    ∃ i, 3<(R i).card := by
  classical
  have N : (18:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have bp : 0<b := by linarith
  have t : (n:ℝ)+b*(49/20+9/100*(n-18))≤α+β := by
    by_cases eq : n=18
    · have h := gain eq
      subst n
      push_cast
      nlinarith only [h,mul_le_mul_of_nonneg_left hb bp.le]
    have hN : (19:ℝ)≤n := by exact_mod_cast (show 19≤n by omega)
    have u : (n:ℝ)+b*(271/2000*n-1/38)≤α+β := by
      apply (mul_le_mul_iff_of_pos_left np).mp
      nlinarith only [hs,mul_le_mul_of_nonneg_left hb (mul_nonneg bp.le (sq_nonneg (n:ℝ))),
        mul_nonneg bp.le (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_right hN bp.le]
    nlinarith only [u,bp,mul_le_mul_of_nonneg_right hN bp.le]
  have b2 : (2:ℕ)*b<β := by
    push_cast
    nlinarith only [han,t,bp,mul_le_mul_of_nonneg_right N bp.le]
  obtain ⟨i,hi⟩ := large_row bp b2 hr eg hg
  have D := star_size hr i hi
  by_contra! hd
  have m0 (i) : 0≤∑ j∈R i,F j := Finset.sum_nonneg (fun j _ => hf j)
  have m := deg_mass_bound R hr hd _ m0
  have hm : 0 ≤ mass R F := Finset.sum_nonneg (fun i _ => m0 i)
  change mass R _ ≤ (↑(3:ℕ):ℝ)*mass R F at m
  push_cast at m
  have g := mass_sum R (u:=F) (r:=-α) (c:=-(∑ j,F j)) (t:=b) (by
    intro i j hj
    rw [neg_mul,ef j]; linarith)
  have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => ef i)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at tot
  have e : ((n:ℝ)-α)*(∑ j,F j)=b*mass R F := by unfold mass; linarith only [tot]
  have base : deg R*(∑ j,F j) ≤ ((n:ℝ)+3)*mass R F := by
    nlinarith only [g,mul_le_mul_of_nonneg_left m bp.le,mul_le_mul_of_nonneg_right han hm,
      mul_le_mul_of_nonneg_right hu hm]
  have top : deg R*b ≤ ((n:ℝ)+3)*(n-α) := by
    apply (mul_le_mul_iff_of_pos_right sf).mp
    nlinarith only [mul_le_mul_of_nonneg_left base bp.le,congrArg (fun v => ((n:ℝ)+3)*v) e]
  have top5 := (mul_le_mul_of_nonneg_right D bp.le).trans top
  have b2' : (8/3:ℝ)*b<β := by
    apply (mul_lt_mul_iff_of_pos_left (show 0<(n:ℝ)+3 by linarith)).mp
    nlinarith only [top5,mul_le_mul_of_nonneg_right t (by linarith : 0≤(n:ℝ)+3),
      mul_nonneg bp.le (sq_nonneg ((n:ℝ)-18)),mul_le_mul_of_nonneg_right N bp.le,bp]
  have rowsq (i) : 6*β*G i^2+6*(∑ j,G j)*G i ≤ b*(9*G i^2+(R i).card) := by
    have aux := Finset.sum_le_sum (s:=R i) (fun j _ => show 6*G i*G j ≤
        9*G i^2*G j^2+1 by nlinarith only [sq_nonneg (3*G i*G j-1)])
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one] at aux
    have one : ∑ j∈R i,G j^2 ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => sq_nonneg (G j))).trans_eq hg
    nlinarith only [mul_le_mul_of_nonneg_left aux bp.le,
      mul_le_mul_of_nonneg_left one (mul_nonneg bp.le (sq_nonneg (G i))),
      congrArg (fun x : ℝ => x*G i) (eg i)]
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rowsq i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hg] at summed
  have d7 : 7 < deg R := by
    apply (mul_lt_mul_iff_of_pos_right bp).mp
    unfold deg
    nlinarith only [summed,b2',sq_nonneg (∑ j,G j)]
  have d8 : 8≤deg R := by
    unfold deg at *
    have d : 7 < ∑ j, (R j).card := by exact_mod_cast d7
    exact_mod_cast (show 8≤∑ j, (R j).card by omega)
  have top8 := (mul_le_mul_of_nonneg_right d8 bp.le).trans top
  have b8 : (283/100:ℝ)*b<β := by
    apply (mul_lt_mul_iff_of_pos_left (show 0<(n:ℝ)+3 by linarith)).mp
    nlinarith only [top8,mul_le_mul_of_nonneg_right t (by linarith : 0≤(n:ℝ)+3),
      mul_nonneg bp.le (sq_nonneg ((n:ℝ)-18)),mul_le_mul_of_nonneg_right N bp.le,bp]
  by_cases ten : 12≤deg R
  · have top10 := (mul_le_mul_of_nonneg_right ten bp.le).trans top
    have b3 : (3:ℕ)*b<β := by
      push_cast
      apply (mul_lt_mul_iff_of_pos_left (show 0<(n:ℝ)+3 by linarith)).mp
      nlinarith only [top10,mul_le_mul_of_nonneg_right t (by linarith : 0≤(n:ℝ)+3),
        mul_nonneg bp.le (sq_nonneg ((n:ℝ)-18)),mul_le_mul_of_nonneg_right N bp.le,bp]
    obtain ⟨j,hj⟩ := large_row bp b3 hr eg hg
    exact hj.not_ge (hd j)
  have walks := walks_two hr hd r k rr rk kk loop cl (lt_of_not_ge ten) G hg
  have aux (i) : 2*(283/100)*β*G i^2 + 2*(283/100)*(∑ j,G j)*G i ≤
      b*((283/100)^2*G i^2+(∑ j∈R i,G j)^2) := by
    nlinarith only [mul_nonneg bp.le (sq_nonneg ((283/100)*G i-∑ j∈R i,G j)),
      congrArg (fun t : ℝ => t*G i) (eg i)]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => aux i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hg] at total
  nlinarith only [b8,total,mul_le_mul_of_nonneg_left walks bp.le,bp,sq_nonneg (∑ j,G j)]

theorem gain18 {b : ℝ} (hb : 9/20≤b) (hu : b≤1) (q : ℝ) :
    18+b*(227/100+2*b/5) ≤ Real.sqrt (candSq 18 5 (1-b)) ∧
    0 < (1-b/4)*q^2 - 9*q + 6 - 27 + 18*(227/100+2*b/5) := by
  constructor
  case right =>
    nlinarith only [hb,hu,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (q-360/71)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (q-6))]
  apply Real.le_sqrt_of_sq_le
  unfold candSq
  push_cast
  have pos : 0≤b := by linarith
  have p := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)
  have u : 0 ≤ 80+25*b-36*(227/100+2*b/5)-b*(227/100+2*b/5)^2 := by
    nlinarith only [hb,hu,p,mul_nonneg pos p]
  nlinarith only [mul_nonneg pos u]

theorem three_clearance {n b q d D α β : ℝ} (hn : 19≤n ∨ n=18) (blo : 9/20≤b) (hb : 0<b) (hu : b≤1)
    (hd : d≤3) (hdD : d≤2 ∨ 6≤D) (hd0 : 0<D)
    (hs : 2*n*(n*(1+b/8+3*b^2/128)-(α+β))≤b)
    (gain : n=18 → 18+b*(227/100+2*b/5)≤α+β)
    (ht : poly n b q α ≤ -(b*D)) : b*(q+d)<2*β := by
  rcases hn with hn|eq
  case inr =>
    subst n
    have h1 := (gain18 blo hu q).2
    have h2 : 0 < (1-b/4)*q^2 - 9*q + D - 9*d + 18*(227/100+2*b/5) := by
      rcases hdD with h|h <;> linarith
    unfold poly at ht
    nlinarith only [ht,sq_nonneg (18-α-b*q/2),mul_pos hb h2,gain rfl]
  have pos : 0<n := by linarith
  have rem : 0 < n^2/16 - n*d/2 + D - 1/2+n^2/500 := by
    rcases hdD with low|big
    · nlinarith only [hd0,hn,sq_nonneg (n-19),mul_le_mul_of_nonneg_left low pos.le]
    · nlinarith only [big,hn,sq_nonneg (n-19),mul_le_mul_of_nonneg_left hd pos.le]
  have sq : n^2/500 ≤ (1-b/4)*q^2 - n*q/2 + n^2*(1/16+3*b/128) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (q-20*n/71)),
      mul_nonneg (sub_nonneg.mpr blo) (sq_nonneg (q-n/3)),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg n),
      mul_nonneg (sub_nonneg.mpr blo) (sq_nonneg n)]
  have top : b*((1-b/4)*q^2+D) ≤ n*(n-α) := by
    unfold poly at ht
    nlinarith only [ht,sq_nonneg (n-α-b*q/2)]
  apply (mul_lt_mul_iff_of_pos_left pos).mp
  nlinarith only [top,hs,mul_pos hb ((by linarith only [sq,rem] : 0 < (1-b/4)*q^2 - n*q/2 + n^2*(1/16+3*b/128)+(n^2/16-n*d/2+D-1/2)))]

theorem three_compare {n b q d D α β : ℝ} (hn : 19≤n ∨ n=18) (blo : 9/20≤b) (hb : 0<b) (hu : b≤1)
    (hd : d≤3) (hdD : d≤2 ∨ 6≤D) (hd0 : 0<D) (hq : d<q) (hD : 0<D)
    (hs : 2*n*(n*(1+b/8+3*b^2/128)-(α+β))≤b)
    (gain : n=18 → 18+b*(227/100+2*b/5)≤α+β)
    (ht : poly n b q α ≤ -(b*D))
    (hl : (β-d*b)*|poly n b q (-β)| ≤ b*D*|b*q-β|) :
    (α+β)^2 < n^2+2*b*n*q-b*(4-b)*q^2 := by
  have large := three_clearance hn blo hb hu hd hdD hd0 hs gain ht
  have abslt : |b*q-β| < β-d*b := by
    rw [abs_lt]
    constructor <;> nlinarith only [large,mul_lt_mul_of_pos_left hq hb]
  have gap : 0 < β-d*b := (abs_nonneg _).trans_lt abslt
  have h : poly n b q (-β) < b*D := by
    apply lt_of_le_of_lt (le_abs_self _)
    apply (mul_lt_mul_iff_of_pos_left gap).mp
    rw [mul_comm (β-d*b) (b*D)]
    exact hl.trans_lt (mul_lt_mul_of_pos_left abslt (mul_pos hb hD))
  unfold poly at h ht
  nlinarith only [h,ht,sq_nonneg (α-β-n+b*q)]

end
end IntervalSpread.Residual

namespace IntervalSpread
open Matrix NLA.Statements.SP08
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
noncomputable section
theorem isolated_three (sym : A.IsSymm) (ep : ∀ i j, A i j=a ∨ A i j=1)
    (ha : 0<a) (hu : a<1) (blo : 9/20≤1-a) (hn : 18≤n)
    {α β : ℝ} {F G : Fin n → ℝ} (ef : A *ᵥ F=α • F) (eg : A *ᵥ G=(-β) • G)
    (hf : ∀ i, 0≤F i) (sf : 0 < ∑ j,F j) (ng : G≠0)
    (ha0 : 0<α) (han : α≤n) (hs : 2*(n:ℝ)*(n*(1+(1-a)/8+3*(1-a)^2/128)-(α+β))≤1-a)
    (gain : n=18 → 18+(1-a)*(227/100+2*(1-a)/5)≤α+β)
    (Q : Finset (Fin n)) (hq : 3<Q.card)
    (pure : ∀ i∈Q, lows A a i=Q)
    (small : ∀ i∉Q, (lows A a i).card ≤ 3)
    (sparse : ∀ v, A v v=a → ((lows A a v).filter fun j => A j j=1).card ≤ 1)
    (nonempty : ∃ i∉Q, (lows A a i).Nonempty) :
    (α+β)^2 < candSq n Q.card a := by
  classical
  have hb := sub_pos.mpr hu
  have hN : (19:ℝ)≤n ∨ (n:ℝ)=18 := by exact_mod_cast (show 19≤n ∨ n=18 by omega)
  have g18 : (n:ℝ)=18 → 18+(1-a)*(227/100+2*(1-a)/5)≤α+β :=
    fun e => gain (by exact_mod_cast e)
  let R := fun i => if i∈Q then ∅ else lows A a i
  have he (i) (hi : i∈Q) : R i=∅ := if_pos hi
  have hd3 (i) : (R i).card≤3 := by
    by_cases hi : i∈Q
    · simp [he i hi]
    · simpa [R,hi] using small i hi
  have rev (i j) (h : j∈R i) : i∈R j := by
    have ni : i∉Q := fun hi => by simp [he i hi] at h
    have lij : A i j=a := by simpa [R,ni] using h
    have lji : A j i=a := (congrFun (congrFun sym i) j : A j i=A i j).trans lij
    have nj : j∉Q := fun hj => ni ((pure j hj) ▸ (mem_lows.mpr lji : i∈lows A a j))
    simp [R,nj,lji]
  have sy (i j) : j∈R i ↔ i∈R j := ⟨rev i j,rev j i⟩
  have e {x : Fin n → ℝ} {r : ℝ} (h : A *ᵥ x=r • x) : Residual.rows Q R (1-a) r x := by
    intro i
    rw [low_equation ep h i]
    by_cases hi : i∈Q
    · rw [pure i hi,if_pos hi,he i hi,Finset.sum_empty,add_zero]
    · simp [R,hi]
  obtain ⟨i,ni,ii⟩ := nonempty
  have dp : 0<Residual.deg R := by
    apply Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [show R i=lows A a i from if_neg ni]
    exact_mod_cast Finset.card_pos.mpr ii
  obtain ⟨d,hd,hd3',ds⟩ : ∃ d : ℕ, (∀ i,(R i).card≤d) ∧ d≤3 ∧ (d≤2 ∨ 6≤Residual.deg R) := by
    by_cases h : ∀ i,(R i).card≤2
    · exact ⟨2,h,by decide,Or.inl le_rfl⟩
    push_neg at h
    obtain ⟨v,hv⟩ := h
    refine ⟨3,hd3,le_rfl,Or.inr (Residual.star_six sy v hv ?_)⟩
    intro vv
    have nv : v∉Q := fun h => by simp [he v h] at vv
    have av : A v v=a := by simpa [R,nv] using vv
    apply le_trans _ (sparse v av)
    apply Finset.card_le_card
    intro j hj
    obtain ⟨jv,jj⟩ := Finset.mem_filter.mp hj
    have vj := rev v j jv
    have nj : j∉Q := fun h => by simp [he j h] at vj
    exact Finset.mem_filter.mpr ⟨by simpa [R,nv] using jv,
      (ep j j).resolve_left (by simpa [R,nj] using jj)⟩
  have hq' : (d:ℝ)<Q.card := by exact_mod_cast hd3'.trans_lt hq
  have d4 : (d:ℝ)≤3 := by exact_mod_cast hd3'
  have hD : (d:ℝ)≤2 ∨ 6≤Residual.deg R := ds.imp_left (fun h => by exact_mod_cast h)
  have ht := Residual.deg_top hb ha0 hq' sy hd he (e ef) hf sf
  have large := Residual.three_clearance hN blo hb (by linarith) d4 hD dp hs g18 ht
  have hβ : d*(1-a)<β := by nlinarith only [large,mul_lt_mul_of_pos_left hq' hb]
  have H := Residual.three_compare hN blo hb (by linarith) d4 hD dp hq' dp hs g18 ht
    (Residual.deg_bottom hb hβ hq' sy hd he (e eg) ng)
  unfold candSq
  convert H using 1 <;> ring

end
end IntervalSpread
end
