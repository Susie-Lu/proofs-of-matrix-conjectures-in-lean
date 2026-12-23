import MomentBounds

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
open IntervalSpreadNeg (SideForm side_of_spectrum Forbids exclude_groups group_rule plane_pd mixed_det_pattern)
open SP08Neg (boxMatrix box_hermitian box_mulVec defect)

/-! # Principal submatrices, sparsity and the two anchor counts -/

/-! ## Sparse Neighborhood -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem not_all_low {a t : ℝ} {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : EntryInterval a A) (hend : ∀ i j, A i j=a ∨ A i j=1)
    {f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (orth : f ⬝ᵥ g=0)
    (one : ∀ i j, A i j=1 ↔ 0<f i*f j-g i*g j)
    (low : ∀ i j, A i j=a ↔ f i*f j-g i*g j<0)
    (P : Finset (Fin n)) (large : ∀ i∈P, |g i|<f i)
    (clique : ∀ i∈P, ∀ j∈P, A i j=1) (outside : ∀ k∉P, A k k=a)
    (pc : p≤P.card) (hp : 0<p) (hpos : SideForm A 1 ((1-a)*t)) (B0 : 0 < (1-a)*t)
    (face : Forbids !![1,a,1;a,a,1;1,1,a] ![p,1,1] 1 ((1-a)*t))
    (k : Fin n) (hk : k∉P) (allLow : ∀ j∈P, A j k=a) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hp.trans_le pc)
  have same (j) (hj : j∈P) : 0 < g j*g k := by
    linarith only [(low j k).mp (allLow j hj),mul_nonneg (hf j) (hf k)]
  obtain ⟨l,hl⟩ : ∃ l, g l*g k<0 := by
    by_contra! hall
    have pos := Finset.sum_pos' (s := Finset.univ)
      (fun j _ => mul_nonneg (hf j) (hall j))
      ⟨i,Finset.mem_univ _,mul_pos ((abs_nonneg _).trans_lt (large i hi)) (same i hi)⟩
    simp only [← mul_assoc,← Finset.sum_mul] at pos
    change 0 < (f ⬝ᵥ g)*g k at pos
    rw [orth,zero_mul] at pos; exact (lt_irrefl _ pos)
  have hlP : l∉P := fun h => (not_lt_of_ge (same l h).le) hl
  have hkl : k≠l := by rintro rfl; nlinarith only [hl,sq_nonneg (g k)]
  have high {u v : Fin n} (h : g u*g v<0) : A u v=1 :=
    (one u v).mpr (by linarith only [h,mul_nonneg (hf u) (hf v)])
  have toL (j) (hj : j∈P) : A j l=1 := by
    apply high
    apply neg_of_mul_neg_left (b := (g k)^2) _ (sq_nonneg _)
    nlinarith only [mul_neg_of_pos_of_neg (same j hj) hl]
  apply group_rule ha.1 B0.le hpos P {k} {l} face hp (by decide) (by decide) pc (by simp) (by simp)
    (by simpa using hk) (by simpa using hlP) (by simpa using hkl) clique
  all_goals simp only [Finset.mem_singleton,forall_eq,forall_eq_apply_imp_iff]
  all_goals first | exact allLow | exact toL | exact outside k hk | exact outside l hlP |
    exact high (by rwa [mul_comm])

end
end IntervalSpread
end

/-! ## Full Rows -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

open Classical in
theorem many_full_rows {n : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : a<1) (ep : ∀ i j, A i j=a ∨ A i j=1)
    {F G : Fin n → ℝ} (hF : ∀ i, 0≤F i)
    (one : ∀ i j, A i j=1 ↔ 0<F i*F j-G i*G j)
    (low : ∀ i j, A i j=a ↔ F i*F j-G i*G j<0)
    (P : Finset (Fin n)) (clique : ∀ i∈P, ∀ j∈P, A i j=1)
    (sparse : ∀ j∉P, (P.filter fun v => A v j=a).card ≤ 1) :
    P.card ≤ (P.filter (fun i => ∀ j, A i j=1)).card + 2 := by
  classical
  let B := P.filter (fun i => ∀ j, A i j=1)
  let S := P\B
  have witness (i) (hi : i∈S) : ∃ k, k∉P ∧ A i k=a := by
    obtain ⟨ip,ib⟩ := Finset.mem_sdiff.mp hi
    have h : ¬∀ j, A i j=1 := fun hh => ib (Finset.mem_filter.mpr ⟨ip,hh⟩)
    push_neg at h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun kp => hk (clique i ip k kp),(ep i k).resolve_right hk⟩
  have uniq {i j} (hi : i∈S) (hj : j∈S) (sg : 0<G i ↔ 0<G j) : i=j := by
    by_contra ij
    obtain ⟨k,kp,ik⟩ := witness i hi
    obtain ⟨l,lp,jl⟩ := witness j hj
    have cross {u v z} (up : u∈S) (vp : v∈S) (zp : z∉P) (huz : A u z=a) (uv : u≠v) : A v z=1 := by
      apply (ep v z).resolve_left
      intro hz
      exact uv ((Finset.card_le_one.mp (sparse z zp)) _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp up).1,huz⟩)
        _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp vp).1,hz⟩))
    have il := (one i l).1 (cross hj hi lp jl (Ne.symm ij))
    have jk := (one j k).1 (cross hi hj kp ik ij)
    have e1 : F i*F k<G i*G k := by linarith only [(low i k).1 ik]
    have e2 : F j*F l<G j*G l := by linarith only [(low j l).1 jl]
    have s1 := (mul_nonneg (hF i) (hF k)).trans_lt e1
    have s2 := (mul_nonneg (hF j) (hF l)).trans_lt e2
    have signs : 0≤G i*G l ∧ 0≤G j*G k := by
      rcases mul_pos_iff.mp s1 with h|h <;> rcases mul_pos_iff.mp s2 with h'|h'
      · exact ⟨(mul_pos h.1 h'.2).le,(mul_pos h'.1 h.2).le⟩
      · exact (not_lt_of_ge (sg.mp h.1).le h'.1).elim
      · exact (not_lt_of_ge (sg.mpr h'.1).le h.1).elim
      · exact ⟨(mul_pos_of_neg_of_neg h.1 h'.2).le,(mul_pos_of_neg_of_neg h'.1 h.2).le⟩
    have lower := mul_lt_mul'' e1 e2 (mul_nonneg (hF i) (hF k)) (mul_nonneg (hF j) (hF l))
    have upper := mul_le_mul (sub_pos.mp il).le (sub_pos.mp jk).le signs.2 (mul_nonneg (hF i) (hF l))
    nlinarith only [lower,upper]
  let T := S.filter fun i => 0<G i
  have tc : T.card≤1 := Finset.card_le_one.mpr (fun i hi j hj =>
    uniq (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      (iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
  have neg {i} (hi : i∈S\T) : ¬0<G i := fun h =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
  have nc : (S\T).card≤1 := Finset.card_le_one.mpr (fun i hi j hj =>
    uniq (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 (iff_of_false (neg hi) (neg hj)))
  have e := Finset.card_sdiff_add_card_eq_card (show T⊆S from Finset.filter_subset _ _)
  have e' := Finset.card_sdiff_add_card_eq_card (show B⊆P from Finset.filter_subset _ _)
  change P.card≤B.card+2
  change S.card+B.card=P.card at e'
  omega

end
end IntervalSpread
end

/-! ## Four Groups -/
section
namespace IntervalSpread
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem four_rule {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsSymm) {a s w σ β : ℝ} (hβ : 0≤β) (hside : SideForm A σ β)
    (P Q : Finset (Fin n)) (i k : Fin n) {p q : ℕ}
    (cert : Forbids !![1,1,1,1;1,a,s,w;1,s,1,a;1,w,a,a] ![p,q,1,1] σ β)
    (hp : 0<p) (hq : 0<q) (pc : p≤P.card) (qc : q≤Q.card)
    (dPQ : Disjoint P Q) (iP : i∉P) (kP : k∉P) (iQ : i∉Q) (kQ : k∉Q) (ik : i≠k)
    (PP : ∀ v∈P, ∀ u∈P, A v u=1) (PQ : ∀ v∈P, ∀ u∈Q, A v u=1)
    (PI : ∀ v∈P, A v i=1) (PK : ∀ v∈P, A v k=1)
    (QQ : ∀ v∈Q, ∀ u∈Q, A v u=a) (QI : ∀ v∈Q, A v i=s) (QK : ∀ v∈Q, A v k=w)
    (II : A i i=1) (IK : A i k=a) (KK : A k k=a) : False := by
  have sym (u v) : A u v=A v u := (congrFun (congrFun ha u) v).symm
  apply exclude_groups hβ hside (fun j => by fin_cases j <;> first | assumption | exact Nat.zero_lt_one) cert ![P,Q,{i},{k}]
    (fun j => by fin_cases j <;> first | assumption | simp)
  · have dPI : Disjoint P {i} := by simpa using iP
    have dPK : Disjoint P {k} := by simpa using kP
    have dQI : Disjoint Q {i} := by simpa using iQ
    have dQK : Disjoint Q {k} := by simpa using kQ
    have dIK : Disjoint ({i} : Finset _) {k} := by simpa using ik
    intro u v huv; fin_cases u <;> fin_cases v
    all_goals first | exact (huv rfl).elim | assumption | apply Disjoint.symm; assumption
  · have pi (x) (hx : x∈P) (y : Fin n) (hy : y∈({i} : Finset _)) : A x y=1 := by simp only [Finset.mem_singleton] at hy; subst y; exact PI x hx
    have pk (x) (hx : x∈P) (y : Fin n) (hy : y∈({k} : Finset _)) : A x y=1 := by simp only [Finset.mem_singleton] at hy; subst y; exact PK x hx
    have qi (x) (hx : x∈Q) (y : Fin n) (hy : y∈({i} : Finset _)) : A x y=s := by simp only [Finset.mem_singleton] at hy; subst y; exact QI x hx
    have qk (x) (hx : x∈Q) (y : Fin n) (hy : y∈({k} : Finset _)) : A x y=w := by simp only [Finset.mem_singleton] at hy; subst y; exact QK x hx
    have ii : ∀ x ∈ ({i} : Finset _), ∀ y∈({i} : Finset _), A x y=1 := by simpa using II
    have ik' : ∀ x ∈ ({i} : Finset _), ∀ y∈({k} : Finset _), A x y=a := by simpa using IK
    have kk : ∀ x ∈ ({k} : Finset _), ∀ y∈({k} : Finset _), A x y=a := by simpa using KK
    intro u v x y hx hy; fin_cases u <;> fin_cases v
    all_goals first | exact PP _ hx _ hy | exact PQ _ hx _ hy | exact pi _ hx _ hy | exact pk _ hx _ hy |
      exact QQ _ hx _ hy | exact qi _ hx _ hy | exact qk _ hx _ hy | exact ii _ hx _ hy | exact ik' _ hx _ hy |
      exact kk _ hx _ hy | exact (sym x y).trans (PQ _ hy _ hx) | exact (sym x y).trans (pi _ hy _ hx) |
      exact (sym x y).trans (pk _ hy _ hx) | exact (sym x y).trans (qi _ hy _ hx) |
      exact (sym x y).trans (qk _ hy _ hx) | exact (sym x y).trans (ik' _ hy _ hx)

end
end IntervalSpread
end

/-! ## Two Anchor -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem mixed_plane {a : ℝ} (ha : 0≤a) (hu : a<1) :
    Forbids !![1,1,1,1;1,a,1,a;1,1,1,a;1,a,a,a] ![5,1,1,1] 1 ((1-a)*(19/25)) := by
  refine ⟨!![1,-7;0,5;0,11;0,-9],?_⟩
  intro x y hn
  have hh : 0 < (106*x+133*y)^2+ (5*1847:ℝ)*y^2 := by
    rcases hn with h|h
    · by_cases hy : y=0
      · rw [hy]; nlinarith only [sq_pos_of_ne_zero h]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hy))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero h))
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  nlinarith only [mul_pos (sub_pos.mpr hu) hh, mul_nonneg ha (sq_nonneg x)]

theorem two_plane {a : ℝ} (ha : 0≤a) (hu : a<1) :
    Forbids !![1,1,1;1,a,a;1,a,1] ![5,3,1] 1 ((1-a)*(19/25)) := by
  refine ⟨!![1,-1;0,-4;0,5],?_⟩
  intro x y hn
  have h : 0 < x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  nlinarith only [mul_pos (sub_pos.mpr hu) h,mul_nonneg ha (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg y)]

theorem two_clique {a : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : EntryInterval a A) (h0 : 0≤a) (hu : a<1)
    (ep : ∀ i j, A i j=a ∨ A i j=1) (pos : SideForm A 1 ((1-a)*(19/25)))
    (B C : Finset (Fin n)) (hb : ∀ i∈B, ∀ j, A i j=1) (bc : 5≤B.card)
    (hc : ∀ i∈C, ∀ j∈C, A i j=a) (i k : Fin n) (hi : A i i=1) (hk : k∈C)
    (hik : A i k=a) : C.card ≤ 2 := by
  have sy (u v) : A u v=A v u := (congrFun (congrFun ha.1 u) v).symm
  have ib : i∉B := fun h => hu.ne (hik.symm.trans (hb i h k))
  have ic : i∉C := fun h => hu.ne ((hc i h i h).symm.trans hi)
  have db : Disjoint B C := Finset.disjoint_left.mpr (fun v vb vc =>
    hu.ne ((hc v vc v vc).symm.trans (hb v vb v)))
  have kb : k∉B := fun h => Finset.disjoint_left.mp db h hk
  have ik : i≠k := fun h => ic (h.symm ▸ hk)
  have hpos : 0≤(1-a)*(19/25) := by linarith
  have low (v) (hv : v∈C) : A v i=a := by
    rcases eq_or_ne v k with rfl | h
    · exact (sy _ _).trans hik
    apply (ep v i).resolve_right; intro bad
    have vb : v∉B := fun h => Finset.disjoint_left.mp db h hv
    have iv : i≠v := fun h => ic (h.symm ▸ hv)
    apply four_rule ha.1 hpos pos B {v} i k (mixed_plane h0 hu) (by decide) (by decide)
      bc (by simp) (by simpa using vb) ib kb (by simpa using iv) (by simpa using h.symm) ik
      (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) (fun u h => hb u h i)
      (fun u h => hb u h k) _ _ _ hi hik (hc k hk k hk)
    · simpa using hc v hv v hv
    · simpa using bad
    · simpa using hc v hv k hk
  by_contra! bad
  apply group_rule ha.1 hpos pos B C {i} (two_plane h0 hu) (by decide) (by decide)
    (by decide) bc (by omega) (by simp) db (by simpa using ib) (by simpa using ic)
    (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) hc
  · simpa using low
  · simpa using hi

end
end IntervalSpread
end

/-! ## Two Anchor -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem mixed_plane_four {a : ℝ} (ha : 0≤a) (hu : a<1) :
    Forbids !![1,1,1,1;1,a,1,a;1,1,1,a;1,a,a,a] ![4,1,1,1] 1 ((1-a)*(7/10)) := by
  refine ⟨!![1,-7;0,5;0,11;0,-9],?_⟩
  intro x y hn
  have hh : 0 < x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  nlinarith only [mul_pos (sub_pos.mpr hu) hh, mul_nonneg ha (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg (x+2*y)),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg y)]

theorem two_plane_four {a : ℝ} (ha : 0≤a) (hu : a<1) :
    Forbids !![1,1,1;1,a,a;1,a,1] ![4,3,1] 1 ((1-a)*(7/10)) := by
  refine ⟨!![1,-1;0,-4;0,5],?_⟩
  intro x y hn
  have h : 0 < x^2+y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  nlinarith only [mul_pos (sub_pos.mpr hu) h,mul_nonneg ha (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg y)]

theorem two_clique_four {a : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : EntryInterval a A) (h0 : 0≤a) (hu : a<1)
    (ep : ∀ i j, A i j=a ∨ A i j=1) (pos : SideForm A 1 ((1-a)*(7/10)))
    (B C : Finset (Fin n)) (hb : ∀ i∈B, ∀ j, A i j=1) (bc : 4≤B.card)
    (hc : ∀ i∈C, ∀ j∈C, A i j=a) (i k : Fin n) (hi : A i i=1) (hk : k∈C)
    (hik : A i k=a) : C.card ≤ 2 := by
  have sy (u v) : A u v=A v u := (congrFun (congrFun ha.1 u) v).symm
  have ib : i∉B := fun h => hu.ne (hik.symm.trans (hb i h k))
  have ic : i∉C := fun h => hu.ne ((hc i h i h).symm.trans hi)
  have db : Disjoint B C := Finset.disjoint_left.mpr (fun v vb vc =>
    hu.ne ((hc v vc v vc).symm.trans (hb v vb v)))
  have kb : k∉B := fun h => Finset.disjoint_left.mp db h hk
  have ik : i≠k := fun h => ic (h.symm ▸ hk)
  have hpos : 0≤(1-a)*(7/10) := by linarith
  have low (v) (hv : v∈C) : A v i=a := by
    rcases eq_or_ne v k with rfl | h
    · exact (sy _ _).trans hik
    apply (ep v i).resolve_right; intro bad
    have vb : v∉B := fun h => Finset.disjoint_left.mp db h hv
    have iv : i≠v := fun h => ic (h.symm ▸ hv)
    apply four_rule ha.1 hpos pos B {v} i k (mixed_plane_four h0 hu) (by decide) (by decide)
      bc (by simp) (by simpa using vb) ib kb (by simpa using iv) (by simpa using h.symm) ik
      (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) (fun u h => hb u h i)
      (fun u h => hb u h k) _ _ _ hi hik (hc k hk k hk)
    · simpa using hc v hv v hv
    · simpa using bad
    · simpa using hc v hv k hk
  by_contra! bad
  apply group_rule ha.1 hpos pos B C {i} (two_plane_four h0 hu) (by decide) (by decide)
    (by decide) bc (by omega) (by simp) db (by simpa using ib) (by simpa using ic)
    (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) (fun u h j _ => hb u h j) hc
  · simpa using low
  · simpa using hi

end
end IntervalSpread
end

/-! ## Sparse Seven -/
section
namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section
theorem sparse_seven {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a t : ℝ}
    (ha : A.IsSymm) (h0 : 0≤a) (hu : a<1) (ht : 0<t) (ht' : t≤19/25)
    (hend : ∀ i j, A i j=a ∨ A i j=1) (P : Finset (Fin n)) (pc : 7 ≤ P.card ∨ (6 ≤ P.card ∧ t≤7/10))
    (hpos : SideForm A 1 ((1-a)*t))
    (clique : ∀ i∈P, ∀ j∈P, A i j=1) (k : Fin n) (hk : k∉P) (hkk : A k k=a)
    (never : ¬∀ j∈P, A j k=a) : (P.filter (fun j => A j k=a)).card ≤ 1 := by
  classical
  let V := P.filter (fun i => A i k=a)
  let U := P \ V
  have vv (i) (hi : i∈V) : i∈P ∧ A i k=a := Finset.mem_filter.mp hi
  have uu (i) (hi : i∈U) : i∈P ∧ A i k=1 := by
    obtain ⟨hi,hv⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,(hend i k).resolve_left (fun h => hv (Finset.mem_filter.mpr ⟨hi,h⟩))⟩
  have dis : Disjoint U V := Finset.disjoint_left.mpr (fun i hi hv => (Finset.mem_sdiff.mp hi).2 hv)
  have du : Disjoint U {k} := by simpa using fun h => hk (uu k h).1
  have dv : Disjoint V {k} := by simpa using fun h => hk (vv k h).1
  have cc : U.card+V.card=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  push_neg at never
  obtain ⟨i,hi,hh⟩ := never
  have ub : 0<U.card := Finset.card_pos.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun h => hh (vv i h).2⟩⟩
  change V.card ≤ 1
  by_contra! bad
  have vb : 0<V.card := by omega
  have urow (i) (hi : i∈U) : ∀ j∈({k} : Finset _), A i j=1 := by simpa using (uu i hi).2
  have vrow (i) (hi : i∈V) : ∀ j∈({k} : Finset _), A i j=a := by simpa using (vv i hi).2
  have kk : ∀ i∈({k} : Finset _), ∀ j∈({k} : Finset _), A i j=a := by simpa using hkk

  let b := 1-a
  have b0 : 0<b := sub_pos.mpr hu
  have B0 := mul_pos b0 ht
  have B1 : b*t<1 := by dsimp [b]; nlinarith only [ht',mul_nonneg h0 ht.le]
  have u1 : 1 ≤ (U.card:ℝ) := by exact_mod_cast ub
  have v2 : 2 ≤ (V.card:ℝ) := by exact_mod_cast bad
  have t2 := pow_le_pow_left₀ ht.le ht' 2
  have det : 0 < b*t*(a-b*t)*((U.card:ℝ)+V.card-b*t)+b^2*U.card*V.card-b*t*(U.card+a^2*V.card) := by
    have core : 0 < (U.card:ℝ)*V.card-(t+t^2)*U.card+(a*t-t^2)*V.card-t^2*(a-b*t) := by
      rcases pc with h|⟨h,h7⟩
      · have uv : 7 ≤ (U.card:ℝ)+V.card := by exact_mod_cast (show 7≤U.card+V.card by omega)
        nlinarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr v2),
          mul_nonneg (show 0≤2-t-t^2-2/5 by linarith only [ht',t2]) (Nat.cast_nonneg (α:=ℝ) U.card),
          mul_nonneg (show 0≤1-t^2-2/5 by linarith only [t2]) (Nat.cast_nonneg (α:=ℝ) V.card),
          mul_nonneg (mul_nonneg h0 ht.le) (Nat.cast_nonneg (α:=ℝ) V.card),
          mul_nonneg (sq_nonneg t) (by linarith : 0≤1-a),
          mul_nonneg (sq_nonneg t) B0.le, t2,uv]
      have uv : 6 ≤ (U.card:ℝ)+V.card := by exact_mod_cast (show 6≤U.card+V.card by omega)
      have t2 := pow_le_pow_left₀ ht.le h7 2
      nlinarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr v2),
        mul_nonneg (show 0≤2-t-t^2-1/2 by linarith only [h7,t2]) (Nat.cast_nonneg (α:=ℝ) U.card),
        mul_nonneg (show 0≤1-t^2-1/2 by linarith only [t2]) (Nat.cast_nonneg (α:=ℝ) V.card),
        mul_nonneg (mul_nonneg h0 ht.le) (Nat.cast_nonneg (α:=ℝ) V.card),
        mul_nonneg (sq_nonneg t) (by linarith : 0≤1-a),
        mul_nonneg (sq_nonneg t) B0.le, t2,uv]
    convert mul_pos (sq_pos_of_pos b0) core using 1 <;> dsimp [b] <;> ring
  exact group_rule ha B0.le hpos U V {k} (mixed_det_pattern ub vb B0 B1 (by simpa only [b] using det))
    ub vb (by decide) le_rfl le_rfl (by simp) dis du dv
    (fun i hi j hj => clique i (uu i hi).1 j (uu j hj).1)
    (fun i hi j hj => clique i (uu i hi).1 j (vv j hj).1) urow
    (fun i hi j hj => clique i (vv i hi).1 j (vv j hj).1) vrow kk
end
end IntervalSpread
end

/-! ## Parameters21 -/
section
namespace IntervalSpread
open Matrix
noncomputable section

/-- Use the clique sum as the first coordinate, with outside coordinates 13 and 8. -/
theorem face_seven {a t : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : a < 1)
    (ht : 0 ≤ t) (hp : 0 < p)
    (hx : 9*((1-a)*t) < p)
    (hy : (9/8:ℝ)*t*(13*a+8)^2 < (144+169*a-233*t)*p) :
    Forbids !![1,a,1;a,a,1;1,1,a] ![p,1,1] 1 ((1-a)*t) := by
  refine ⟨!![1,-(13*a+8);0,13;0,8],?_⟩
  intro x y hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  let v := (13*a+8)*y
  have norm : (x-v)^2 ≤ 9*x^2+(9/8)*v^2 := by nlinarith [sq_nonneg (8*x+v)]
  have E := mul_le_mul_of_nonneg_left norm (mul_nonneg (sub_nonneg.mpr hb.le) ht)
  have cx : 0 < (p:ℝ)-9*((1-a)*t) := sub_pos.mpr hx
  have cy := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hy)
  have pos : 0 < ((p:ℝ)-9*((1-a)*t))*x^2 +
      ((1-a)*((144+169*a-233*t)*p-(9/8)*t*(13*a+8)^2))*y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos cx (sq_pos_of_ne_zero h)) (mul_nonneg cy.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg cx.le (sq_nonneg _)) (mul_pos cy (sq_pos_of_ne_zero h))
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three]
  field_simp [pp.ne']
  dsimp [v] at E
  nlinarith only [pos,E]

theorem round21 {n k : ℕ} {a M : ℝ} (ha : 0<a)
    (hm : (3+a)*M=1) (rr : |(k:ℝ)-M*n|≤1/2) :
    |(k:ℝ)-M*n| ≤ min 1 (2/3+2*(n:ℝ)*a/9)/2 := by
  rcases le_total 1 (2/3+2*(n:ℝ)*a/9) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  have hm0 : 0<M := pos_of_mul_pos_right (hm.symm ▸ zero_lt_one) (by linarith : 0≤3+a)
  have hm1 : M≤1/3 := by nlinarith only [hm,mul_pos ha hm0]
  have delta : 0 ≤ (n:ℝ)-3*M*n := by
    nlinarith only [mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg (α:=ℝ) n)]
  have diff : (n:ℝ)-3*M*n ≤ n*a/3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ha.le),
      congrArg (fun t : ℝ => t*n) hm]
  rcases h.eq_or_lt with eq|lt
  · linarith
  have hi : 3*k<n+2 := by exact_mod_cast (show (3:ℝ)*k<n+2 by linarith [(abs_le.mp rr).2])
  have lo : n<3*k+2 := by exact_mod_cast (show (n:ℝ)<3*k+2 by linarith [(abs_le.mp rr).1])
  have hi' : (3:ℝ)*k≤n+1 := by exact_mod_cast (show 3*k≤n+1 by omega)
  have lo' : (n:ℝ)≤3*k+1 := by exact_mod_cast (show n≤3*k+1 by omega)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1200000
theorem anchors21 {n p : ℕ} {a t : ℝ} (hl : 0<a) (hu : a≤11/20) (hn : 19≤n)
    (ht : 0<t) (hf : t≤49/80+13/50*a)
    (par : (a≤3/10 ∧ t≤(49/80+13/50*a)*(2/3+2*(n:ℝ)*a/9) ∧
      2*(n:ℝ)/3-t*Real.sqrt n-24/5 ≤ p ∧ 7≤p) ∨ (3/10≤a ∧ 7≤p)) :
    7≤p ∧ Forbids !![1,a,1;a,a,1;1,1,a] ![p,1,1] 1 ((1-a)*t) := by
  have N : (19:ℝ) ≤ n := by exact_mod_cast hn
  have n0 := Nat.cast_nonneg (α:=ℝ) n
  have sq : Real.sqrt n ≤ ((n:ℝ)+25)/10 := by
    nlinarith only [sq_nonneg (Real.sqrt (n:ℝ)-5),Real.sq_sqrt n0]
  have f7 : t≤19/25 := by linarith
  have pp : 7≤p ∧ (a≤1/14 → 5*(n:ℝ)/16 ≤ p) := by
    rcases par with ⟨al,r,hc,p7⟩|⟨al,hc⟩
    · have t1 : t≤1381/2000 := by linarith
      have pl : 2*(n:ℝ)/3-1381/2000*((n:ℝ)+25)/10-24/5 ≤ p := by
        nlinarith only [hc,mul_le_mul t1 sq (Real.sqrt_nonneg _) (by norm_num)]
      refine ⟨p7,fun _ => ?_⟩
      by_cases h : n≤22
      · linarith only [show (7:ℝ)≤p by exact_mod_cast p7,show (n:ℝ)≤22 by exact_mod_cast h]
      · linarith only [pl,show (23:ℝ)≤n by exact_mod_cast (by omega : 23≤n)]
    · exact ⟨hc,by intro h;linarith⟩
  have pl : (7:ℝ)≤p := by exact_mod_cast pp.1
  refine ⟨pp.1,face_seven hl.le (by linarith) ht.le (by omega) ?_ ?_⟩
  · nlinarith only [pl,f7,mul_pos hl ht]
  have D : 0≤144+169*a-233*t := by linarith
  rcases le_total a (1/14) with al|al
  · have p5 := pp.2 al
    obtain ⟨_,r,_⟩ := par.resolve_right (by rintro ⟨h,_⟩; linarith)
    have fr : 144+169*a-233*t ≥ 103/80+5421/50*a+26*(1/3-2*(n:ℝ)*a/9) := by
      rcases le_total (1/3) (2*(n:ℝ)*a/9) with hh|hh
      · linarith
      · nlinarith only [r,hh,mul_le_mul_of_nonneg_left hh hl.le]
    have bnd : (103/80)*(n:ℝ)+16263/100 ≤ (n:ℝ)*(144+169*a-233*t) := by
      have u : 0≤144+169*a-233*t-(103/80+5421/50*a) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right N u,fr,u]
    have sq1 := pow_le_pow_left₀ (by linarith : 0≤13*a+8) (by linarith : 13*a+8≤125/14) 2
    nlinarith only [mul_le_mul_of_nonneg_right p5 D,bnd,N,al,hf,mul_le_mul_of_nonneg_left sq1 ht.le]
  · have aa := mul_le_mul_of_nonneg_left hu hl.le
    have aaa := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
    have tf := mul_le_mul_of_nonneg_right hf (sq_nonneg (13*a+8))
    nlinarith only [mul_le_mul_of_nonneg_right pl D,tf,hf,al,aa,aaa]

end
end IntervalSpread
end
