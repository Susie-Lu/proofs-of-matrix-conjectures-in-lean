import FastCover

open RightSpread.WordFlow

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
/-! # Real affine interpolation of the rational endpoint caps -/
section
namespace IntervalSpread.WordFlow.Fast
open Matrix NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1200000

theorem convex_spread {n : ℕ} (hn : 0<n) {A M N : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) (hm : M.IsHermitian) (hN : N.IsHermitian)
    {t U V : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (line : ∀ i j, A i j = (1-t)*M i j+t*N i j)
    (m : spread M ≤ U) (p : spread N ≤ V) :
    spread A ≤ (1-t)*U+t*V := by
  have eq : A=(1-t) • M + t • N := by ext i j; exact line i j
  have form (z : Fin n → ℝ) : quadratic A z =
      (1-t)*quadratic M z+t*quadratic N z := by
    rw [eq]
    simp only [quadratic,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  obtain ⟨low,high⟩ := spectrum_extremes hn ha
  obtain ⟨u,hu,eu⟩ := unit_eigenvector ha high
  obtain ⟨v,hv,ev⟩ := unit_eigenvector ha low
  have uu := form u
  have vv := form v
  rw [quadratic_eigen eu,hu,mul_one] at uu
  rw [quadratic_eigen ev,hv,mul_one] at vv
  have le {X : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (h : X.IsHermitian)
      (cap : spread X ≤ R) : quadratic X u-quadratic X v ≤ R := by
    have ub := (rayleigh_bounds h u).2
    have lb := (rayleigh_bounds h v).1
    rw [hu,mul_one] at ub
    rw [hv,mul_one] at lb
    unfold spread at cap
    linarith only [cap,ub,lb]
  unfold spread
  linarith only [uu,vv,mul_le_mul_of_nonneg_left (le hN p) ht,
    mul_le_mul_of_nonneg_left (le hm m) (sub_nonneg.mpr ht1)]

def CheckQuad (p q r l h : ℝ) :=
  0 < p*l^2+q*l+r ∧ 0 < p*h^2+q*h+r ∧
    (p ≤ 0 ∨ 0 ≤ 2*p*l+q ∨ 2*p*h+q ≤ 0 ∨ q^2 < 4*p*r)

theorem quad_pos {p q r l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (lt : l < h)
    (z : CheckQuad p q r l h) : 0 < p*x^2+q*x+r := by
  obtain ⟨L,H,s⟩ := z
  by_cases a : p≤0
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr lt)).mp
    have g := mul_nonneg (neg_nonneg.mpr a) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
    rcases hl.eq_or_lt with e|e
    · rw [←e]; exact mul_pos (sub_pos.mpr lt) L
    linarith only [mul_nonneg (sub_nonneg.mpr lt.le) g,mul_nonneg (sub_nonneg.mpr hh) L.le,mul_pos (sub_pos.mpr e) H]
  have A := lt_of_not_ge a
  rcases s with s|s|s|s
  · exact (a s).elim
  · linarith only [L,mul_nonneg (sub_nonneg.mpr hl) s,mul_nonneg A.le (sq_nonneg (x-l))]
  · linarith only [H,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) s,
      mul_nonneg A.le (sq_nonneg (x-h))]
  · apply (mul_pos_iff_of_pos_left A).mp
    linarith only [s,sq_nonneg (2*p*x+q)]

def Wins (n : ℕ) (b : ℝ) :=
  ∀ k : ℕ, IsBestSize n k (1-b) → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm →
    (∀ i j, A i j = 1-b ∨ A i j = 1) → OrderedWords A → ¬NoMixed (1-b) A →
    spread A < Real.sqrt (candSq n k (1-b))

theorem band {n : ℕ} {l h U V b : ℝ} (j : ℕ) (d m : ℝ)
    (left : Cap n l U) (right : Cap n h V)
    (ok : 0<n ∧ j≤n ∧ 0<l ∧ l<h ∧ h≤1 ∧ U=m+d*l ∧ V=m+d*h ∧
      CheckQuad ((j:ℝ)^2-d^2) (2*n*(j:ℝ)-4*(j:ℝ)^2-2*m*d) ((n:ℝ)^2-m^2) l h)
    (bl : l≤b) (bh : b≤h) : Wins n b := by
  obtain ⟨hn,hj,pl,lt,hh,e,f,q⟩ := ok
  intro k hk A sym ends word mixed
  have hb := pl.trans_le bl
  obtain ⟨i,j',E,X,Y,enc⟩ := ordered_word_encoding sym ends word
  have mix := encoded_hasYX hb.ne' E X Y enc mixed
  let M (a : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1-a/b*(1-A i j)
  have family (a : ℝ) (ha : 0<a) : Family (M a) a := by
    have sm : (M a).IsSymm := by
      ext i j
      change 1-a/b*(1-A j i)=1-a/b*(1-A i j)
      rw [sym.apply i j]
    have mem : EntryInterval (1-a) (M a) := by
      refine ⟨sm,fun i j => ?_⟩
      change 1-a/b*(1-A i j) ∈ Set.Icc _ _
      rcases ends i j with eq|eq
      · rw [eq,sub_sub_cancel,div_mul_cancel₀ _ hb.ne']
        exact ⟨le_rfl,by linarith⟩
      · simp [eq,ha.le]
    refine ⟨mem,i,j',E,X,Y,encoded_paired E X Y ?_,mix⟩
    ext i j
    have eq := congrFun (congrFun enc i) j
    simp only [M,submatrix_apply,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at eq ⊢
    rw [eq]
    field_simp
    ring
  let t := (b-l)/(h-l)
  have den := sub_pos.mpr lt
  have tl : 0 ≤ t := div_nonneg (sub_nonneg.mpr bl) den.le
  have th : t ≤ 1 := (div_le_one den).mpr (by linarith)
  have line (i j) : A i j = (1-t)*M l i j+t*M h i j := by
    simp only [M,of_apply,t]
    field_simp
    ring
  have L := family l pl
  have H := family h (pl.trans lt)
  have u := convex_spread hn sym L.1.1 H.1.1 tl th line (left _ L) (right _ H)
  have eq : (1-t)*U+t*V=m+d*b := by
    rw [e,f]; unfold t; field_simp; ring
  rw [eq] at u
  have pos := quad_pos bl bh lt q
  have g : (m+d*b)^2 < candSq n j (1-b) := by
    unfold candSq
    linarith only [pos]
  have v := g.trans_le (hk.2 j hj)
  exact u.trans_lt (Real.lt_sqrt_of_sq_lt v)

theorem from_wins {n k : ℕ} {a : ℝ} (pub : PublishedInputs) (hl : 0<a) (hu : a≤43/50)
    (hn : 2≤n) (hk : IsBestSize n k a) (w : Wins n (1-a)) : ExactAtSize n k a := by
  have h : a<1 := by linarith
  apply exact_of_single (by linarith) h hn hk
  intro A ha hm
  obtain ⟨p,r⟩ := best_interior (by linarith : -1<a) h hn hk
  have le := hm _ (cand_mem h.le n k)
  rw [candidate_value h p r] at le
  have gap : 0 < spread A := by
    have f := hk.2 0 (by omega)
    have t : 0 < (n:ℝ) := by positivity
    apply lt_of_lt_of_le _ le
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (by simpa [candSq] using pow_pos t 2) f
  apply single_of_noMixed hl h hn hk ha hm
  by_contra bad
  have o := orderedWords_of_max hn hl h ha hm
  unfold Wins at w
  rw [sub_sub_cancel] at w
  exact (w k hk A ha.1 (pub.2 a hl hu n hn A ha hm) o bad).not_ge le

end
end IntervalSpread.WordFlow.Fast
end
