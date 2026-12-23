import TailInputs

/-!
Foundations. Rayleigh quotients; the candidate `B_{n,k}(a)` with its exact spread (`candidate_value`) and
its rank; attainment of the maximum (`interval_attains`); the best block sizes and their interiority
(`best_interior`); the ordering of a maximizer's rows (`orderedWords_of_max`); the mixed / no-mixed
dichotomy (`NoMixed`, `single_of_noMixed`) that the top-level argument turns on; and the exact statement at one
size from single-block maximizers (`ExactAtSize`, `exact_of_single`), used on both sides of `a = 0`.
-/

-- module FlowTime
section
noncomputable section

def RightSpread.WordFlow.costFactor (r t : ℝ) := r^2*t^2*(2-t)+r*t*(2-t)^2+2*(1-t)^2

open RightSpread.WordFlow

theorem RightSpread.WordFlow.duration_id (r t h : ℝ) (hp : 1+r*t ≠ 0) (hs : 1-t ≠ 0) :
    let U := 1/(1+r*t)
    let V := 1/(1-t)
    let u := U-r*h
    let v := V+h
    ((u+r*v)*u*v-v-r*u) * ((1+r*t)^2*(1-t)^2) =
      r*(r+1)*(t^2-t*costFactor r t*h-(1-t)*(1+r*t)*(r*t+(1-t))*h^2) := by
  dsimp [costFactor]
  field_simp
  ring

theorem RightSpread.WordFlow.speed_id (r t h : ℝ) (hp : 1+r*t ≠ 0) (hs : 1-t ≠ 0) :
    let U := 1/(1+r*t)
    let V := 1/(1-t)
    let u := U-r*h
    let v := V+h
    ((1-u^2)*(V^2-1)-(v^2-1)*(1-U^2)) * ((1+r*t)^2*(1-t)^2) =
        r*t*h*(r+1)*(2*t-costFactor r t*h) := by
  dsimp [costFactor]
  field_simp
  ring

/-- On the sheet-zero region m ≥ L, the X derivative of the X-then-Y
    time is at most one. The temporal parameters t and h are scaled by η. -/
theorem RightSpread.WordFlow.canonical_speed (r t h : ℝ) (hr : 0 < r) (ht : 0 < t) (ht1 : t < 1)
    (hh : 0 ≤ h) (hu : 0 < 1/(1+r*t)-r*h)
    (hm : 1/(1+r*t)-r*h + r*(1/(1-t)+h) ≥
      1/(1/(1+r*t)-r*h) + r/(1/(1-t)+h)) :
    (1-(1/(1+r*t)-r*h)^2)*((1/(1-t))^2-1) ≥
      ((1/(1-t)+h)^2-1)*(1-(1/(1+r*t))^2) := by
  let U := 1/(1+r*t)
  let V := 1/(1-t)
  let u := U-r*h
  let v := V+h
  have hs := sub_pos.mpr ht1
  have hp : 0 < 1+r*t := by positivity
  have hv : 0 < v := add_pos_of_pos_of_nonneg (one_div_pos.mpr hs) hh
  change 0 < u at hu
  change 1/u+r/v ≤ u+r*v at hm
  have he : 0 ≤ (u+r*v)*u*v-v-r*u := by
    have hh' := mul_le_mul_of_nonneg_right hm (mul_pos hu hv).le
    have eq : (1/u+r/v)*(u*v)=v+r*u := by field_simp
    rw [eq] at hh'
    linarith only [hh',mul_assoc (u+r*v) u v]
  have id := duration_id r t h hp.ne' hs.ne'
  change ((u+r*v)*u*v-v-r*u)*_ = _ at id
  have hd : 0 < (1+r*t)^2*(1-t)^2 := by positivity
  have band := (mul_nonneg he hd.le).trans_eq id
  have posR : 0 < r*(r+1) := by positivity
  have inside := nonneg_of_mul_nonneg_right band posR
  have last : 0 ≤ (1-t)*(1+r*t)*(r*t+(1-t))*h^2 := by positivity
  have mid : 0 ≤ t*(t-costFactor r t*h) := by nlinarith only [inside,last]
  have width := nonneg_of_mul_nonneg_right mid ht
  have nonneg : 0 ≤ r*t*h*(r+1)*(2*t-costFactor r t*h) :=
    mul_nonneg (by positivity) (by linarith)
  have id' := speed_id r t h hp.ne' hs.ne'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg.trans_eq id'.symm) hd)

end
end

-- module Rayleigh
section
-- The Rayleigh basics are proved once, in `TailInputs` (`SP08Inputs`); `RightCore` keeps the names.
namespace RightCore
export SP08Inputs (normSq quadratic normSq_eq quadratic_order quadratic_scalar rayleigh_bounds unit_eigenvector
  spectrum_extremes quadratic_eigen positive_top)
end RightCore
end

-- module Candidate
section
open NLA.Statements.SP08 Matrix Polynomial
noncomputable section
theorem RightSpread.candidate_rank {n k : ℕ} {a : ℝ} (ha : a < 1) (hk : 0 < k) (hkn : k < n) :
    Matrix.rank (candidate n k a) = 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![a,1;1,1]
  let t : Fin n → Fin 2 := fun i => if i.val < k then 0 else 1
  let pick : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨k, hkn⟩]
  have hB : B.rank = 2 := Matrix.rank_of_det_ne_zero (by simpa [B, Matrix.det_fin_two, sub_ne_zero] using ha.ne)
  have he : (candidate n k a : Matrix (Fin n) (Fin n) ℝ) = B.submatrix t t := by
    ext i j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [candidate, submatrix, t, B, hi, hj]
  have hp (i : Fin 2) : t (pick i) = i := by fin_cases i <;> simp [pick,t,hk]
  rw [he]
  apply Eq.trans _ hB
  apply le_antisymm (B.rank_submatrix_le t t)
  have hh := (B.submatrix t t).rank_submatrix_le pick pick
  simp only [submatrix_submatrix, Function.comp_def, hp] at hh
  exact hh

theorem RightSpread.extreme_roots {n} {A : Matrix (Fin n) (Fin n) ℝ} {lo hi : ℝ}
    (hl : lo ∈ spectrum ℝ A) (hh : hi ∈ spectrum ℝ A)
    (hb : ∀ z ∈ spectrum ℝ A, lo ≤ z ∧ z ≤ hi) : spread A = hi-lo := by
  have h1 : IsGreatest (spectrum ℝ A) hi := ⟨hh, fun _ hz => (hb _ hz).2⟩
  have h2 : IsLeast (spectrum ℝ A) lo := ⟨hl, fun _ hz => (hb _ hz).1⟩
  rw [spread, h1.csSup_eq, h2.csInf_eq]

theorem RightSpread.quadratic_roots (p d : ℝ) (hd : 0 < d) :
    ∃ hi lo : ℝ, 0 < hi ∧ lo < 0 ∧ hi+lo = p ∧ hi*lo = -d ∧ (hi-lo)^2 = p^2+4*d := by
  let w := Real.sqrt (p^2+4*d)
  have hw : w^2 = p^2+4*d := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ w := Real.sqrt_nonneg _
  have hlt : |p| < w := by
    apply lt_of_pow_lt_pow_left₀ 2 hpos
    rw [sq_abs, hw]
    linarith
  obtain ⟨hleft,hright⟩ := abs_lt.mp hlt
  refine ⟨(p+w)/2, (p-w)/2, by linarith, by linarith, by ring, ?_, ?_⟩
  · nlinarith only [hw]
  · nlinarith only [hw]

theorem RightSpread.candidate_value {n k : ℕ} {a : ℝ} (ha : a < 1) (hk : 0 < k) (hn : k < n) :
    spread (candidate n k a) = Real.sqrt (candSq n k a) := by
  let A := candidate n k a
  let C : Matrix (Fin n) (Fin 2) ℝ := fun i j => if j=0 then 1 else if i.val < k then 1 else 0
  let V : Matrix (Fin 2) (Fin n) ℝ := fun i j => if i=0 then 1 else if j.val < k then a-1 else 0
  have hA : C*V=A := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      norm_num [A,candidate,Matrix.mul_apply,Fin.sum_univ_two,C,V,hi,hj]
  have hc : (∑ i : Fin n, (if i.val < k then (1:ℝ) else 0)) = k := by
    simp [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hn.le]
  have hn3 : (∑ i : Fin n, (if i.val < k then (a-1:ℝ) else 0)) = (a-1)*k := by
    rw [← hc, Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _; split <;> ring
  have hq : V*C = !![(n:ℝ), k; (a-1)*k,(a-1)*k] := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp +contextual [C,V,hc,hn3,mul_ite]
  let p : ℝ := n+(a-1)*(k:ℝ)
  let d : ℝ := (1-a)*(k:ℝ)*((n:ℝ)-k)
  have hd : 0 < d := by dsimp [d]; exact mul_pos (mul_pos (sub_pos.mpr ha) (by exact_mod_cast hk))
                                        (sub_pos.mpr (by exact_mod_cast hn))
  obtain ⟨hi,lo,hh,hl,hs,hp,hdiff⟩ := RightSpread.quadratic_roots p d hd
  have spec (z : ℝ) (hz : z ≠ 0) : z ∈ spectrum ℝ A ↔ z = hi ∨ z = lo := by
    have hv : (V*C).charpoly.eval z = (z-hi)*(z-lo) := by
      rw [hq, Matrix.eval_charpoly, Matrix.det_fin_two]
      simp [Matrix.sub_apply,Matrix.scalar_apply]
      dsimp [p,d] at hs hp
      linear_combination z*hs-hp
    have eq := congrArg (fun P : ℝ[X] => P.eval z) (Matrix.charpoly_mul_comm' C V)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Fintype.card_fin, hA, hv] at eq
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    constructor
    · intro he; rw [he,mul_zero] at eq
      simpa [sub_eq_zero] using (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hz)
    · intro he
      have he' : (z-hi)*(z-lo) = 0 := by simpa [sub_eq_zero] using he
      rw [he', mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hz)
  have he := RightSpread.extreme_roots ((spec lo hl.ne).2 (Or.inr rfl)) ((spec hi hh.ne').2 (Or.inl rfl))
    (by
      intro z hz
      by_cases h : z = 0
      · subst z; exact ⟨hl.le,hh.le⟩
      · rcases (spec z h).1 hz with rfl | rfl <;> constructor <;> linarith)
  change spread A = _
  rw [he, ← Real.sqrt_sq (by linarith : 0 ≤ hi-lo), hdiff]
  congr 1
  dsimp [p,d,candSq]; ring

end
end

-- module Attainment
section
namespace RightSpread
open NLA.Statements.SP08 RightCore Matrix
noncomputable section

theorem cand_mem {a : ℝ} (ha : a ≤ 1) (n k : ℕ) : EntryInterval a (candidate n k a) := by
  constructor
  · ext i j; simp [candidate, and_comm]
  · intro i j; unfold candidate; split <;> simp [ha]

theorem interval_attains {a : ℝ} (ha0 : a ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A → spread A ≤ spread B := by
  classical
  let B (f : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if f (min i j) (max i j) then 1 else a
  have adm (f) : EntryInterval a (B f) := by
    constructor
    · ext i j; change B f j i = B f i j; simp [B,min_comm i j,max_comm i j]
    · intro i j; dsimp [B]; split <;> simp [ha0]
  obtain ⟨f,_,hbest⟩ := Finset.exists_max_image Finset.univ (fun f => spread (B f)) Finset.univ_nonempty
  refine ⟨B f,adm f,?_⟩
  intro A ha
  have hA : A.IsHermitian := ha.1
  obtain ⟨hlo,hhi⟩ := spectrum_extremes hn hA
  obtain ⟨u,hu,heu⟩ := unit_eigenvector hA hhi
  obtain ⟨v,hv,hev⟩ := unit_eigenvector hA hlo
  let D (i j : Fin n) := u i*u j-v i*v j
  let g : Fin n → Fin n → Bool := fun i j => decide (0 ≤ D i j)
  have entry (i j) : B g i j = if 0 ≤ D i j then 1 else a := by
    rcases le_total i j with hij | hji
    · simp [B,g,min_eq_left hij,max_eq_right hij]
    · have he : D j i = D i j := by dsimp [D]; ring
      simp [B,g,min_eq_right hji,max_eq_left hji,he]
  have form (M : Matrix (Fin n) (Fin n) ℝ) :
      quadratic M u-quadratic M v = ∑ i, ∑ j, M i j*D i j := by
    simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [D]; ring
  have hle : quadratic A u-quadratic A v ≤ quadratic (B g) u-quadratic (B g) v := by
    simp only [form]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    rw [entry]; split
    · next h => exact mul_le_mul_of_nonneg_right (ha.2 i j).2 h
    · next h => exact mul_le_mul_of_nonpos_right (ha.2 i j).1 (le_of_not_ge h)
  have hBg : (B g).IsHermitian := (adm g).1
  have hU := (rayleigh_bounds hBg u).2
  have hV := (rayleigh_bounds hBg v).1
  rw [quadratic_eigen heu,quadratic_eigen hev,hu,hv,mul_one,mul_one] at hle
  apply le_trans _ (hbest g (Finset.mem_univ _))
  unfold spread; rw [hu,mul_one] at hU; rw [hv,mul_one] at hV
  linarith only [hle,hU,hV]

end
end RightSpread
end

-- module PositiveFrame
section
namespace RightSpread
open RightCore Matrix NLA.Statements.SP08
noncomputable section

private theorem pair_value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    quadratic A u-quadratic A v=∑ i, ∑ j,A i j*(u i*u j-v i*v j) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- The eigenframe of a maximizer on `0 < a < 1`: a nonnegative unit top eigenvector `f`, a unit bottom
eigenvector `g`, and the strict entry rule `A i j = 1 ↔ f i f j > g i g j`, `A i j = a ↔ f i f j < g i g j`.
The input is Biborski's endpoint theorem `biborski_general`, valid for every `a < 1`. -/
theorem positive_eigenframe {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : 0 < a) (hu : a < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    ∃ f g : Fin n → ℝ, A *ᵥ f = sSup (spectrum ℝ A) • f ∧ A *ᵥ g = sInf (spectrum ℝ A) • g ∧
      (∀ i, 0 ≤ f i) ∧ normSq f=1 ∧ normSq g=1 ∧ (∀ i j, A i j=1 ↔ 0<f i*f j-g i*g j) ∧
      (∀ i j, A i j=a ↔ f i*f j-g i*g j<0) := by
  classical
  have hH : A.IsHermitian := ha.1
  obtain ⟨hlo,hhi⟩ := spectrum_extremes (by omega : 0<n) hH
  obtain ⟨f,hf0,hf,ef⟩ := positive_top (by omega : 0<n) hH (fun i j => by linarith [(ha.2 i j).1])
  obtain ⟨g,hg,eg⟩ := unit_eigenvector hH hlo
  let D (i j : Fin n) := f i*f j-g i*g j
  have attained : spread A=∑ i, ∑ j,A i j*D i j := by
    rw [← pair_value,quadratic_eigen ef,quadratic_eigen eg,hf,hg,mul_one,mul_one];rfl
  have rb (B : Matrix (Fin n) (Fin n) ℝ) (hb : EntryInterval a B) (x y : Fin n → ℝ)
      (hx : normSq x=1) (hy : normSq y=1) :
      (∑ i, ∑ j,B i j*(x i*x j-y i*y j)) ≤ spread B := by
    rw [← pair_value];unfold spread
    have hH' : B.IsHermitian := hb.1
    have H := (rayleigh_bounds hH' x).2
    have L := (rayleigh_bounds hH' y).1
    rw [hx,mul_one] at H; rw [hy,mul_one] at L;linarith only [H,L]
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if D i j>0 then 1 else if D i j<0 then a else (a+1)/2
  have sym (i j : Fin n) : D j i=D i j := by dsimp [D];ring
  have adm : EntryInterval a B := by
    constructor
    · ext i j;change B j i=B i j;simp only [B,sym i j]
    · intro i j;dsimp only [B];split <;> first | (constructor <;> linarith) | split <;> constructor <;> linarith
  have gain (i j : Fin n) : 0 ≤ (B i j-A i j)*D i j := by
    dsimp only [B];split
    · next h => exact mul_nonneg (sub_nonneg.mpr (ha.2 i j).2) h.le
    · next h =>
      split
      · next h' => exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha.2 i j).1) h'.le
      · next h' => rw [show D i j=0 by linarith,mul_zero]
  have sumgain : (∑ i, ∑ j,(B i j-A i j)*D i j)  ≤  0 := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_nonpos.mpr ((rb B adm f g hf hg).trans ((hm B adm).trans_eq attained))
  have zero (i j : Fin n) : (B i j-A i j)*D i j=0 := by
    apply le_antisymm _ (gain i j)
    exact (Finset.single_le_sum (fun j _ => gain i j) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => gain i j)) (Finset.mem_univ i)).trans sumgain)
  have maxB : ∀ C : Matrix (Fin n) (Fin n) ℝ, EntryInterval a C → spread C ≤ spread B := by
    intro C hc;apply (hm C hc).trans
    apply le_trans _ (rb B adm f g hf hg)
    rw [attained]; apply Finset.sum_le_sum;intro i _
    apply Finset.sum_le_sum;intro j _
    have H := zero i j
    change A i j*D i j ≤ B i j*D i j
    linarith only [show B i j*D i j-A i j*D i j=0 by rwa [← sub_mul]]
  have ep := biborski_general a hu n hn B adm maxB
  have nz (i j) : D i j≠0 := by
    intro he; rcases ep i j with h|h <;> simp [B,he] at h <;> linarith
  have same (i j) : B i j=A i j := sub_eq_zero.mp ((mul_eq_zero.mp (zero i j)).resolve_right (nz i j))
  refine ⟨f,g,ef,eg,hf0,hf,hg,?_,?_⟩
  · intro i j;change A i j=1 ↔ 0<D i j;rw [← same];dsimp only [B]
    rcases lt_or_gt_of_ne (nz i j) with h|h <;> simp [h,not_lt_of_gt h,show a≠1 by linarith]
  · intro i j;change A i j=a ↔ D i j<0;rw [← same];dsimp only [B]
    rcases lt_or_gt_of_ne (nz i j) with h|h <;> simp [h,not_lt_of_gt h,show (1:ℝ)≠a by linarith]

theorem positive_frame {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : 0 < a) (hu : a < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    ∃ f g : Fin n → ℝ, (∀ i, 0 ≤ f i) ∧ normSq f=1 ∧ normSq g=1 ∧ (∀ i j, A i j=1 ↔ 0<f i*f j-g i*g j) ∧
      (∀ i j, A i j=a ↔ f i*f j-g i*g j<0) := by
  obtain ⟨f,g,_,_,h⟩ := positive_eigenframe hn hl hu ha hm
  exact ⟨f,g,h⟩

/-- Top and bottom eigenvectors of a symmetric matrix with positive spread are orthogonal. -/
theorem eigen_orth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {f g : Fin n → ℝ}
    (ef : A *ᵥ f = sSup (spectrum ℝ A) • f) (eg : A *ᵥ g = sInf (spectrum ℝ A) • g)
    (hgap : 0 < spread A) : f ⬝ᵥ g = 0 := by
  have hfg : f ⬝ᵥ (A *ᵥ g) = (A *ᵥ f) ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  rw [ef,eg,dotProduct_smul,smul_dotProduct] at hfg
  change sInf (spectrum ℝ A) * _ = sSup (spectrum ℝ A) * _ at hfg
  unfold spread at hgap
  rcases mul_eq_zero.mp (show (sSup (spectrum ℝ A)-sInf (spectrum ℝ A))*(f ⬝ᵥ g)=0 by linarith only [hfg]) with h|h
  · linarith
  · exact h

end
end RightSpread
end

-- module WordStructure
section
namespace RightSpread
open NLA.Statements.SP08
noncomputable section

/-- Sort each side by increasing key. Its successive diagonal entries determine
    the entire submatrix on that side, including when two keys agree. -/
def OrderedWords {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (side : Fin n → Bool) (key : Fin n → ℝ),
    (∀ i j, side i ≠ side j → A i j = 1) ∧
    (∀ i j, side i = side j → key i ≤ key j → A i j = A j j)

theorem orderedWords_of_max {a : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hl : 0 < a) (hu : a < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    OrderedWords A := by
  classical
  obtain ⟨f,g,hf,_,_,hone,hlow⟩ := positive_frame hn hl hu ha hm
  have ep := biborski_general a hu n hn A ha hm
  let side (i : Fin n) := decide (0 ≤ g i)
  let den (i : Fin n) := |g i| + f i
  have hd (i : Fin n) : 0 < den i := by
    dsimp [den]
    by_contra! h
    have hg : |g i| = 0 := by linarith [hf i,abs_nonneg (g i)]
    have hf' : f i = 0 := by linarith [hf i]
    have hg' := abs_eq_zero.mp hg
    rcases ep i i with he | he
    · simpa [hf',hg'] using (hlow i i).1 he
    · simpa [hf',hg'] using (hone i i).1 he
  let x (i : Fin n) := (|g i| - f i) / den i
  have prod (i j : Fin n) : (x i + x j) * (den i * den j) =
      2*(abs (g i) * abs (g j) - f i*f j) := by
    dsimp only [x]
    field_simp [ne_of_gt (hd i), ne_of_gt (hd j)]
    dsimp [den]
    ring
  have diag (i : Fin n) : A i i = a ↔ 0 < x i := by
    rw [hlow]
    have h := prod i i
    rw [←pow_two (abs (g i)), sq_abs] at h
    constructor
    · intro hneg
      by_contra! h'
      have := mul_nonpos_of_nonpos_of_nonneg (add_nonpos h' h') (mul_pos (hd i) (hd i)).le
      nlinarith
    · intro hpos
      have := mul_pos (add_pos hpos hpos) (mul_pos (hd i) (hd i))
      nlinarith
  refine ⟨side, fun i => |x i|, ?_, ?_⟩
  · intro i j hs
    have opp : g i*g j ≤ 0 := by
      by_cases hi : 0 ≤ g i <;> by_cases hj : 0 ≤ g j
      · simp [side,hi,hj] at hs
      · exact mul_nonpos_of_nonneg_of_nonpos hi (le_of_lt (lt_of_not_ge hj))
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hi)) hj
      · simp [side,hi,hj] at hs
    exact (ep i j).resolve_left (fun h => by linarith [(hlow i j).1 h,mul_nonneg (hf i) (hf j)])
  · intro i j hs hk
    change abs (x i) ≤ abs (x j) at hk
    have same : abs (g i) * abs (g j) = g i*g j := by
      by_cases hi : 0 ≤ g i <;> by_cases hj : 0 ≤ g j
      · rw [abs_of_nonneg hi,abs_of_nonneg hj]
      · simp [side,hi,hj] at hs
      · simp [side,hi,hj] at hs
      · rw [abs_of_neg (lt_of_not_ge hi),abs_of_neg (lt_of_not_ge hj),neg_mul_neg]
    have h := prod i j
    rw [same] at h
    have dpos := mul_pos (hd i) (hd j)
    rcases ep j j with low | high
    · have hj := (diag j).1 low
      have hb : -(x j) ≤ x i := by
        rw [abs_of_pos hj] at hk
        exact (abs_le.mp hk).1
      rw [low]
      apply (ep i j).resolve_right
      intro he
      have := mul_nonneg (show 0 ≤ x i+x j by linarith) dpos.le
      linarith [(hone i j).1 he]
    · have hj : x j ≤ 0 := le_of_not_gt (fun h => hu.ne ((diag j).2 h |>.symm.trans high))
      have hb : x i ≤ -x j := by
        rw [abs_of_nonpos hj] at hk
        exact (abs_le.mp hk).2
      rw [high]
      apply (ep i j).resolve_left
      intro he
      have := mul_nonpos_of_nonpos_of_nonneg (show x i+x j ≤ 0 by linarith) dpos.le
      linarith [(hlow i j).1 he]

end
end RightSpread
end

-- module BestSize
section
open NLA.Statements.SP08
noncomputable section

theorem RightSpread.best_interior {a : ℝ} (hl : -1 < a) (hu : a < 1) {n k : ℕ}
    (hn : 2 ≤ n) (hk : IsBestSize n k a) : 0 < k ∧ k < n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 1-a := by linarith
  have h1 := hk.2 1 (by omega)
  have hstrict : (n:ℝ)^2 < candSq n 1 a := by
    have hh : 0 < 2*(n:ℝ)-(3+a) := by linarith
    unfold candSq
    push_cast
    nlinarith only [mul_pos hp hh]
  have h0 : k ≠ 0 := by
    rintro rfl
    simp [candSq] at h1 hstrict
    linarith
  have hlt : k ≠ n := by
    rintro rfl
    have hlow : 0 ≤ (1-a)*(1+a)*(k:ℝ)^2 := by
      apply mul_nonneg _ (sq_nonneg _)
      exact mul_nonneg hp.le (by linarith)
    unfold candSq at h1 hstrict
    nlinarith only [hstrict,h1,hlow]
  exact ⟨Nat.pos_of_ne_zero h0,lt_of_le_of_ne hk.1 hlt⟩

theorem RightSpread.best_iff_nearest {a : ℝ} (hl : -1 < a) (hu : a < 1) {n k : ℕ}
    (hn : 2 ≤ n) (hkn : k ≤ n) :
    IsBestSize n k a ↔ |(k:ℝ)-(n:ℝ)/(3+a)| ≤ 1/2 := by
  have hd : 0 < 3+a := by linarith
  have hb : 0 < 1-a := by linarith
  rw [abs_le]
  constructor
  · intro hk
    obtain ⟨hp,hi⟩ := RightSpread.best_interior hl hu hn hk
    have hleft := hk.2 (k-1) (by omega)
    have hright := hk.2 (k+1) (by omega)
    simp only [candSq, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,
      Nat.cast_add] at hleft hright
    have hm : 0 ≤ (1-a)*(2*(n:ℝ)-(3+a)*(2*k-1)) := by nlinarith only [hleft]
    have hP : 0 ≤ (1-a)*((3+a)*(2*k+1)-2*(n:ℝ)) := by nlinarith only [hright]
    have hh := nonneg_of_mul_nonneg_right hm hb
    have hg := nonneg_of_mul_nonneg_right hP hb
    constructor <;> field_simp <;> linarith
  · rintro ⟨h₁,h₂⟩
    field_simp at h₁ h₂
    refine ⟨hkn,fun j _ => ?_⟩
    rcases lt_trichotomy j k with h|rfl|h
    · have hj : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      have hv : 0 ≤ 2*(n:ℝ)-(3+a)*(k+j) := by
        nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr hj) hd.le]
      have hj' : 0 ≤ (k:ℝ)-j := by linarith
      unfold candSq
      nlinarith only [mul_nonneg (mul_nonneg hb.le hj') hv]
    · rfl
    · have hj : (k:ℝ)+1 ≤ j := by exact_mod_cast h
      have hv : 0 ≤ (3+a)*(k+j)-2*(n:ℝ) := by
        nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr hj) hd.le]
      have hj' : 0 ≤ (j:ℝ)-k := by linarith
      unfold candSq
      nlinarith only [mul_nonneg (mul_nonneg hb.le hj') hv]

end
end

-- module DoubleCertificate
section
namespace RightSpread.Double
noncomputable section

def candidateSq (b x y z : ℝ) := (x+y+z)^2+2*b*(x+y+z)*x-b*(4-b)*x^2
def traceQ (b x y z : ℝ) := x+y+z-b*(x+y)
def secondQ (b x y z : ℝ) := b^2*x*y-b*(x*(y+z)+y*(x+z))
def detQ (b x y z : ℝ) := b^2*x*y*z
def gamma (e f : ℝ) := e^2-3*f
def discr (e f g : ℝ) := e^2*f^2-4*f^3-4*e^3*g-27*g^2+18*e*f*g
def guard (b x y z : ℝ) : ℝ := b * x * y - b * y^2 + x * z + 2 * y^2 - y * z
def residue (b x y z : ℝ) : ℝ := 4 * b^3 * x^4 - 2 * b^3 * x^3 * y - 4 * b^3 * x^2 * y^2 + 2 * b^3 * x * y^3 - 12 * b^2 * x^4 + 14 * b^2 * x^3 *
      y + 14 * b^2 * x^3 * z + 5 * b^2 * x^2 * y^2 - 14 * b^2 * x^2 * y * z - 8 * b^2 * x * y^3 - 2 * b^2 * x * y^2 * z + b^2 * y^4 + 2 * b^2 *
      y^3 * z + 12 * b * x^4 - 4 * b * x^3 * y - 10 * b * x^3 * z + 8 * b * x^2 * y^2 + 18 * b * x^2 * y * z + 14 * b * x^2 * z^2 + 4 * b * x *
      y^3 - 2 * b * x * y^2 * z - 16 * b * x * y * z^2 - 4 * b * y^4 - 6 * b * y^3 * z + 2 * b * y^2 * z^2 - 4 * x^4 - 8 * x^3 * y - 4 * x^3 * z
      - 4 * x^2 * y * z + 4 * x^2 * z^2 + 8 * x * y^3 + 4 * x * y^2 * z + 4 * x * z^3 + 4 * y^4 + 4 * y^3 * z - 4 * y^2 * z^2 - 4 * y * z^3
theorem guard_id (b x y z : ℝ) : candidateSq b x y z -
    gamma (traceQ b x y z) (secondQ b x y z) = b*guard b x y z := by
  unfold candidateSq gamma traceQ secondQ guard
  ring

theorem residue_id (b x y z : ℝ) :
    candidateSq b x y z * (b*guard b x y z)^2 -
    discr (traceQ b x y z) (secondQ b x y z) (detQ b x y z) =
    b^2*y^2*residue b x y z := by
  unfold candidateSq guard discr traceQ secondQ detQ residue
  ring

theorem guard_hi {b u d t : ℝ} (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 < guard b (u+d) u ((2-b)*(2*u+d)/2+t) := by
  have hc : 0 < 1-b := by linarith
  have he : guard b (u+d) u ((2-b)*(2*u+d)/2+t) =
      2*b*u^2 +
      2*b*u*d +
      1/2*b*d^2 +
      b*d*t +
      2*(1-b)*u^2 +
      2*(1-b)*u*d +
      (1-b)*d^2 +
      (1-b)*d*t := by unfold guard; ring
  rw [he]
  positivity

theorem guard_lo {b u d t : ℝ} (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht1 : t < 1) :
    0 < guard b u (u+d) ((2-b)*(2*u+d)/2*t) := by
  have hc : 0 < 1-b := by linarith
  have hs : 0 < 1-t := by linarith
  have he : guard b u (u+d) ((2-b)*(2*u+d)/2*t) =
      2*b*u^2*t +
      2*b*u^2*(1-t) +
      2*b*u*d*t +
      3*b*u*d*(1-t) +
      1/2*b*d^2*t +
      b*d^2*(1-t) +
      2*(1-b)*u^2*t +
      2*(1-b)*u^2*(1-t) +
      2*(1-b)*u*d*t +
      4*(1-b)*u*d*(1-t) +
      (1-b)*d^2*t +
      2*(1-b)*d^2*(1-t) := by unfold guard; ring
  rw [he]
  positivity

theorem residue_hi {b u d t : ℝ} (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 < residue b (u+d) u ((2-b)*(2*u+d)/2+t) := by
  have hc : 0 < 1-b := by linarith
  have he : residue b (u+d) u ((2-b)*(2*u+d)/2+t) =
      16*b^2*u^4 +
      48*b^2*u^3*d +
      53*b^2*u^2*d^2 +
      52*b^2*u^2*d*t +
      26*b^2*u*d^3 +
      68*b^2*u*d^2*t +
      32*b^2*u*d*t^2 +
      5*b^2*d^4 +
      21*b^2*d^3*t +
      24*b^2*d^2*t^2 +
      4*b^2*d*t^3 +
      16*b*(1-b)*u^4 +
      48*b*(1-b)*u^3*d +
      56*b*(1-b)*u^2*d^2 +
      116*b*(1-b)*u^2*d*t +
      32*b*(1-b)*u*d^3 +
      132*b*(1-b)*u*d^2*t +
      64*b*(1-b)*u*d*t^2 +
      8*b*(1-b)*d^4 +
      34*b*(1-b)*d^3*t +
      40*b*(1-b)*d^2*t^2 +
      8*b*(1-b)*d*t^3 +
      64*(1-b)^2*u^2*d*t +
      64*(1-b)^2*u*d^2*t +
      32*(1-b)^2*u*d*t^2 +
      16*(1-b)^2*d^3*t +
      16*(1-b)^2*d^2*t^2 +
      4*(1-b)^2*d*t^3 := by unfold residue; ring
  rw [he]
  positivity

set_option maxHeartbeats 1600000 in
theorem residue_lo {b u d t : ℝ} (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht1 : t < 1) :
    0 < residue b u (u+d) ((2-b)*(2*u+d)/2*t) := by
  have hc : 0 < 1-b := by linarith
  have hs : 0 < 1-t := by linarith
  have he : residue b u (u+d) ((2-b)*(2*u+d)/2*t) =
      16*b^3*u^4*t^3 +
      48*b^3*u^4*t^2*(1-t) +
      48*b^3*u^4*t*(1-t)^2 +
      16*b^3*u^4*(1-t)^3 +
      16*b^3*u^3*d*t^3 +
      100*b^3*u^3*d*t^2*(1-t) +
      120*b^3*u^3*d*t*(1-t)^2 +
      40*b^3*u^3*d*(1-t)^3 +
      5*b^3*u^2*d^2*t^3 +
      77*b^3*u^2*d^2*t^2*(1-t) +
      99*b^3*u^2*d^2*t*(1-t)^2 +
      33*b^3*u^2*d^2*(1-t)^3 +
      23*b^3*u*d^3*t^2*(1-t) +
      30*b^3*u*d^3*t*(1-t)^2 +
      10*b^3*u*d^3*(1-t)^3 +
      5/2*b^3*d^4*t^2*(1-t) +
      3*b^3*d^4*t*(1-t)^2 +
      b^3*d^4*(1-t)^3 +
      32*b^2*(1-b)*u^4*t^3 +
      96*b^2*(1-b)*u^4*t^2*(1-t) +
      96*b^2*(1-b)*u^4*t*(1-t)^2 +
      32*b^2*(1-b)*u^4*(1-t)^3 +
      32*b^2*(1-b)*u^3*d*t^3 +
      316*b^2*(1-b)*u^3*d*t^2*(1-t) +
      376*b^2*(1-b)*u^3*d*t*(1-t)^2 +
      116*b^2*(1-b)*u^3*d*(1-t)^3 +
      13*b^2*(1-b)*u^2*d^2*t^3 +
      321*b^2*(1-b)*u^2*d^2*t^2*(1-t) +
      395*b^2*(1-b)*u^2*d^2*t*(1-t)^2 +
      123*b^2*(1-b)*u^2*d^2*(1-t)^3 +
      114*b^2*(1-b)*u*d^3*t^2*(1-t) +
      140*b^2*(1-b)*u*d^3*t*(1-t)^2 +
      44*b^2*(1-b)*u*d^3*(1-t)^3 +
      14*b^2*(1-b)*d^4*t^2*(1-t) +
      16*b^2*(1-b)*d^4*t*(1-t)^2 +
      5*b^2*(1-b)*d^4*(1-t)^3 +
      16*b*(1-b)^2*u^4*t^3 +
      48*b*(1-b)^2*u^4*t^2*(1-t) +
      48*b*(1-b)^2*u^4*t*(1-t)^2 +
      16*b*(1-b)^2*u^4*(1-t)^3 +
      16*b*(1-b)^2*u^3*d*t^3 +
      344*b*(1-b)^2*u^3*d*t^2*(1-t) +
      384*b*(1-b)^2*u^3*d*t*(1-t)^2 +
      104*b*(1-b)^2*u^3*d*(1-t)^3 +
      8*b*(1-b)^2*u^2*d^2*t^3 +
      436*b*(1-b)^2*u^2*d^2*t^2*(1-t) +
      496*b*(1-b)^2*u^2*d^2*t*(1-t)^2 +
      140*b*(1-b)^2*u^2*d^2*(1-t)^3 +
      184*b*(1-b)^2*u*d^3*t^2*(1-t) +
      208*b*(1-b)^2*u*d^3*t*(1-t)^2 +
      60*b*(1-b)^2*u*d^3*(1-t)^3 +
      26*b*(1-b)^2*d^4*t^2*(1-t) +
      28*b*(1-b)^2*d^4*t*(1-t)^2 +
      8*b*(1-b)^2*d^4*(1-t)^3 +
      128*(1-b)^3*u^3*d*t^2*(1-t) +
      128*(1-b)^3*u^3*d*t*(1-t)^2 +
      32*(1-b)^3*u^3*d*(1-t)^3 +
      192*(1-b)^3*u^2*d^2*t^2*(1-t) +
      192*(1-b)^3*u^2*d^2*t*(1-t)^2 +
      48*(1-b)^3*u^2*d^2*(1-t)^3 +
      96*(1-b)^3*u*d^3*t^2*(1-t) +
      96*(1-b)^3*u*d^3*t*(1-t)^2 +
      24*(1-b)^3*u*d^3*(1-t)^3 +
      16*(1-b)^3*d^4*t^2*(1-t) +
      16*(1-b)^3*d^4*t*(1-t)^2 +
      4*(1-b)^3*d^4*(1-t)^3 := by unfold residue; ring
  rw [he]
  positivity

theorem positive_cert {b p q z : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hq : 0 < q) (hpq : q ≤ p) (hz : 0 ≤ z) :
    (0 < guard b p q z ∧ 0 < residue b p q z) ∨
    (0 < guard b q p z ∧ 0 < residue b q p z) := by
  let h := (2-b)*(p+q)/2
  have hpos : 0 < h := by dsimp [h]; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hd : 0 ≤ p-q := by linarith
  have hd' : q+(p-q) = p := by ring
  by_cases hh : h ≤ z
  · left
    have ht : 0 ≤ z-h := by linarith
    have hz' : (2-b)*(2*q+(p-q))/2+(z-h) = z := by dsimp [h]; ring
    exact ⟨by simpa only [hd',hz'] using guard_hi hb hb1 hq hd ht,
           by simpa only [hd',hz'] using residue_hi hb hb1 hq hd ht⟩
  · right
    have ht := div_nonneg hz hpos.le
    have ht1 : z/h < 1 := (div_lt_one hpos).2 (lt_of_not_ge hh)
    have hz' : (2-b)*(2*q+(p-q))/2*(z/h) = z := by
      have he : (2-b)*(2*q+(p-q))/2=h := by dsimp [h]; ring
      rw [he]; field_simp
    exact ⟨by simpa only [hd',hz'] using guard_lo hb hb1 hq hd ht ht1,
           by simpa only [hd',hz'] using residue_lo hb hb1 hq hd ht ht1⟩

theorem gap_bound {b x y z l m h : ℝ} (hb : 0 < b) (hy : 0 < y)
    (hg : 0 < guard b x y z) (hr : 0 < residue b x y z)
    (he : traceQ b x y z = l+m+h) (hf : secondQ b x y z = l*m+m*h+l*h)
    (hd : detQ b x y z = l*m*h) :
    (h-l)^2 < candidateSq b x y z := by
  let K := gamma (traceQ b x y z) (secondQ b x y z)
  let D := discr (traceQ b x y z) (secondQ b x y z) (detQ b x y z)
  let W := candidateSq b x y z
  have hK : 0 ≤ K := by
    dsimp [K,gamma]; rw [he,hf]
    nlinarith only [sq_nonneg (l-m),sq_nonneg (m-h),sq_nonneg (h-l)]
  have hW : 0 < W-K := by
    dsimp only [W,K]
    rw [guard_id]; positivity
  have hP : D < W*(W-K)^2 := by
    apply sub_pos.mp
    dsimp only [W,K,D]; rw [guard_id,residue_id]; positivity
  have eq : (h-l)^2*((h-l)^2-K)^2=D := by
    dsimp [K,D,gamma,discr]; rw [he,hf,hd]; ring
  by_contra! hle
  have hle' : W-K ≤ (h-l)^2-K := by dsimp only [W] at *; linarith
  have hmul := mul_le_mul hle (pow_le_pow_left₀ hW.le hle' 2) (sq_nonneg _) (sq_nonneg _)
  linarith only [hmul,eq,hP]

end
end RightSpread.Double
end

-- module DoubleMatrix
section
namespace RightSpread.Double
open NLA.Statements.SP08 Matrix Polynomial RightCore
noncomputable section

def pattern (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1-b,1,1;1,1-b,1;1,1,1]

def count {n : ℕ} (t : Fin n → Fin 3) (i : Fin 3) : ℕ :=
  (Finset.univ.filter (fun j => t j = i)).card

theorem count_total {n : ℕ} (t : Fin n → Fin 3) : count t 0 + count t 1 + count t 2 = n := by
  have hh : (∑ i : Fin 3, ∑ j : Fin n, if t j = i then 1 else 0) = n := by
    rw [Finset.sum_comm]; simp
  simpa [Fin.sum_univ_three, Finset.sum_boole,count] using hh

theorem cubic_at {n : ℕ} (t : Fin n → Fin 3) (b : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hm : s ∈ spectrum ℝ ((pattern b).submatrix t t)) :
    let x : ℝ := count t 0
    let y : ℝ := count t 1
    let z : ℝ := count t 2
    s^3-traceQ b x y z*s^2+secondQ b x y z*s-detQ b x y z = 0 := by
  let C : Matrix (Fin n) (Fin 3) ℝ := fun i j => if t i = j then 1 else 0
  let V : Matrix (Fin 3) (Fin n) ℝ := fun i j => pattern b i (t j)
  have hC : C*V=(pattern b).submatrix t t := by
    ext i j; rw [Matrix.mul_apply]; simp [C,V,ite_mul,Matrix.submatrix]
  have entry (i j : Fin 3) : (V*C) i j = pattern b i j * count t j := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ k : Fin n, (if t k = j then pattern b i j else 0) := by
        apply Finset.sum_congr rfl; intro k _; by_cases he : t k = j <;> simp [V,C,he]
      _ = _ := by simp [Finset.sum_ite, count,mul_comm]
  have eq := congrArg (fun P : ℝ[X] => P.eval s) (Matrix.charpoly_mul_comm' C V)
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hm
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hC, hm, mul_zero] at eq
  have hz := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hs)
  rw [Matrix.eval_charpoly,Matrix.det_fin_three] at hz
  simp [Matrix.sub_apply, Matrix.scalar_apply, entry,pattern] at hz
  dsimp [traceQ,secondQ,detQ]
  linear_combination hz

theorem two_roots {e f g l h : ℝ} (hd : l ≠ h)
    (hl : l^3-e*l^2+f*l-g=0) (hh : h^3-e*h^2+f*h-g=0) :
    ∃ m, e=l+m+h ∧ f=l*m+m*h+l*h ∧ g=l*m*h := by
  have hdiff : (l-h)*(l^2+l*h+h^2-e*(l+h)+f)=0 := by linear_combination hl-hh
  have he := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hd)
  refine ⟨e-l-h, by ring, ?_, ?_⟩
  · linear_combination he
  · linear_combination l*he-hl

theorem strict_double {n : ℕ} (t : Fin n → Fin 3) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hp : 0 < count t 0) (hq : 0 < count t 1) :
    spread ((pattern b).submatrix t t)^2 <
      max (candSq n (count t 0) (1-b)) (candSq n (count t 1) (1-b)) := by
  let A := (pattern b).submatrix t t
  let l := sInf (spectrum ℝ A)
  let h := sSup (spectrum ℝ A)
  let x : ℝ := count t 0
  let y : ℝ := count t 1
  let z : ℝ := count t 2
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hp
  have hy : 0 < y := by dsimp [y]; exact_mod_cast hq
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hn := count_total t
  have hn' : x+y+z = n := by dsimp [x,y,z]; exact_mod_cast hn
  have hsym : (pattern b).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : A.IsHermitian := hsym.submatrix t
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hq
  have hi0 := (Finset.mem_filter.mp hi).2
  have hj1 := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := by intro he; rw [he,hj1] at hi0; contradiction
  let u : Fin n → ℝ := Pi.single i 1
  let v : Fin n → ℝ := Pi.single j 1
  have diag : quadratic A u = 1-b := by simp [quadratic,u,A,Matrix.submatrix,hi0,pattern]
  have diff : quadratic A (u-v) = -2*b := by
    simp [quadratic,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,u,v,A,Matrix.submatrix,hi0,hj1,pattern]
    ring
  have testlo := (rayleigh_bounds hA (u-v)).1
  have testhi := (rayleigh_bounds hA u).2
  have nlo : 0 ≤ normSq (u-v) := by rw [normSq_eq]; positivity
  have nhi : 0 ≤ normSq u := by rw [normSq_eq]; positivity
  have hl0 : l < 0 := by
    by_contra! hle; have := mul_nonneg hle nlo; change l * _ ≤ _ at testlo; linarith
  have hh0 : 0 < h := by
    by_contra! hle; have := mul_nonpos_of_nonpos_of_nonneg hle nhi
    change _ ≤ h * _ at testhi; linarith
  obtain ⟨hls,hhs⟩ := spectrum_extremes (show 0 < n by omega) hA
  obtain ⟨m,he,hf,hd⟩ := two_roots (l:=l) (h:=h) (by linarith)
    (cubic_at t b hl0.ne hls) (cubic_at t b hh0.ne' hhs)
  change traceQ b x y z = _ at he
  change secondQ b x y z = _ at hf
  change detQ b x y z = _ at hd
  have hx' : candidateSq b x y z = candSq n (count t 0) (1-b) := by
    unfold candidateSq candSq; rw [hn']; dsimp [x]; ring
  have hy' : candidateSq b y x z = candSq n (count t 1) (1-b) := by
    unfold candidateSq candSq; rw [add_comm y x,hn']; dsimp [y]; ring
  change (h-l)^2 < _
  rw [←hx',←hy']
  have compare (G : 0 < guard b x y z ∧ 0 < residue b x y z) :
      (h-l)^2 < candidateSq b x y z := gap_bound hb hy G.1 G.2 he hf hd
  have compare' (G : 0 < guard b y x z ∧ 0 < residue b y x z) :
      (h-l)^2 < candidateSq b y x z := by
    apply gap_bound hb hx G.1 G.2 (m:=m)
    · unfold traceQ at *; linarith only [he]
    · unfold secondQ at *; linarith only [hf]
    · unfold detQ at *; linarith only [hd]
  rcases le_total y x with hxy|hyx
  · rcases positive_cert hb hb1 hy hxy hz with G|G
    · exact (compare G).trans_le (le_max_left ..)
    · exact (compare' G).trans_le (le_max_right ..)
  · rcases positive_cert hb hb1 hx hyx hz with G|G
    · exact (compare' G).trans_le (le_max_right ..)
    · exact (compare G).trans_le (le_max_left ..)

end
end RightSpread.Double
end

-- module MixedReduction
section
namespace RightSpread
open NLA.Statements.SP08 Matrix RightCore
noncomputable section

/-- The structural condition still needed on the open interval. -/
def NoMixed {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i i = 1 → A i j ≠ a

theorem single_of_noMixed {a : ℝ} (hl : 0 < a) (hu : a < 1) {n k : ℕ}
    (hn : 2 ≤ n) (hk : IsBestSize n k a)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) (clean : NoMixed a A) :
    ∃ j : ℕ, 0 < j ∧ j < n ∧ ∃ e : Equiv.Perm (Fin n),
        ∀ i i', A i i' = candidate n j a (e i) (e i') := by
  classical
  obtain ⟨f,g,hf,hfn,hgn,hone,hlow⟩ := positive_frame hn hl hu ha hm
  have ep := biborski_general a hu n hn A ha hm
  have symm (i j : Fin n) : A i j = A j i := (congrFun (congrFun ha.1 i) j).symm
  have big (i : Fin n) (he : A i i = a) : f i < |g i| := by
    have hh := (hlow i i).1 he
    by_contra! h
    have hsq := mul_self_le_mul_self (abs_nonneg _) h
    nlinarith [sq_abs (g i)]
  have full (i j : Fin n) (hi : A i i = 1) : A i j = 1 :=
    (ep i j).resolve_left (clean i j hi)
  let t (i : Fin n) : Fin 3 := if A i i = 1 then 2 else if 0 < g i then 0 else 1
  have block : A = (Double.pattern (1-a)).submatrix t t := by
    ext i j
    change A i j = Double.pattern (1-a) (t i) (t j)
    by_cases hi : A i i = 1
    · rw [full i j hi]; simp only [t,ite_eq_left hi]
      split <;> first | rfl | split <;> rfl
    by_cases hj : A j j = 1
    · rw [symm i j,full j i hj]; simp only [t,ite_eq_left hj,ite_eq_right hi]
      split <;> rfl
    have bi := big i ((ep i i).resolve_right hi)
    have bj := big j ((ep j j).resolve_right hj)
    have hmul : f i * f j < |g i| * |g j| :=
      (mul_le_mul_of_nonneg_right bi.le (hf j)).trans_lt (mul_lt_mul_of_pos_left bj ((hf i).trans_lt bi))
    by_cases gi : 0 < g i <;> by_cases gj : 0 < g j
    · rw [(hlow i j).2 (by simpa [abs_of_pos gi,abs_of_pos gj, sub_neg] using hmul)]
      simp [t,hi,hj,gi,gj,Double.pattern]
    · have hnn := mul_nonpos_of_nonneg_of_nonpos gi.le (le_of_not_gt gj)
      have hn0 := mul_nonneg (hf i) (hf j)
      have h := (ep i j).resolve_left (fun he => by linarith [(hlow i j).1 he])
      simp [h,t,hi,hj,gi,gj,Double.pattern]
    · have hnn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt gi) gj.le
      have hn0 := mul_nonneg (hf i) (hf j)
      have h := (ep i j).resolve_left (fun he => by linarith [(hlow i j).1 he])
      simp [h,t,hi,hj,gi,gj,Double.pattern]
    · rw [(hlow i j).2 (by
        rw [abs_of_nonpos (le_of_not_gt gi),abs_of_nonpos (le_of_not_gt gj),neg_mul_neg] at hmul
        linarith)]
      simp [t,hi,hj,gi,gj,Double.pattern]
  obtain ⟨hkl,hku⟩ := best_interior (by linarith : -1<a) hu hn hk
  have attain := hm _ (cand_mem hu.le n k)
  rw [candidate_value hu hkl hku] at attain
  have H0 : 0 ≤ candSq n k a := (show 0 ≤ candSq n 0 a by simp [candSq]).trans (hk.2 0 (Nat.zero_le n))
  have lower := pow_le_pow_left₀ (Real.sqrt_nonneg _) attain 2
  rw [Real.sq_sqrt H0] at lower
  have empty : Double.count t 0 = 0 ∨ Double.count t 1 = 0 := by
    by_contra! bad
    obtain ⟨h0,h1⟩ := bad
    have HH := Double.strict_double t (sub_pos.mpr hu) (show 1-a<1 by linarith)
      (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1)
    rw [←block,show 1-(1-a)=a by ring] at HH
    have tot := Double.count_total t
    exact (not_lt_of_ge lower) (HH.trans_le (max_le (hk.2 _ (by omega)) (hk.2 _ (by omega))))
  let S := Finset.univ.filter (fun i => A i i = a)
  have diagSum : ∑ i, (f i*f i-g i*g i) = 0 := by
    rw [Finset.sum_sub_distrib]; change normSq f - normSq g = 0; linarith
  have both : S.Nonempty ∧ ∃ j, j ∉ S := by
    constructor
    · by_contra! he
      have hpos (i : Fin n) : 0 < f i*f i-g i*g i := by
        apply (hone i i).1; apply (ep i i).resolve_left
        intro h; have hh : i ∈ S := by simp [S,h]
        simpa [he] using hh
      have h := Finset.sum_pos (s:=Finset.univ) (fun i _ => hpos i) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
      linarith
    · by_contra! he
      have hneg (i : Fin n) : f i*f i-g i*g i < 0 := (hlow i i).1 (by simpa [S] using he i)
      have h := Finset.sum_neg (s:=Finset.univ) (fun i _ => hneg i) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
      linarith
  obtain ⟨hs,j,hj⟩ := both
  have hpat (i j : Fin n) : A i j = if i ∈ S ∧ j ∈ S then a else 1 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hti : t i ≠ 2 := by
        have ha' : A i i = a := by simpa [S] using hi
        simp [t,ha',hu.ne]; split <;> decide
      have htj : t j ≠ 2 := by
        have ha' : A j j = a := by simpa [S] using hj
        simp [t,ha',hu.ne]; split <;> decide
      have noentry (k : Fin 3) (h : Double.count t k = 0) (v : Fin n) : t v ≠ k := by
        intro hv
        have pos : 0 < Double.count t k := Finset.card_pos.mpr ⟨v,by simp [hv]⟩
        omega
      rw [ite_eq_left ⟨hi,hj⟩]
      change A i j = a
      have eq := congrFun (congrFun block i) j
      change A i j = Double.pattern (1-a) (t i) (t j) at eq
      rw [eq]
      rcases empty with h|h
      · have h1 : t i = 1 := by have := noentry 0 h i; omega
        have h2 : t j = 1 := by have := noentry 0 h j; omega
        simp [h1,h2,Double.pattern]
      · have h1 : t i = 0 := by have := noentry 1 h i; omega
        have h2 : t j = 0 := by have := noentry 1 h j; omega
        simp [h1,h2,Double.pattern]
    · have HH := full j i ((ep j j).resolve_left (by simpa [S] using hj))
      simp [hi,hj,symm i j,HH]
    · simp [hi,full i j ((ep i i).resolve_left (by simpa [S] using hi))]
    · simp [hi,full i j ((ep i i).resolve_left (by simpa [S] using hi))]
  have hcard : S.card < n := by
    have hlt := Finset.card_lt_card (show S ⊂ Finset.univ from
      Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨j, Finset.mem_univ _,hj⟩)
    simpa using hlt
  let k := S.card
  have cardL : Fintype.card {i // i ∈ S} = k := Fintype.card_coe S
  have cardR : Fintype.card {i : Fin n // i.val < k} = k := by
    rw [Fintype.card_subtype,Fin.card_filter_val_lt,min_eq_right hcard.le]
  let b := Fintype.equivOfCardEq (cardL.trans cardR.symm)
  refine ⟨k, Finset.card_pos.mpr hs,hcard,b.extendSubtype,?_⟩
  have hf' (i : Fin n) : (b.extendSubtype i).val < k ↔ i ∈ S :=
    ⟨fun h => by_contra fun hn => b.extendSubtype_not_mem i hn h,b.extendSubtype_mem i⟩
  intro i j
  rw [hpat]; simp only [candidate,hf']

end
end RightSpread
end

-- module FiveScalar
section
namespace RightSpread.Five
/-- Interpolate the two endpoint quadratic-form tests. -/
theorem interpolate {d₀ d₁ b B s C W : ℝ} (hb : 0  ≤  b) (hB : b  ≤  B)
    (at_zero : W  ≤  d₀*s) (at_end : W+B*C^2  ≤  (d₀+B*d₁)*s) :
    W+b*C^2  ≤  (d₀+b*d₁)*s := by
  by_cases h : 0  ≤  d₁*s-C^2
  · nlinarith only [at_zero,mul_nonneg hb h]
  · nlinarith only [at_end,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hB) (le_of_not_ge h)]

theorem top_young {b m C s V t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hV : 0 ≤ V)
    (hc : C^2  ≤  V*s) :
    -(2*b*m*C)  ≤  b^2*m^2*V/t+t*s := by
  by_cases hz : s=0
  · subst s
    have hC : C=0 := by nlinarith only [hc,sq_nonneg C]
    rw [hC]
    simp only [mul_zero, neg_zero, add_zero]
    positivity
  · have hspos := lt_of_le_of_ne hs (Ne.symm hz)
    have he : 0  ≤  s*(b^2*m^2*V+2*b*m*C*t+t^2*s) := by
      nlinarith only [sq_nonneg (b*m*C+t*s),
        mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg b) (sq_nonneg m))]
    have hh := nonneg_of_mul_nonneg_right he hspos
    have eq : b^2*m^2*V/t+t*s = (b^2*m^2*V+t^2*s)/t := by field_simp
    rw [eq,le_div_iff₀ ht]
    linarith only [hh]

/-- Completing one square transfers the compressed test to the full bottom bound. -/
theorem bottom_rayleigh {b m C s D W T : ℝ} (hb : 0 ≤ b) (hT : D ≤ T)
    (hn : m^2+s=1) (hw : W+b*C^2  ≤  T*s) :
    -b*T  ≤  (1-b*D)*m^2-2*b*m*C-b*W := by
  nlinarith only [sq_nonneg (m-b*C),mul_le_mul_of_nonneg_left hw hb,
    mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hT)) (sq_nonneg m),
    congrArg (fun u : ℝ => b*T*u) hn]
end RightSpread.Five
end

-- module CompressedBounds
section
namespace RightSpread.Five
open Matrix RightCore NLA.Statements.SP08
noncomputable section

theorem normSq_nonneg {n} (v : Fin n → ℝ) : 0 ≤ normSq v := by
  rw [normSq_eq]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem dot_sq_le {n} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v)^2 ≤ normSq u * normSq v := by
  simpa only [dotProduct,normSq_eq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

theorem perp_cross {n} {H : Matrix (Fin n) (Fin n) ℝ} {e r : Fin n → ℝ}
    (hr : e ⬝ᵥ r = 0) :
    (r ⬝ᵥ H *ᵥ e)^2 ≤ normSq (H *ᵥ e - quadratic H e • e) * normSq r := by
  have hc := dot_sq_le (H *ᵥ e - quadratic H e • e) r
  simpa only [sub_dotProduct,smul_dotProduct,hr,smul_zero,sub_zero,
    dotProduct_comm (H *ᵥ e) r] using hc

/-- Entrywise domination by a nonnegative unit outer product gives a contraction. -/
theorem weighted_contraction {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {e : Fin n → ℝ}
    (_he : ∀ i, 0≤e i) (hu : normSq e=1) (hH : ∀ i j, |H i j|≤e i*e j)
    (v : Fin n → ℝ) : normSq (H *ᵥ v) ≤ normSq v := by
  let a := fun i => |v i|
  let c := e ⬝ᵥ a
  have row (i) : |(H *ᵥ v) i| ≤ e i*c := by
    change |∑ j, H i j*v j| ≤ e i*(∑ j, e j*|v j|)
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hH i j) (abs_nonneg _)
  have hnorma : normSq a=normSq v := by simp [normSq_eq,a]
  have hcs : c^2≤normSq v := by simpa only [c,hu,hnorma,one_mul] using dot_sq_le e a
  calc normSq (H *ᵥ v) ≤ ∑ i, (e i*c)^2 := by
         rw [normSq_eq]
         apply Finset.sum_le_sum
         intro i _
         calc ((H *ᵥ v) i)^2 = |(H *ᵥ v) i|^2 := (sq_abs _).symm
              _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (row i) 2
       _ = c^2 := by simp_rw [mul_pow,←Finset.sum_mul,←normSq_eq,hu,one_mul]
       _ ≤ _ := hcs

theorem quadratic_abs_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (contract : ∀ v, normSq (H *ᵥ v) ≤ normSq v) (r : Fin n → ℝ) :
    |quadratic H r| ≤ normSq r := by
  have h := (dot_sq_le r (H *ᵥ r)).trans (mul_le_mul_of_nonneg_left (contract r) (normSq_nonneg r))
  rw [←sq] at h
  simpa only [abs_of_nonneg (normSq_nonneg r)] using (sq_le_sq.mp h)

theorem variance_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ)
    (he : normSq e=1) :
    normSq (H *ᵥ e-quadratic H e • e)=normSq (H *ᵥ e)-(quadratic H e)^2 := by
  simp only [normSq,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (H *ᵥ e) e,show e ⬝ᵥ e=1 from he,quadratic]
  ring

end
end RightSpread.Five
end

-- module GramBounds
section
open Matrix RightCore
namespace RightSpread.Five
noncomputable section

def centeredColumns {n k} (F : Matrix (Fin n) (Fin k) ℝ) (e : Fin n → ℝ) (m : Fin k → ℝ) :=
  F - vecMulVec e m

theorem centered_gram {n k} (F : Matrix (Fin n) (Fin k) ℝ) (e : Fin n → ℝ) (m : Fin k → ℝ)
    (he : normSq e=1) (hm : Fᵀ *ᵥ e=m) :
    (centeredColumns F e m)ᵀ * centeredColumns F e m = Fᵀ*F-vecMulVec m m := by
  simp only [centeredColumns,transpose_sub,transpose_vecMulVec,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← mulVec_transpose,
    hm,show e ⬝ᵥ e=1 from he,one_smul,sub_self,sub_zero,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,Matrix.zero_vecMulVec]

theorem centered_perp {n k} (F : Matrix (Fin n) (Fin k) ℝ) (e r : Fin n → ℝ) (m : Fin k → ℝ)
    (hr : e ⬝ᵥ r=0) :
    (centeredColumns F e m)ᵀ *ᵥ r = Fᵀ *ᵥ r := by
  simp [centeredColumns,transpose_sub,transpose_vecMulVec,Matrix.sub_mulVec,
    Matrix.vecMulVec_mulVec,hr]

theorem lifted_bilinear {n k} (F : Matrix (Fin n) (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (r v : Fin n → ℝ) :
    r ⬝ᵥ (F*S*Fᵀ) *ᵥ v = (Fᵀ *ᵥ r) ⬝ᵥ S *ᵥ (Fᵀ *ᵥ v) := by
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec r,←Matrix.mulVec_transpose]

theorem lifted_charpoly (Q : Matrix (Fin 6) (Fin 4) ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (Q*S*Qᵀ).charpoly = Polynomial.X^2*(S*(Qᵀ*Q)).charpoly := by
  rw [Matrix.mul_assoc]
  simpa only [Fintype.card_fin,Nat.reduceSub,Matrix.mul_assoc] using
    Matrix.charpoly_mul_comm_of_le Q (S*Qᵀ) (by decide)

theorem lift_quadratic_le (Q : Matrix (Fin 6) (Fin 4) ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S.IsSymm) {T : ℝ} (hT : 0≤T)
    (hpos : ∀ l : ℝ, T<l → 0< (S*(Qᵀ*Q)).charpoly.eval l) (r : Fin 6 → ℝ) :
    quadratic (Q*S*Qᵀ) r ≤ T*normSq r := by
  have hs : (Q*S*Qᵀ).IsSymm := by
    change (Q*S*Qᵀ)ᵀ=Q*S*Qᵀ
    simp only [transpose_mul,transpose_transpose,hS.eq,Matrix.mul_assoc]
  have hu := (spectrum_extremes (by decide : 0<6) (show (Q*S*Qᵀ).IsHermitian from hs)).2
  let l := sSup (spectrum ℝ (Q*S*Qᵀ))
  have hl : l≤T := by
    by_contra! h
    have hz := ((Q*S*Qᵀ).mem_spectrum_iff_isRoot_charpoly).mp hu
    change (Q*S*Qᵀ).charpoly.eval l=0 at hz
    rw [lifted_charpoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at hz
    have hp := mul_pos (sq_pos_of_pos (hT.trans_lt h)) (hpos l h)
    exact hp.ne' hz
  exact (rayleigh_bounds (show (Q*S*Qᵀ).IsHermitian from hs) r).2.trans
    (mul_le_mul_of_nonneg_right hl (normSq_nonneg r))

/-- Lift a four-variable root exclusion to the test on the orthogonal complement of e. -/
theorem compressed_of_quartic
    (F : Matrix (Fin 6) (Fin 4) ℝ) (K : Matrix (Fin 4) (Fin 4) ℝ)
    (e : Fin 6 → ℝ) (m : Fin 4 → ℝ) (hK : K.IsSymm)
    (he : normSq e=1) (hm : Fᵀ *ᵥ e=m) (hgram : Fᵀ*F=diagonal m)
    (t T : ℝ) (hT : 0≤T)
    (quartic : ∀ l : ℝ, T<l →
      0< ((K+t • vecMulVec (K *ᵥ m) (K *ᵥ m)) * (diagonal m-vecMulVec m m)).charpoly.eval l)
    (r : Fin 6 → ℝ) (hr : e ⬝ᵥ r=0) :
    quadratic (F*K*Fᵀ) r + t*(r ⬝ᵥ (F*K*Fᵀ) *ᵥ e)^2 ≤ T*normSq r := by
  let Q := centeredColumns F e m
  let S := K+t • vecMulVec (K *ᵥ m) (K *ᵥ m)
  have hS : S.IsSymm := by
    change (K+t • vecMulVec _ _)ᵀ=_
    simp only [transpose_add,transpose_smul,transpose_vecMulVec,hK.eq,S]
  have hg : Qᵀ*Q=diagonal m-vecMulVec m m := (centered_gram F e m he hm).trans (by rw [hgram])
  have bound := lift_quadratic_le Q S hS hT (fun l hl => by rw [hg]; exact quartic l hl) r
  change r ⬝ᵥ (Q*S*Qᵀ) *ᵥ r ≤ _ at bound
  rw [lifted_bilinear,show Qᵀ *ᵥ r=Fᵀ *ᵥ r from centered_perp F e r m hr] at bound
  rw [lifted_bilinear,hm]
  change r ⬝ᵥ (F*K*Fᵀ) *ᵥ r+_ ≤ _
  rw [lifted_bilinear]
  simp only [S,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (K *ᵥ m) (Fᵀ *ᵥ r)] at bound
  linarith only [bound]

end
end RightSpread.Five
end

-- module FiveMatrices
section
namespace RightSpread
open NLA.Statements.SP08 Matrix RightCore
noncomputable section

/-- Coordinates 0,1,2,3,4 are the masses x,y,p,z,w. Coordinate 5 adjoins zero. -/
def fiveMask (i j : Fin 6) : ℝ :=
  if (i=0 ∧ j=0) ∨ ((i=2 ∨ i=4) ∧ (j=2 ∨ j=4)) ∨
      (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) then 1 else 0

def fiveMassVector (x y p z w : ℝ) : Fin 6 → ℝ :=
  ![Real.sqrt x, Real.sqrt y, Real.sqrt p, Real.sqrt z, Real.sqrt w, 0]

def fiveQuotient (x y p z w b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => fiveMassVector x y p z w i * (1-b*fiveMask i j) * fiveMassVector x y p z w j

theorem fiveMask_symm (i j : Fin 6) : fiveMask i j = fiveMask j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem fiveQuotient_symm (x y p z w b : ℝ) : (fiveQuotient x y p z w b).IsSymm := by
  ext i j
  change fiveMassVector _ _ _ _ _ j * (1-b*fiveMask j i) * fiveMassVector _ _ _ _ _ i = _
  rw [fiveMask_symm j i]
  unfold fiveQuotient
  ring

/-- The low-entry mask weighted by the square roots of the masses. -/
def fiveLow (e : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => e i*fiveMask i j*e j

theorem fiveLow_symm (e : Fin 6 → ℝ) : (fiveLow e).IsSymm := by
  ext i j
  change e j*fiveMask j i*e i=e i*fiveMask i j*e j
  rw [fiveMask_symm j i]
  ring

theorem fiveLow_dom {e : Fin 6 → ℝ} (h : ∀ i, 0≤e i) (i j : Fin 6) :
    |fiveLow e i j| ≤ e i*e j := by
  unfold fiveLow fiveMask
  split <;> simp [abs_of_nonneg (h i),abs_of_nonneg (h j),abs_mul,mul_nonneg (h i) (h j)]

theorem fiveQuadratic (x y p z w b : ℝ) (v : Fin 6 → ℝ) :
    quadratic (fiveQuotient x y p z w b) v =
    (fiveMassVector x y p z w ⬝ᵥ v)^2-b*quadratic (fiveLow (fiveMassVector x y p z w)) v := by
  let e := fiveMassVector x y p z w
  have eq : fiveQuotient x y p z w b = vecMulVec e e - b • fiveLow e := by
    ext i j
    change e i*(1-b*fiveMask i j)*e j = e i*e j-b*(e i*fiveMask i j*e j)
    ring
  rw [eq]
  change quadratic (vecMulVec e e - b • fiveLow e) v = (e ⬝ᵥ v)^2-b*quadratic (fiveLow e) v
  simp only [quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm v e,pow_two]

def activeMass (x p z w : ℝ) : Fin 4 → ℝ := ![x,p,z,w]

def activeIndex : Fin 4 → Fin 6 := ![0,2,3,4]

def activeColumns (e : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  fun i j => if activeIndex j=i then e i else 0

def activeKernel : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,1,0,1; 0,0,0,1; 0,1,1,1]

theorem activeKernel_symm : activeKernel.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fiveLow_factor (e : Fin 6 → ℝ) :
    fiveLow e=activeColumns e*activeKernel*(activeColumns e)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fiveLow,fiveMask,activeColumns,activeKernel,activeIndex,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ]

theorem active_data {x y p z w : ℝ}
    (hx : 0≤x) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w) :
    let e := fiveMassVector x y p z w
    let m := activeMass x p z w
    (activeColumns e)ᵀ *ᵥ e=m ∧ (activeColumns e)ᵀ*(activeColumns e)=diagonal m := by
  dsimp only
  constructor
  · ext j
    fin_cases j <;> simp [fiveMassVector,activeColumns,activeIndex,activeMass,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ,Matrix.transpose_apply,←sq,Real.sq_sqrt,hx,hp,hz,hw]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fiveMassVector,activeColumns,activeIndex,activeMass,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,←sq,
      Real.sq_sqrt,hx,hp,hz,hw]

def fiveDensity (x p z w : ℝ) := x^2+(p+w)^2+2*w*z
def fiveVariance (x p z w : ℝ) :=
  x^3+p*(p+w)^2+z*w^2+w*(p+z+w)^2-(fiveDensity x p z w)^2

theorem five_moments {x y p z w : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w) (total : x+y+p+z+w=1) :
    let e := fiveMassVector x y p z w
    let H := fiveLow e
    quadratic H e=fiveDensity x p z w ∧
      normSq (H *ᵥ e-quadratic H e • e)=fiveVariance x p z w := by
  let e := fiveMassVector x y p z w
  let F := activeColumns e
  let m := activeMass x p z w
  let h := activeKernel *ᵥ m
  obtain ⟨hm,hg⟩ := active_data (y:=y) hx hp hz hw
  change Fᵀ *ᵥ e=m at hm
  change Fᵀ*F=diagonal m at hg
  have he : normSq e=1 := by
    simpa [normSq_eq,e,fiveMassVector,Fin.sum_univ_succ,Real.sq_sqrt,hx,hy,hp,hz,hw,add_assoc] using total
  have hD : quadratic (fiveLow e) e=fiveDensity x p z w := by
    rw [fiveLow_factor]
    change e ⬝ᵥ (F*activeKernel*Fᵀ) *ᵥ e=_
    rw [Five.lifted_bilinear,hm]
    simp [m,activeMass,fiveDensity,activeKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  refine ⟨hD,?_⟩
  change normSq (fiveLow e *ᵥ e-quadratic (fiveLow e) e • e)=_
  rw [Five.variance_eq _ _ he,hD]
  have hh : fiveLow e *ᵥ e=F *ᵥ h := by
    rw [fiveLow_factor]
    change (F*activeKernel*Fᵀ) *ᵥ e=_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hm]
  rw [hh]
  have hsq : normSq (F *ᵥ h)=h ⬝ᵥ (diagonal m) *ᵥ h := by
    change (F *ᵥ h) ⬝ᵥ (F *ᵥ h)=_
    rw [dotProduct_comm (F *ᵥ h) (F *ᵥ h),dotProduct_mulVec,←Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec,hg,dotProduct_comm]
  rw [hsq]
  simp [h,m,activeMass,activeKernel,fiveVariance,Matrix.mulVec,Matrix.diagonal_apply,
    dotProduct,Fin.sum_univ_succ]
  ring

end
end RightSpread
end

-- module FivePolynomial
section
namespace RightSpread.Five
open Matrix
noncomputable section

/-- The pencil λI−K diag(m)+h cᵀ, where h=Km. -/
def pencil (l x p z w A B C D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![l-x+x*A, x*B, x*C, x*D;
     (p+w)*A, l-p+(p+w)*B, (p+w)*C, -w+(p+w)*D;
     w*A, w*B, l+w*C, -w+w*D;
     (p+z+w)*A, -p+(p+z+w)*B, -z+(p+z+w)*C, l-w+(p+z+w)*D]

def baseCubic (l p z w : ℝ) := l^3-(p+w)*l^2-w*z*l+p*w*z
def cofactorP (l p z w : ℝ) := (p+w)*l^2+l*w*z-p*w*z
def cofactorZ (l p z w : ℝ) := w*(l^2+l*z-p*z)
def cofactorW (l p z w : ℝ) := (p+z+w)*l^2-l*p*z+l*w*z-p*w*z

theorem pencil_det (l x p z w A B C D : ℝ) :
    (pencil l x p z w A B C D).det =
    (l-x)*baseCubic l p z w + A*x*baseCubic l p z w +
      (l-x)*(B*cofactorP l p z w+C*cofactorZ l p z w+D*cofactorW l p z w) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [pencil,Fin.succAbove,baseCubic,cofactorP,cofactorZ,cofactorW]
  ring

def gramProduct (x p z w t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m := activeMass x p z w
  let h := activeKernel *ᵥ m
  (activeKernel+t • vecMulVec h h)*(diagonal m-vecMulVec m m)

/-- Algebraic reduction to a rank-one perturbation of the sparse pencil. -/
theorem pencil_eq (x p z w t l : ℝ) :
    let c := fun m h => m*(1+t*(fiveDensity x p z w-h))
    Matrix.scalar (Fin 4) l-gramProduct x p z w t =
      pencil l x p z w (c x x) (c p (p+w)) (c z w) (c w (p+z+w)) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil,gramProduct,activeMass,activeKernel,fiveDensity,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,Fin.sum_univ_succ,Matrix.scalar_apply,
      Matrix.diagonal_apply] <;> ring

def baseF (l x p z w : ℝ) := l*(l-x)*baseCubic l p z w

/-- The unperturbed centered quartic, on the unit mass simplex. -/
def baseG (l x y p z w : ℝ) :=
  l^4+(-2*p*x-p*y-p*z-2*w*x-w*y+w*z-x*y-x*z)*l^3
    +(-p*w*z+p*x*y+p*x*z+w*x*y-2*w*x*z-w*y*z)*l^2
    +w*z*(2*p*x+p*y+x*y)*l-p*w*x*y*z

def endpointQuartic (l x y p z w t : ℝ) :=
  (1+t*(fiveDensity x p z w-l))*baseG l x y p z w+t*baseF l x p z w

theorem gram_charpoly {x y p z w : ℝ} (total : x+y+p+z+w=1) (t l : ℝ) :
    (gramProduct x p z w t).charpoly.eval l=endpointQuartic l x y p z w t := by
  rw [Matrix.eval_charpoly,pencil_eq,pencil_det]
  have hy : y=1-x-p-z-w := by linarith only [total]
  rw [hy]
  unfold endpointQuartic baseG baseF fiveDensity baseCubic cofactorP cofactorZ cofactorW
  ring

end
end RightSpread.Five

namespace RightSpread
noncomputable def fiveTestThreshold (x p z w d t : ℝ) :=
  fiveDensity x p z w+1/8-501/1000*d^2+t*(3/128-112182/100000*fiveVariance x p z w)

end RightSpread
end

-- module ExactSize
section
namespace RightSpread
open Matrix NLA.Statements.SP08

/-- A simultaneous permutation of rows and columns preserves the spectrum, hence the spread. -/
theorem perm_spread {n k : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, A i j = candidate n k a (e i) (e j)) :
    spread A=spread (candidate n k a) := by
  have eq : A = (Matrix.reindexAlgEquiv ℝ ℝ e.symm) (candidate n k a) := by ext i j; exact he i j
  have hs : spectrum ℝ A = spectrum ℝ (candidate n k a) := eq ▸ AlgEquiv.spectrum_eq _ _
  unfold spread; rw [hs]

theorem classify_single {a : ℝ} (hl : -1 < a) (hu : a < 1)
    {n : ℕ} (hn2 : 2 ≤ n)
    {k : ℕ} (hk : IsBestSize n k a) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A)     (single : ∃ j : ℕ, 0 < j ∧ j < n ∧ ∃ e : Equiv.Perm (Fin n),
        ∀ i i', A i i' = candidate n j a (e i) (e i')) :
    spread A=Real.sqrt (candSq n k a) ∧
      (∃ j : ℕ, IsBestSize n j a ∧ ∃ e : Equiv.Perm (Fin n), ∀ u v, A u v=candidate n j a (e u) (e v)) ∧
      A.rank=2 := by
  have hOne : a<1 := by linarith
  obtain ⟨j,hj,hjn,e,he⟩ := single
  obtain ⟨hkl,hku⟩ := best_interior (by linarith : -1<a) hu hn2 hk
  have hval := (perm_spread e he).trans (candidate_value hOne hj hjn)
  have hle := hmax _ (cand_mem hOne.le n k)
  rw [candidate_value hOne hkl hku,hval] at hle
  have heq := le_antisymm hle (Real.sqrt_le_sqrt (hk.2 j hjn.le))
  have hk0 : 0 ≤ candSq n k a := by
    have H := hk.2 0 (Nat.zero_le n)
    simpa [candSq] using (show 0 ≤ candSq n 0 a by simp [candSq]).trans H
  have hj0 : 0 ≤ candSq n j a := by
    have eq : candSq n j a=((n:ℝ)-(1-a)*j)^2+4*(1-a)*j*((n:ℝ)-j) := by unfold candSq; ring
    rw [eq]; have hj' : (j:ℝ) ≤ n := by exact_mod_cast hjn.le
    have := sub_nonneg.mpr hj'; have := sub_nonneg.mpr hOne.le; positivity
  have eq := congrArg (fun x : ℝ => x^2) heq
  simp only [Real.sq_sqrt hk0,Real.sq_sqrt hj0] at eq
  refine ⟨hval.trans heq.symm,⟨j,⟨hjn.le,fun u hu => (hk.2 u hu).trans_eq eq⟩,e,he⟩,?_⟩
  have eq' : A = Matrix.submatrix (candidate n j a) e e := by ext u v; exact he u v
  rw [eq',Matrix.rank_submatrix,candidate_rank hOne hj hjn]

def ExactAtSize (n k : ℕ) (a : ℝ) : Prop :=
  let target := Real.sqrt (candSq n k a)
  spread (candidate n k a) = target ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      spread A ≤ target ∧
      (spread A = target ↔ ∃ j : ℕ, IsBestSize n j a ∧
        ∃ e : Equiv.Perm (Fin n), ∀ i i', A i i' = candidate n j a (e i) (e i')) ∧
      (spread A = target → A.rank = 2)

theorem exact_of_single {n k : ℕ} {a : ℝ} (hl : -1<a) (hu : a<1) (hn2 : 2 ≤ n)
    (hk : IsBestSize n k a)
    (single : ∀ A : Matrix (Fin n) (Fin n) ℝ, EntryInterval a A →
      (∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) →
      ∃ j : ℕ, 0 < j ∧ j < n ∧ ∃ e : Equiv.Perm (Fin n),
        ∀ i i', A i i'=candidate n j a (e i) (e i')) : ExactAtSize n k a := by
  have classify {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
      (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :=
    classify_single hl hu hn2 hk ha hm (single A ha hm)
  have hOne : a<1 := by linarith
  obtain ⟨hkl,hku⟩ := best_interior (by linarith : -1<a) hu hn2 hk
  refine ⟨candidate_value hOne hkl hku,?_⟩
  intro A ha
  obtain ⟨B,hB,hm⟩ := interval_attains hOne.le (by omega : 0<n)
  have hval := (classify hB hm).1
  refine ⟨(hm A ha).trans_eq hval,?_,?_⟩
  · constructor
    · intro he
      exact (classify ha fun C hc => (hm C hc).trans_eq (hval.trans he.symm)).2.1
    · rintro ⟨j,hj,e,he⟩
      obtain ⟨hjl,hju⟩ := best_interior (by linarith : -1<a) hu hn2 hj
      have eq := le_antisymm (hk.2 j hj.1) (hj.2 k hk.1)
      exact (perm_spread e he).trans ((candidate_value hOne hjl hju).trans (congrArg Real.sqrt eq))
  · intro he
    exact (classify ha fun C hc => (hm C hc).trans_eq (hval.trans he.symm)).2.2

end RightSpread

-- The middle and the banks state their results as `IntervalSpread.ExactAtSize`.
namespace IntervalSpread
export RightSpread (ExactAtSize classify_single exact_of_single)
end IntervalSpread
end
