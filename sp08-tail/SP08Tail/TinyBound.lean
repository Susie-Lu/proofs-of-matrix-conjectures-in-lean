import SP08Tail.Generated.TinyTable

/-!
`tiny_loss` — the branch the top-level argument takes for `n ≤ 10` — proved from the generated table by
blocks and chords.
-/

-- module TinyComparison
section
namespace IntervalSpread.WordFlow.Finite
open Matrix SP08 NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1500000

theorem chord {n : ℕ} (hn : 0<n) {A M : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) (hm : M.IsHermitian) {r U : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (line : ∀ i j, A i j = 1-r+r*M i j) (bound : spread M ≤ U) :
    spread A ≤ (1-r)*n+r*U := by
  let e := fun _ : Fin n => (1:ℝ)
  have eq : A=(1-r) • vecMulVec e e + r • M := by
    ext i j
    simpa [vecMulVec,e] using line i j
  have form (z : Fin n → ℝ) : quadratic A z =
      (1-r)*(e ⬝ᵥ z)^2+r*quadratic M z := by
    rw [eq]
    simp only [quadratic,Matrix.add_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm z e]
    ring
  obtain ⟨low,high⟩ := spectrum_extremes hn ha
  obtain ⟨u,hu,eu⟩ := unit_eigenvector ha high
  obtain ⟨v,hv,ev⟩ := unit_eigenvector ha low
  have uu := form u
  have vv := form v
  rw [quadratic_eigen eu,hu,mul_one] at uu
  rw [quadratic_eigen ev,hv,mul_one] at vv
  have ub := (rayleigh_bounds hm u).2
  have lb := (rayleigh_bounds hm v).1
  rw [hu,mul_one] at ub
  rw [hv,mul_one] at lb
  have c := Five.dot_sq_le e u
  have ne : normSq e=n := by simp [normSq_eq,e]
  rw [ne,hu,mul_one] at c
  have le : quadratic M u-quadratic M v ≤ U := by
    unfold spread at bound
    linarith only [bound,ub,lb]
  unfold spread
  linarith only [uu,vv,mul_le_mul_of_nonneg_left le hr,
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hr1),
    mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg (e ⬝ᵥ v))]

theorem from_table {n W B T : ℕ} (tab : ∀ j ≤ n, ∃ p, checkSplit n W B T j p=true)
    (hw : 0<W) (hB : 0<B) {b : ℝ} (hb : 0<b) (cap : b ≤ (B:ℝ)/W)
    (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ} (sym : A.IsSymm)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (mixed : ¬ NoMixed (1-b) A) :
    spread A ≤ (1-b/((B:ℝ)/W))*n + b/((B:ℝ)/W)*((T:ℝ)/W) := by
  let q : ℝ := (B:ℝ)/W
  have hq : 0<q := by unfold q; positivity
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1-q/b*(1-A i j)
  have sm : M.IsSymm := by
    ext i j
    change 1-q/b*(1-A j i)=1-q/b*(1-A i j)
    rw [sym.apply i j]
  have line (i j) : A i j = 1-b/q+b/q*M i j := by
    change A i j = 1-b/q+b/q*(1-q/b*(1-A i j))
    field_simp
    ring
  obtain ⟨l,m,E,X,Y,enc⟩ := ordered_word_encoding sym ends word
  have mix := encoded_hasYX hb.ne' E X Y enc mixed
  have size : l+m=n := by simpa using Fintype.card_congr E
  obtain ⟨a,check⟩ := split_witness X Y size mix tab
  have enc' : M.submatrix E E=Matrix.of (fun (_ _ : Fin l ⊕ Fin m) => (1:ℝ))-
      q • fromBlocks (unitMask X) 0 0 (unitMask Y) := by
    ext i j
    have eq := congrFun (congrFun enc i) j
    simp only [M,submatrix_apply,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at eq ⊢
    rw [eq]
    field_simp
    ring
  exact chord hn (show A.IsHermitian from sym) (show M.IsHermitian from sm)
    (div_pos hb hq).le ((div_le_one hq).2 cap) line
    (checked_bound E X Y hw hB hn sm (encoded_paired E X Y enc') check)

theorem by_block {n k j W B T : ℕ} {b : ℝ} (hb : 0<b)
    (hn : 0<n) (hk : IsBestSize n k (1-b))
    {A : Matrix (Fin n) (Fin n) ℝ} (sym : A.IsSymm)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (mixed : ¬ NoMixed (1-b) A)
    (tab : ∀ i ≤ n, ∃ p, checkSplit n W B T i p=true)
    (hw : 0<W) (hB : 0<B) (cap : b ≤ (B:ℝ)/W)
    (hj : j ≤ n)
    (cmp : ((1-b/((B:ℝ)/W))*n + b/((B:ℝ)/W)*((T:ℝ)/W))^2 < candSq n j (1-b)) :
    spread A < Real.sqrt (candSq n k (1-b)) :=
  lt_of_le_of_lt (from_table tab hw hB hb cap hn sym ends word mixed)
    (Real.lt_sqrt_of_sq_lt (lt_of_lt_of_le cmp (hk.2 j hj)))

/-- Each row includes the proof that all splits at the listed order pass. -/
private structure Block where
  n : ℕ
  j : ℕ
  W : ℕ
  B : ℕ
  T : ℕ
  checked : ∀ i ≤ n, ∃ p, checkSplit n W B T i p = true
  hw : 0 < W
  hB : 0 < B
  hj : j ≤ n

private def blocks : List Block :=
  [⟨2, 1, 20000, 2800, 40000, table2, by decide, by decide, by decide⟩,
   ⟨3, 1, 30000, 4200, 91400, table3, by decide, by decide, by decide⟩,
   ⟨4, 1, 40000, 5600, 162800, table4, by decide, by decide, by decide⟩,
   ⟨5, 1, 50000, 7000, 254200, table5, by decide, by decide, by decide⟩,
   ⟨6, 2, 60000, 4200, 362800, table6a, by decide, by decide, by decide⟩,
   ⟨6, 2, 60000, 8400, 365684, table6, by decide, by decide, by decide⟩,
   ⟨7, 2, 70000, 9800, 498400, table7, by decide, by decide, by decide⟩,
   ⟨8, 2, 80000, 11200, 651200, table8, by decide, by decide, by decide⟩,
   ⟨9, 2, 90000, 12600, 824000, table9, by decide, by decide, by decide⟩,
   ⟨10, 3, 100000, 14000, 1016800, table10, by decide, by decide, by decide⟩]

/-- Only order six needs two chords. Use the shorter chord through b = 7/100. -/
private theorem select_block {n : ℕ} {b : ℝ} (hb : 0 < b) (hB : b < 7/50)
    (hn : 2 ≤ n) (hn' : n ≤ 10) :
    ∃ i : Fin blocks.length, let r := blocks[i];
      r.n = n ∧ b ≤ (r.B : ℝ)/r.W ∧
      ((1-b/((r.B:ℝ)/r.W))*n + b/((r.B:ℝ)/r.W)*((r.T:ℝ)/r.W))^2 < candSq n r.j (1-b) := by
  have pos := mul_pos hb hb
  by_cases six : n = 6
  · subst n
    by_cases h : b ≤ 7/100
    · refine ⟨⟨4, by decide⟩, rfl, ?_, ?_⟩ <;> norm_num [blocks, candSq] <;> linarith
    · have extra := mul_lt_mul_of_pos_left (lt_of_not_ge h) hb
      refine ⟨⟨5, by decide⟩, rfl, ?_, ?_⟩ <;> norm_num [blocks, candSq] <;> linarith
  have len : blocks.length = 10 := rfl
  refine ⟨⟨if n < 6 then n-2 else n-1, by split <;> omega⟩, ?_⟩
  interval_cases n <;> first | contradiction | (norm_num [blocks, candSq] <;> (try constructor) <;> linarith)

theorem tiny_loss {n k : ℕ} {b : ℝ} (hb : 0<b) (hB : b<7/50)
    (hn : 2 ≤ n) (hn' : n ≤ 10) (hk : IsBestSize n k (1-b))
    {A : Matrix (Fin n) (Fin n) ℝ} (sym : A.IsSymm)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (mixed : ¬ NoMixed (1-b) A) : spread A < Real.sqrt (candSq n k (1-b)) := by
  obtain ⟨i, hi⟩ := select_block hb hB hn hn'
  let r := blocks[i]
  obtain ⟨eq, cap, cmp⟩ := hi
  change r.n = n at eq
  refine by_block hb (by omega) hk sym ends word mixed ?_ r.hw r.hB cap ?_ cmp
  · rw [← eq]
    exact r.checked
  · rw [← eq]
    exact r.hj
end
end IntervalSpread.WordFlow.Finite
end
