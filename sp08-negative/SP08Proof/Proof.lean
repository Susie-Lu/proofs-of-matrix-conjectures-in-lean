import SP08Proof.Statement

-- module TailBudget
section
namespace IntervalSpread

/-- `TailOK t u b x` bounds the rounding loss `b*x` so that `unified_box` bounds the
    norms of the positive part and the full interior spectrum by `b*t` and `b*u`, respectively. -/
def TailOK (t u b x : ℝ) : Prop :=
  (3-b)*x ≤ 4*t^2 ∧ (3-b)*x ≤ 2*b*u^2

theorem tail_uniform {t u l b : ℝ} (lb : l ≤ b) (hb : b ≤ 2)
    (h : TailOK t u l ((4-l)/4)) : TailOK t u b ((4-b)/4) := by
  have mono : (3-b)*((4-b)/4) ≤ (3-l)*((4-l)/4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have step : 2*l*u^2 ≤ 2*b*u^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
  exact ⟨mono.trans h.1,(mono.trans h.2).trans step⟩

/-- For a fixed witness `j`, the endpoint inequalities imply `TailOK` throughout `[l, h]`.
    For `y b ≤ 0` use the left endpoint. For `y b ≥ 0`, the factors `y b * (3-b)`
    and `y b / b` are increasing under the stated hypotheses. -/
theorem tail_endpoints {t u l b h n j : ℝ} (hl : 1 ≤ l) (lb : l ≤ b)
    (bh : b ≤ h) (hh : h ≤ 2) (hj : 0 ≤ j)
    (left : n ≤ 4*j) (right : n-(4-h)*j ≤ (3-h)*j)
    (low : TailOK t u l ((n-(4-l)*j)^2/(4-l)))
    (high : TailOK t u h ((n-(4-h)*j)^2/(4-h))) :
    TailOK t u b ((n-(4-b)*j)^2/(4-b)) := by
  let y := fun x : ℝ => n-(4-x)*j
  have dl : 0 < 4-l := by linarith
  have db : 0 < 4-b := by linarith
  have dh : 0 < 4-h := by linarith
  have bb : 0 < b := by linarith
  have hp : 0 < h := by linarith
  change TailOK t u b (y b ^ 2 / (4-b))
  by_cases hy : y b ≤ 0
  · have le : y l ≤ y b := by dsimp [y]; nlinarith only [mul_nonneg (sub_nonneg.mpr lb) hj]
    have sq : y b ^ 2 ≤ y l ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ -y l-y b by linarith)]
    have mono : (3-b)/(4-b) ≤ (3-l)/(4-l) := by
      rw [div_le_div_iff₀ db dl]; nlinarith only [lb]
    have m := mul_le_mul mono sq (sq_nonneg _) (div_nonneg (by linarith) dl.le)
    have mm : (3-b)*(y b^2/(4-b)) ≤ (3-l)*(y l^2/(4-l)) := by
      simpa only [div_mul_eq_mul_div, ← mul_div_assoc] using m
    exact ⟨mm.trans low.1, (mm.trans low.2).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right lb (sq_nonneg u)])⟩
  have yb := le_of_not_ge hy
  have yh : y b ≤ y h := by dsimp [y]; nlinarith only [mul_nonneg (sub_nonneg.mpr bh) hj]
  have m : (3-b)*y b ≤ (3-h)*y h := by
    have he : y h ≤ (3-b)*j := right.trans (mul_le_mul_of_nonneg_right (by linarith) hj)
    dsimp [y] at he ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr he)]
  have byh : h*y b ≤ b*y h := by
    dsimp [y]; nlinarith only [mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr left)]
  have pos : 0 ≤ (3-h)*y h := mul_nonneg (by linarith) (yb.trans yh)
  have aux : h*((3-b)*(y b ^ 2/(4-b))) ≤ b*((3-h)*(y h ^ 2/(4-h))) := by
    have prod := mul_le_mul m byh (mul_nonneg hp.le yb) pos
    have num : h*((3-b)*y b^2) ≤ b*((3-h)*y h^2) := by nlinarith only [prod]
    simp only [← mul_div_assoc]
    have ph : 0 ≤ 3-h := by linarith
    exact (div_le_div_of_nonneg_right num db.le).trans
      (div_le_div_of_nonneg_left (by positivity) dh (by linarith))
  have z : (3-b)*(y b ^ 2/(4-b)) ≤ (3-h)*(y h ^ 2/(4-h)) := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    exact aux.trans (mul_le_mul_of_nonneg_right bh
      (mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) dh.le)))
  refine ⟨z.trans high.1,(mul_le_mul_iff_of_pos_left hp).mp ?_⟩
  have hi : (3-h)*(y h ^ 2/(4-h)) ≤ 2*h*u^2 := high.2
  nlinarith only [aux,mul_le_mul_of_nonneg_left hi bb.le]

end IntervalSpread
end

-- module BandData
section
namespace IntervalSpread

noncomputable section

/-- A window is the closed interval `[L, H]` for `b = 1 - a`, applicable at order `N`
    if `N < 28` and at all orders at least `N` otherwise. `UnifiedRow.Valid` certifies the
    row inequalities. `UnifiedRow.At` checks the order and parameter and supplies a
    rounding bound satisfying `TailOK`. -/
structure UnifiedRow where
  -- Reference order `min n 28` in `Valid.order` and `Valid.count`.
  -- In row 11, `gap² - u²(N - 2)` is about 1.471 at 28 and about -3.26 at 27.
  N : ℕ
  -- `Valid.count` caps this clique bound. `Valid.mixed_margin` and the `Valid.four` determinants bound it below.
  -- At N=28, row 11 fails `Valid.count` at 14 and `Valid.mixed_margin` at 12.
  p : ℕ
  -- Left endpoint, initially 1 and then the previous `H`, with `Valid.lo` and `Valid.cut_lo`.
  -- In row 6 the first `Valid.four` determinant margin is 0.000997… at L=11/10 and is negative at 1.
  L : ℝ
  -- `Valid.hi` caps the right endpoint at 2. Rows 0 and 3 meet `Valid.residual` at H=15/8.
  -- The smallest `Valid.mixed_bound` margin `1 - H*t` is 0.1 in row 3.
  H : ℝ
  -- Coefficient for the center and trace bounds. Take the least nonnegative multiple of 1/10000
  -- satisfying `Valid.alpha_sq`. At 1633/1000 the margin `3α² - 8` is 0.000067.
  α : ℝ
  -- Switch between rounding bounds. `Valid.cut_lo` and `Valid.cut_hi` allow either endpoint.
  -- Both bounds satisfy `TailOK` at an interior cut. In row 8 the uniform bound leaves 0.000573… in `4t²`.
  cut : ℝ
  -- Norm bound for the positive part of the interior spectrum in units of `b`, with a lower bound from `TailOK`.
  -- `Valid.mixed_slope` requires t < (√5-1)/2. Row 11 is closest at 0.6124, with 0.003892… in `Valid.mixed_margin`.
  t : ℝ
  -- Bound on the norm of the interior spectrum in units of `b`, with a lower bound from `TailOK`.
  -- Only row 1 has H=2. There `Valid.residual` requires u < 2/5, and 799/2000 leaves 0.0005 of slack.
  u : ℝ

def UnifiedRow.gap (w : UnifiedRow) : ℝ :=
  (1 - 1 / (4-w.H))*w.N - ((w.p:ℝ)-1) - w.u*w.α

def UnifiedRow.X (w : UnifiedRow) : ℝ := (1/w.L+16*w.u/w.p)/25
def UnifiedRow.Y (w : UnifiedRow) : ℝ := w.u/w.p

def UnifiedRow.E (w : UnifiedRow) : ℝ := if w.N=4 then 5 else 13

@[mk_iff rowChecks]
structure UnifiedRow.Valid (w : UnifiedRow) : Prop where
  order : 2 ≤ w.N
  p_pos : 0 < w.p
  lo : 1 ≤ w.L
  hi : w.H ≤ 2
  alpha_nonneg : 0 ≤ w.α
  t_pos : 0 < w.t
  u_pos : 0 < w.u
  cut_lo : w.L ≤ w.cut
  cut_hi : w.cut ≤ w.H
  u_lt : w.u < 1
  alpha_sq : 8 ≤ 3*w.α^2
  count :
    w.p=1 ∨ (w.u^2 ≤ w.gap ∧ w.u^2*((w.N:ℝ)-2) < w.gap^2) ∨
    (w.N=4 ∧ w.p=2 ∧ w.u*w.α < 3/2) ∨
    (w.N=7 ∧ w.p=3 ∧ w.H ≤ 4/3 ∧ w.u*w.α ≤ 6/5)
  mixed_bound : w.H * w.t < 1
  mixed_slope : 0 < 1 - w.t - w.t ^ 2
  mixed_margin : w.t^2*(1-w.t) < (((max w.p 2:ℕ):ℝ)-1-(w.H-1)*w.t) * (1 - w.t - w.t ^ 2)
  four : (w.N < 28 ∧ w.N≤w.p+2) ∨
    (0 < 1-w.u-w.X ∧ (-w.X)^2 < (1-w.u-w.X)*(1-w.u/2-w.X) ∧
     0 < 1-w.u-w.Y ∧ (-w.Y/2)^2 < (1-w.u-w.Y)*(7/4-5*w.u/4-w.Y/4))
  residual : w.H ≤ 15/8 ∨ w.u < 2/5

structure UnifiedRow.At (w : UnifiedRow) (n : ℕ) (b : ℝ) : Prop where
  order : w.N ≤ n
  exactN : w.N < 28 → n=w.N
  lower : w.L ≤ b
  upper : b ≤ w.H
  rounding : TailOK w.t w.u b ((4-b)/4) ∨
    ∃ j : ℕ, j ≤ n ∧ TailOK w.t w.u b (((n:ℝ)-(4-b)*j)^2/(4-b))


end
end IntervalSpread
end

-- module BandTable
section
namespace IntervalSpread
noncomputable section

/-- The rows are numbered from zero. Each supplies the clique bound, right endpoint,
    cut and spectral coefficients. The order and the left endpoint come from the chain. -/
def certificateRow (m : ℕ) (lo : ℝ) (i : Fin 12) : UnifiedRow :=
  match i.val with
  | 0 => ⟨m,1,lo,(15/8),1633/1000,(15/8),(41/100),(29/50)⟩
  | 1 => ⟨m,1,lo,2,1633/1000,(15/8),(39/100),(799/2000)⟩
  | 2 => ⟨m,2,lo,(39/25),1633/1000,(4/3),(66/125),(323/500)⟩
  | 3 => ⟨m,2,lo,(15/8),1633/1000,(38/25),(12/25),(11/20)⟩
  | 4 => ⟨m,2,lo,(33/25),1633/1000,(33/25),(41/100),(29/50)⟩
  | 5 => ⟨m,3,lo,(11/10),1633/1000,(11/10),(49/100),(33/50)⟩
  | 6 => ⟨m,3,lo,(33/25),1633/1000,(6/5),(281/500),(29/40)⟩
  | 7 => ⟨m,3,lo,(38/25),1633/1000,(33/25),(531/1000),(327/500)⟩
  | 8 => ⟨m,4,lo,(6/5),1633/1000,(8/7),(72/125),(381/500)⟩
  | 9 => ⟨m,5,lo,(6/5),1633/1000,(10/9),(117/200),(157/200)⟩
  | 10 => ⟨m,6,lo,(6/5),1633/1000,(18/17),(299/500),(411/500)⟩
  | _ => ⟨m,13,lo,(6/5),1633/1000,1,(1531/2500),(867/1000)⟩

/-- The second component is a rounding witness, ignored when the cut equals the left endpoint. -/
def certificateChain (m : ℕ) : List (Fin 12 × ℕ) :=
  match m with
  | 2 => [(0,1),(1,0)]
  | 3 => [(1,1)]
  | 4 => [(2,1),(1,2)]
  | 5 => [(4,2),(1,2)]
  | 6 => [(3,2),(1,0)]
  | 7 => [(5,2),(6,2),(3,3),(1,0)]
  | _ =>
    let j := (m+1)/3
    let tail : List (Fin 12 × ℕ) := [(7,0),(3,0),(1,0)]
    if m < 10 then (4,j) :: tail else
    let first : Fin 12 := if m < 13 then 8 else if m < 16 then 9 else if m < 28 then 10 else 11
    (first,j) :: (6,0) :: tail

end
end IntervalSpread
end

-- module BandCoverage
section
namespace IntervalSpread

noncomputable section
/-! Coverage means every `n ≥ 2` and `1 ≤ b ≤ 2` admits a row that is both `Valid`
    and `At n b`. `all_cover_simplified` proves this by joining consecutive windows
    from `1` to `2` for each reference order `min n 28`. -/
def WitnessOK (m : ℕ) (w : UnifiedRow) (j : ℕ) : Prop :=
  w.cut = w.L ∨ (m < 28 ∧ j ≤ m ∧ (m:ℝ) ≤ 4*j ∧
      (m:ℝ)-(4-w.cut)*j ≤ (3-w.cut)*j ∧
      TailOK w.t w.u w.L (((m:ℝ)-(4-w.L)*j)^2/(4-w.L)) ∧
      TailOK w.t w.u w.cut (((m:ℝ)-(4-w.cut)*j)^2/(4-w.cut)))

/-- `WitnessOK` checks the same rounding integer at both endpoints below the cut.
    Above the cut, `tail_uniform` extends the worst-case nearest-integer bound. -/
def CertificateBand (m : ℕ) (lo : ℝ) (w : UnifiedRow) (j : ℕ) : Prop :=
  w.Valid ∧ w.N = m ∧ w.L = lo ∧
    ((w.cut = w.H ∧ w.L < w.H) ∨ TailOK w.t w.u w.cut ((4-w.cut)/4)) ∧
    WitnessOK m w j

/-- Consecutive bands meet at their upper endpoints, and the last reaches 2. -/
def CertificateChainValid (m : ℕ) (lo : ℝ) : List (Fin 12 × ℕ) → Prop
  | [] => False
  | [(i,j)] => CertificateBand m lo (certificateRow m lo i) j ∧ 2 ≤ (certificateRow m lo i).H
  | (i,j) :: s :: rest =>
      CertificateBand m lo (certificateRow m lo i) j ∧
        CertificateChainValid m (certificateRow m lo i).H (s :: rest)

theorem certificate_band_sound {m n j : ℕ} {lo b : ℝ} {w : UnifiedRow}
    (hmn : m ≤ n) (hexact : m < 28 → n = m)
    (C : CertificateBand m lo w j) (hl : lo ≤ b) (hh : b ≤ w.H)
    : w.At n b := by
  obtain ⟨V,rfl,rfl,top,bot⟩ := C
  have lb := hl
  refine ⟨hmn, hexact, lb, hh, ?_⟩
  by_cases hw : w.cut = w.L
  · have ht : TailOK w.t w.u w.cut ((4-w.cut)/4) := by
      rcases top with h|h
      · exact False.elim (by exact (ne_of_lt h.2) (hw.symm.trans h.1))
      exact h
    exact Or.inl (tail_uniform (le_trans (le_of_eq hw) lb) (hh.trans V.hi) ht)
  by_cases h : b ≤ w.cut
  · obtain ⟨sm,hj,h₁,h₂,h₃,h₄⟩ := bot.resolve_left hw
    rw [hexact sm]
    exact Or.inr ⟨j,hj,tail_endpoints V.lo lb h (V.cut_hi.trans V.hi)
      (Nat.cast_nonneg j) h₁ h₂ h₃ h₄⟩
  exact Or.inl (tail_uniform (le_of_not_ge h) (hh.trans V.hi)
    (top.resolve_left (fun e => h (hh.trans_eq e.1.symm))))

theorem certificate_chain_sound {m n : ℕ} {lo b : ℝ} {chain : List (Fin 12 × ℕ)}
    (hmn : m ≤ n) (hexact : m < 28 → n = m)
    (hB : b ≤ 2)
    (C : CertificateChainValid m lo chain) (hl : lo ≤ b) :
    ∃ w : UnifiedRow, w.Valid ∧ w.At n b := by
  induction chain generalizing lo with
  | nil => exact False.elim C
  | cons s rest ih =>
    obtain ⟨i,j⟩ := s
    let w := certificateRow m lo i
    cases rest with
    | nil =>
      exact ⟨w, C.1.1, certificate_band_sound hmn hexact C.1 hl (hB.trans C.2)⟩
    | cons next rest =>
      by_cases h : b ≤ w.H
      · exact ⟨w, C.1.1, certificate_band_sound hmn hexact C.1 hl h⟩
      · exact ih C.2 (le_of_not_ge h)

/-- In the regular branch of `Valid.count`, `gap` grows by at least half
    the increment in the order, so its square grows enough to preserve
    the bound on `u²(N-2)`. The size hypotheses exclude the exceptional
    branches of `Valid.count` and `Valid.four`. -/
private theorem valid_larger {w : UnifiedRow} {m : ℕ} (V : w.Valid)
    (room : w.p + 2 < w.N) (h4 : w.N ≠ 4) (h7 : w.N ≠ 7) (hm : w.N ≤ m) :
    ({w with N := m} : UnifiedRow).Valid := by
  refine { V with
    order := V.order.trans hm
    four := Or.inr (V.four.resolve_left fun h => (not_le.mpr room) h.2)
    count := ?_ }
  rcases V.count with one | ⟨sc,mc⟩ | four | seven
  · exact Or.inl one
  · let v := {w with N := m}
    have d : 0 ≤ (m:ℝ) - w.N := sub_nonneg.mpr (by exact_mod_cast hm)
    have c : 1/(4-w.H) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [V.hi])
    have low : w.gap + ((m:ℝ)-w.N)/2 ≤ v.gap := by
      dsimp [v, UnifiedRow.gap]
      linarith only [mul_le_mul_of_nonneg_right c d]
    have upper := pow_le_pow_left₀
      (add_nonneg ((sq_nonneg _).trans sc) (div_nonneg d (by norm_num))) low 2
    refine Or.inr (Or.inl ⟨sc.trans ((le_add_of_nonneg_right (div_nonneg d (by norm_num))).trans low), ?_⟩)
    change w.u^2 * ((m:ℝ)-2) < v.gap^2
    nlinarith only [upper, mc, mul_le_mul_of_nonneg_right sc d, sq_nonneg ((m:ℝ)-w.N)]
  · exact (h4 four.1).elim
  · exact (h7 seven.1).elim

/-- `reuse` extends these `CertificateBand` conditions to larger orders.
    The order-dependent `WitnessOK` is supplied separately. -/
private def Reusable (w : UnifiedRow) : Prop :=
  w.Valid ∧ w.p + 2 < w.N ∧ w.N ≠ 4 ∧ w.N ≠ 7 ∧
    ((w.cut = w.H ∧ w.L < w.H) ∨ TailOK w.t w.u w.cut ((4-w.cut)/4))

private theorem reuse {m j : ℕ} {w : UnifiedRow} (h : Reusable w) (hm : w.N ≤ m)
    (bottom : WitnessOK m w j) : CertificateBand m w.L {w with N := m} j := by
  obtain ⟨V,room,h4,h7,top⟩ := h
  exact ⟨valid_larger V room h4 h7 hm, rfl, rfl, top, bottom⟩

private theorem common_bands :
    Reusable (certificateRow 8 (33/25) 7) ∧
    Reusable (certificateRow 8 (38/25) 3) ∧
    Reusable (certificateRow 8 (15/8) 1) ∧
    Reusable (certificateRow 10 (6/5) 6) ∧
    Reusable (certificateRow 8 1 4) ∧
    Reusable (certificateRow 10 1 8) ∧
    Reusable (certificateRow 13 1 9) ∧
    Reusable (certificateRow 16 1 10) ∧
    Reusable (certificateRow 28 1 11) := by
  norm_num [Reusable, certificateRow, UnifiedRow.rowChecks, UnifiedRow.X, UnifiedRow.Y,
    UnifiedRow.gap, Nat.max_def, TailOK]

private theorem small_chains {m : ℕ} (hl : 2 ≤ m) (hh : m ≤ 7) :
    CertificateChainValid m 1 (certificateChain m) := by
  interval_cases m <;>
    norm_num [certificateChain, CertificateChainValid, CertificateBand, WitnessOK, certificateRow,
      UnifiedRow.rowChecks, UnifiedRow.X, UnifiedRow.Y, UnifiedRow.gap, Nat.max_def, TailOK]

theorem certificate_chain_valid {m : ℕ} (hl : 2 ≤ m) (hh : m ≤ 28) :
    CertificateChainValid m 1 (certificateChain m) := by
  by_cases small : m ≤ 7
  · exact small_chains hl small
  have h8 : 8 ≤ m := by omega
  obtain ⟨r7,r3,r1,r6,r4,r8,r9,r10,r11⟩ := common_bands
  have tail : CertificateChainValid m (33/25) [(7,0),(3,0),(1,0)] :=
    ⟨reuse r7 h8 (.inl rfl), reuse r3 h8 (.inl rfl), reuse r1 h8 (.inl rfl), le_rfl⟩
  by_cases low : m < 10
  · interval_cases m <;> refine ⟨reuse r4 h8 ?_, tail⟩ <;>
      norm_num [WitnessOK, certificateRow, TailOK]
  have h10 : 10 ≤ m := by omega
  have rest : CertificateChainValid m (6/5) [(6,0),(7,0),(3,0),(1,0)] :=
    ⟨reuse r6 h10 (.inl rfl), tail⟩
  by_cases mid : m < 13
  · interval_cases m <;> refine ⟨reuse r8 h10 ?_, rest⟩ <;>
      norm_num [WitnessOK, certificateRow, TailOK]
  have h13 : 13 ≤ m := by omega
  by_cases next : m < 16
  · interval_cases m <;> refine ⟨reuse r9 h13 ?_, rest⟩ <;>
      norm_num [WitnessOK, certificateRow, TailOK]
  have h16 : 16 ≤ m := by omega
  by_cases last : m < 28
  · interval_cases m <;> refine ⟨reuse r10 h16 ?_, rest⟩ <;>
      norm_num [WitnessOK, certificateRow, TailOK]
  have : m = 28 := by omega
  subst m
  exact ⟨reuse r11 le_rfl (.inl rfl), rest⟩

theorem all_cover_simplified {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 1 ≤ b) (hB : b ≤ 2)
    : ∃ w : UnifiedRow, w.Valid ∧ w.At n b := by
  have h := certificate_chain_valid (m := min n 28) (le_min hn (by decide)) (min_le_right ..)
  exact certificate_chain_sound (min_le_left ..) (by omega) hB h hb

end
end IntervalSpread
end

-- module Candidate
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix Polynomial
noncomputable section
theorem candidate_rank {n k : ℕ} {a : ℝ} (ha : a < 1) (hk : 0 < k) (hkn : k < n) :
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

private lemma extreme_roots {n} {A : Matrix (Fin n) (Fin n) ℝ} {lo hi : ℝ}
    (hl : lo ∈ spectrum ℝ A) (hh : hi ∈ spectrum ℝ A)
    (hb : ∀ z ∈ spectrum ℝ A, lo ≤ z ∧ z ≤ hi) : spread A = hi-lo := by
  have h1 : IsGreatest (spectrum ℝ A) hi := ⟨hh, fun _ hz => (hb _ hz).2⟩
  have h2 : IsLeast (spectrum ℝ A) lo := ⟨hl, fun _ hz => (hb _ hz).1⟩
  rw [spread, h1.csSup_eq, h2.csInf_eq]

private lemma quadratic_roots (p d : ℝ) (hd : 0 < d) :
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


/-- A rank-two factorization reduces the nonzero eigenvalues to those of a
    `2 × 2` matrix. The two roots have opposite signs, so their difference is the spread. -/
theorem candidate_value {n k : ℕ} {a : ℝ} (ha : a < 1) (hk : 0 < k) (hn : k < n) :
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
  obtain ⟨hi,lo,hh,hl,hs,hp,hdiff⟩ := quadratic_roots p d hd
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
  have he := extreme_roots ((spec lo hl.ne).2 (Or.inr rfl)) ((spec hi hh.ne').2 (Or.inl rfl))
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
end IntervalSpread
end

-- module BestSize
section
namespace IntervalSpread
open NLA.Statements.SP08
noncomputable section

theorem best_interior {a : ℝ} (hl : -1 < a) (hu : a ≤ 0) {n k : ℕ}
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
/-- Completing the square in `candSq` reduces the choice of block size to rounding
    `n / (3+a)`. Both nearest integers qualify in a tie. -/
theorem best_iff_nearest {a : ℝ} (hl : -1 < a) (hu : a ≤ 0) {n k : ℕ}
    (hn : 2 ≤ n) (hkn : k ≤ n) :
    IsBestSize n k a ↔ |(k:ℝ)-(n:ℝ)/(3+a)| ≤ 1/2 := by
  have hd : 0 < 3+a := by linarith
  have hb : 0 < 1-a := by linarith
  rw [abs_le]
  constructor
  · intro hk
    obtain ⟨hp,hi⟩ := best_interior hl hu hn hk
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
end IntervalSpread
end

-- module Rayleigh
section
namespace SP08
open Matrix
open scoped BigOperators MatrixOrder

noncomputable section
abbrev normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x
abbrev quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

lemma normSq_eq {n} (x : Fin n → ℝ) : normSq x = ∑ i, x i ^ 2 := by
  simp [normSq, dotProduct, pow_two]

lemma quadratic_order {n} {A B : Matrix (Fin n) (Fin n) ℝ} (hle : A ≤ B)
    (x : Fin n → ℝ) : quadratic A x ≤ quadratic B x := by
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simpa [quadratic, Matrix.sub_mulVec, dotProduct_sub] using h

lemma quadratic_scalar {n} (r : ℝ) (x : Fin n → ℝ) :
    quadratic (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r) x = r * normSq x := by
  simp [quadratic, normSq, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
/-- The extreme eigenvalues bound the quadratic form by comparison with scalar matrices.
    These bounds let `interval_attains` compare matrices using the same pair of vectors. -/
lemma rayleigh_bounds {n} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (x : Fin n → ℝ) :
    sInf (spectrum ℝ A) * normSq x ≤ quadratic A x ∧
    quadratic A x ≤ sSup (spectrum ℝ A) * normSq x := by
  have hl := algebraMap_le_of_le_spectrum (a := A)
    (fun r hr => csInf_le A.finite_real_spectrum.bddBelow hr) ha
  have hu := le_algebraMap_of_spectrum_le (a := A)
    (fun r hr => le_csSup A.finite_real_spectrum.bddAbove hr) ha
  exact ⟨by simpa only [quadratic_scalar] using quadratic_order hl x,
         by simpa only [quadratic_scalar] using quadratic_order hu x⟩

lemma unit_eigenvector {n} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    ∃ x : Fin n → ℝ, normSq x = 1 ∧ A *ᵥ x = t • x := by
  rw [ha.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨j, rfl⟩ := ht
  refine ⟨⇑(ha.eigenvectorBasis j), ?_, ha.mulVec_eigenvectorBasis j⟩
  rw [normSq_eq, ← EuclideanSpace.real_norm_sq_eq, ha.eigenvectorBasis.orthonormal.1 j]
  norm_num

lemma spectrum_extremes {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) :
    sInf (spectrum ℝ A) ∈ spectrum ℝ A ∧ sSup (spectrum ℝ A) ∈ spectrum ℝ A := by
  have hne := Set.nonempty_of_mem (ha.eigenvalues_mem_spectrum_real ⟨0, hn⟩)
  exact ⟨hne.csInf_mem A.finite_real_spectrum, hne.csSup_mem A.finite_real_spectrum⟩

lemma quadratic_eigen {n} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {t : ℝ} (hx : A *ᵥ x = t • x) : quadratic A x = t * normSq x := by
  simp [quadratic, hx, normSq]
/-- Taking coordinatewise absolute values preserves the norm and can only increase
    the quadratic form when the matrix has nonnegative entries. At the top
    eigenvalue this gives a nonnegative eigenvector for `complement_perron`. -/
lemma positive_top {n} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (ha : ∀ i j, 0 ≤ A i j) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ normSq x = 1 ∧ A *ᵥ x = sSup (spectrum ℝ A) • x := by
  let r := sSup (spectrum ℝ A)
  obtain ⟨w, hw, he⟩ := unit_eigenvector hH (spectrum_extremes hn hH).2
  let x := fun i => |w i|
  have hx : normSq x = 1 := by simpa [normSq_eq, x] using hw
  have hle : quadratic A w ≤ quadratic A x := by
    unfold quadratic dotProduct Matrix.mulVec
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simpa [x, mul_left_comm, mul_comm, mul_assoc, abs_mul] using
      mul_le_mul_of_nonneg_left (le_abs_self (w i*w j)) (ha i j)
  have hs : quadratic A x = r * normSq x := by
    apply le_antisymm (rayleigh_bounds hH x).2
    simpa [quadratic_eigen he, hx, hw, r] using hle
  let C := algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r
  have hC : A ≤ C := le_algebraMap_of_spectrum_le (fun z hz => le_csSup A.finite_real_spectrum.bddAbove hz) hH
  have hzero : star x ⬝ᵥ ((C-A) *ᵥ x) = 0 := by
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    exact sub_eq_zero.mpr ((quadratic_scalar r x).trans hs.symm)
  have hem := (Matrix.le_iff.mp hC).dotProduct_mulVec_zero_iff.mp hzero
  rw [Matrix.sub_mulVec, sub_eq_zero] at hem
  refine ⟨x, fun i => abs_nonneg _, hx, ?_⟩
  simpa [C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using hem.symm

end
end SP08
end

-- module Attainment
section
namespace IntervalSpread
open NLA.Statements.SP08 SP08 Matrix
noncomputable section

theorem cand_mem {a : ℝ} (ha : a ≤ 1) (n k : ℕ) : EntryInterval a (candidate n k a) := by
  constructor
  · ext i j; simp [candidate, and_comm]
  · intro i j; unfold candidate; split <;> simp [ha]
/-- Maximize over the finite set of symmetric endpoint matrices. For any admissible
    matrix, holding its two extreme eigenvectors fixed makes their Rayleigh
    difference linear in the entries, so an endpoint matrix does at least as well. -/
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
end IntervalSpread
end

-- module Benchmark
section
namespace IntervalSpread
open NLA.Statements.SP08 SP08 Matrix
/-- Rounding the continuous optimal block size loses at most `(1-a)*(3+a)/4`
    in squared spread. The best candidate also has spread strictly greater than `n`. -/
theorem benchmark {a : ℝ} (hl : -1 < a) (hu : a ≤ 0) {n k : ℕ} (hn : 2 ≤ n)
    (hk : IsBestSize n k a) {M : ℝ} (hM : (3+a)*M=1) :
    4*M*(n:ℝ)^2-(1-a)*(3+a)/4 ≤ candSq n k a ∧ (n:ℝ)^2 < candSq n k a := by
  have hd : 0 < 3+a := by linarith
  have hb : 0 < 1-a := by linarith
  have hbest := (best_iff_nearest hl hu hn hk.1).mp hk
  have hie : (n:ℝ)/(3+a) = M*n := by
    apply (div_eq_iff hd.ne').2
    linear_combination (-(n:ℝ))*hM
  rw [hie] at hbest
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbest 2
  rw [sq_abs] at hsq
  have id : candSq n k a=4*M*(n:ℝ)^2-(1-a)*(3+a)*((k:ℝ)-M*n)^2 := by
    unfold candSq
    linear_combination ((1-a)*M*(n:ℝ)^2-2*(1-a)*(n:ℝ)*k-(n:ℝ)^2)*hM
  constructor
  · rw [id]; nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hb.le hd.le)]
  · have hs := hk.2 1 (by omega)
    apply lt_of_lt_of_le _ hs
    unfold candSq; push_cast
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [mul_pos hb (show 0 < 2*(n:ℝ)-(3+a) by linarith)]
/-- The `PerronMomentBound` input gives the matching continuous upper bound on
    squared spread. Together with `benchmark` it bounds the defect in `unified_box`. -/
theorem perron_upper {a M : ℝ} (hl : -1 < a) (hu : a ≤ 0) (hM : (3+a)*M=1)
    {n : ℕ} (hn : 2 ≤ n) (pub : PublishedInputs) {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : EntryInterval a A) : (spread A)^2 ≤ 4*M*(n:ℝ)^2 := by
  have hs : 0 < Real.sqrt (3+a) := Real.sqrt_pos.mpr (by linarith)
  have h17 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have h3 : 3 ≤ Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hb := pub.1 n hn a (by linarith) (by linarith) A ha
  have hspec := (spectrum_extremes (by omega : 0<n) (show A.IsHermitian from ha.1)).1
  have hnon : 0 ≤ spread A := sub_nonneg.mpr (le_csSup A.finite_real_spectrum.bddAbove hspec)
  have H := pow_le_pow_left₀ (mul_nonneg hnon hs.le) ((le_div_iff₀ hs).mp hb) 2
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 3+a)] at H
  have hp : 0 < M := pos_of_mul_pos_right (hM.symm ▸ zero_lt_one) (by linarith : 0 ≤ 3+a)
  nlinarith only [mul_le_mul_of_nonneg_left H hp.le, congrArg (fun x : ℝ => x*(spread A)^2) hM]

end IntervalSpread
end

-- module MaximizerFrames
section
namespace IntervalSpread
open SP08 Matrix NLA.Statements.SP08
noncomputable section

private theorem pair_value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    quadratic A u-quadratic A v=∑ i, ∑ j,A i j*(u i*u j-v i*v j) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
/-- The frame is the pair of unit eigenvectors `f, g` for the largest and smallest
    eigenvalues. The sign of `f i * f j - g i * g j` fixes each entry of a maximizer.
    The final inequality comes from flipping both vector coordinates at one index
    and reflecting the matrix entries off the diagonal in that row and column. -/
theorem maximizer_frame {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (pub : PublishedInputs) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    ∃ f g : Fin n → ℝ, normSq f=1 ∧ normSq g=1 ∧ (∀ i j, A i j=1 ↔ 0<f i*f j-g i*g j) ∧
      (∀ i j, A i j=a ↔ f i*f j-g i*g j<0) ∧
      ∀ i, f i^2-g i^2  ≤  f i*(∑ j,f j)-g i*(∑ j,g j) := by
  classical
  have hH : A.IsHermitian := ha.1
  obtain ⟨hlo,hhi⟩ := spectrum_extremes (by omega : 0<n) hH
  obtain ⟨f,hf,ef⟩ := unit_eigenvector hH hhi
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
  have ep := pub.2 a hl hu n hn B adm maxB
  have nz (i j) : D i j≠0 := by
    intro he; rcases ep i j with h|h <;> simp [B,he] at h <;> linarith
  have same (i j) : B i j=A i j := sub_eq_zero.mp ((mul_eq_zero.mp (zero i j)).resolve_right (nz i j))
  refine ⟨f,g,hf,hg,?_,?_,?_⟩
  · intro i j;change A i j=1 ↔ 0<D i j;rw [← same];dsimp only [B]
    rcases lt_or_gt_of_ne (nz i j) with h|h <;> simp [h,not_lt_of_gt h,show a≠1 by linarith]
  · intro i j;change A i j=a ↔ D i j<0;rw [← same];dsimp only [B]
    rcases lt_or_gt_of_ne (nz i j) with h|h <;> simp [h,not_lt_of_gt h,show (1:ℝ)≠a by linarith]
  intro i
  let d (j : Fin n) : ℝ := if j=i then -1 else 1
  let K : Matrix (Fin n) (Fin n) ℝ := fun j k => if d j=d k then A j k else 1+a-A j k
  have hK : EntryInterval a K := by
    constructor
    · ext j k;change K k j=K j k
      simp only [K,eq_comm (a := d k) (b := d j),show A k j=A j k from congrFun (congrFun ha.1 j) k]
    · intro j k;dsimp only [K];split
      · exact ha.2 _ _
      · constructor <;> linarith only [(ha.2 j k).1,(ha.2 j k).2]
  have norm (w : Fin n → ℝ) : normSq (fun j => d j*w j)=normSq w := by
    rw [normSq_eq,normSq_eq];apply Finset.sum_congr rfl;intro j _
    by_cases h : j=i <;> simp [d,h]
  have H := (rb K hK (fun j => d j*f j) (fun j => d j*g j) ((norm f).trans hf) ((norm g).trans hg)).trans ((hm K hK).trans_eq attained)
  have term (j k : Fin n) : K j k*(d j*f j*(d k*f k)-d j*g j*(d k*g k))=
      A j k*D j k-(1+a)*((if j=i then D i k else 0)+(if k=i then D j i else 0)-
      (if j=i ∧ k=i then 2*D i i else 0)) := by
    by_cases hj : j=i <;> by_cases hk : k=i <;> norm_num [K,d,D,hj,hk] <;> ring
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at H
  have double : (∑ j : Fin n, ∑ k : Fin n, if j=i ∧ k=i then 2*D i i else 0)=2*D i i := by
    simp [ite_and,Finset.sum_ite_irrel]
  simp only [double,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  have row : (∑ j, D i j)=f i*(∑ j,f j)-g i*(∑ j,g j) := by simp [D,Finset.sum_sub_distrib,Finset.mul_sum]
  have col : (∑ j, D j i)=∑ j,D i j := Finset.sum_congr rfl (fun j _ => sym i j)
  rw [col,row] at H
  simp at H
  by_contra! bad
  have gain' := mul_neg_of_pos_of_neg (show 0<1+a by linarith) (show f i*(∑ j,f j)-g i*(∑ j,g j)-D i i<0 by dsimp [D];nlinarith only [bad])
  linarith only [H,gain']

end
end IntervalSpread
end

-- module NoConstantRows
section
namespace IntervalSpread
open SP08 Matrix NLA.Statements.SP08
/-- An all-`a` row gives a strictly negative sum of the frame coefficients off
    its diagonal. This contradicts the last inequality of `maximizer_frame`. -/
theorem no_constant_row_from_frame {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (hl : -1 < a) (hu : a ≤ 0) (pub : PublishedInputs)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A)
    (i : Fin n) (hrow : ∀ j, A i j = a) : False := by
  classical
  obtain ⟨f,g,_,_,_,low,flip⟩ := maximizer_frame hn hl hu pub ha hm
  let D (j : Fin n) := f i * f j - g i * g j
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  have ne : (Finset.univ.erase i).Nonempty := ⟨j, by simp [hj]⟩
  have neg : (∑ j ∈ Finset.univ.erase i, D j) < ∑ j ∈ Finset.univ.erase i, (0:ℝ) :=
    Finset.sum_lt_sum_of_nonempty ne (fun j _ => (low i j).mp (hrow j))
  simp only [Finset.sum_const_zero] at neg
  have sum := Finset.sum_erase_add Finset.univ D (Finset.mem_univ i)
  have full : ∑ j, D j = f i*(∑ j,f j)-g i*(∑ j,g j) := by
    simp [D, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [full] at sum
  dsimp [D] at sum
  nlinarith only [sum, flip i, neg]

end IntervalSpread
end

-- module SpectralCoordinates
section
namespace SP08
open Matrix
open scoped BigOperators Matrix

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with eigenvalues f in a specified real orthonormal basis. -/
def spectralMatrix (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) : Matrix ι ι ℝ :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal f)

theorem spectralMatrix_eq {A : Matrix ι ι ℝ} (ha : A.IsHermitian) :
    A = spectralMatrix ha.eigenvectorUnitary ha.eigenvalues := by
  simpa [spectralMatrix,Function.comp_def] using ha.spectral_theorem

theorem spectralMatrix_symm (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) :
    (spectralMatrix U f).IsSymm := by
  have h : star (spectralMatrix U f) = spectralMatrix U f := by
    unfold spectralMatrix
    rw [← map_star]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.star_apply, h, Ne.symm]
  ext i j
  exact congrFun (congrFun h i) j

theorem spectralMatrix_sqsum (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) :
    (∑ i, ∑ j, (spectralMatrix U f i j)^2) = ∑ i, (f i)^2 := by
  let B := spectralMatrix U f
  have hsym : ∀ i j, B j i = B i j := fun i j => congrFun (congrFun (spectralMatrix_symm U f) i) j
  calc
    _ = (B*B).trace := by
      unfold trace diag
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro j _
      change B i j ^ 2 = B i j * B j i
      rw [hsym i j,pow_two]
    _ = (spectralMatrix U (fun i => (f i)^2)).trace := by
      dsimp only [B,spectralMatrix]
      rw [← map_mul, diagonal_mul_diagonal]; simp [pow_two]
    _ = _ := by
      rw [spectralMatrix, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
      simp

/-- Components in the chosen eigenbasis. -/
def eigCoord (U : Matrix.unitaryGroup ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  (star (U : Matrix ι ι ℝ)) *ᵥ v

theorem eigCoord_dot (U : Matrix.unitaryGroup ι ℝ) (v z : ι → ℝ) :
    eigCoord U v ⬝ᵥ eigCoord U z = v ⬝ᵥ z := by
  change ((U : Matrix ι ι ℝ)ᵀ *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℝ)ᵀ *ᵥ z) = _
  rw [dotProduct_transpose_mulVec, mulVec_mulVec]
  change z ⬝ᵥ (((U : Matrix ι ι ℝ)*star (U : Matrix ι ι ℝ)) *ᵥ v) = _
  rw [← Unitary.coe_star,Unitary.coe_mul_star_self,one_mulVec,dotProduct_comm]

theorem eigCoord_apply {A : Matrix ι ι ℝ} (ha : A.IsHermitian) (v : ι → ℝ) (i : ι) :
    eigCoord ha.eigenvectorUnitary (A *ᵥ v) i =
    ha.eigenvalues i * eigCoord ha.eigenvectorUnitary v i := by
  let U := ha.eigenvectorUnitary
  have he : A = spectralMatrix U ha.eigenvalues := spectralMatrix_eq ha
  change (star (U : Matrix ι ι ℝ) *ᵥ (A *ᵥ v)) i = _
  calc
    _ = (star (U : Matrix ι ι ℝ) *ᵥ (spectralMatrix U ha.eigenvalues *ᵥ v)) i :=
      congrArg (fun M => (star (U : Matrix ι ι ℝ) *ᵥ (M *ᵥ v)) i) he
    _ = _ := by
      simp only [spectralMatrix,Unitary.conjStarAlgAut_apply, ← mulVec_mulVec]
      rw [mulVec_mulVec, Unitary.coe_star_mul_self,one_mulVec]
      exact mulVec_diagonal _ _ _

end
end SP08
end

-- module SideForm
section
namespace IntervalSpread
open SP08 Matrix
noncomputable section
/-- A side is selected by `σ = 1` for the upper spectrum and `σ = -1` for the lower spectrum.
    `SideForm A σ β` bounds the signed quadratic form by `β * normSq x` on the
    orthogonal complement of a witness vector. `side_of_spectrum` uses the eigenvector
    at the excluded index as the witness. -/
def SideForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ β : ℝ) : Prop :=
  ∃ f : Fin n → ℝ, ∀ x, f ⬝ᵥ x=0 → σ * quadratic A x ≤ β * normSq x

theorem side_of_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (p : Fin n) (σ β : ℝ) (hh : ∀ k, k≠p → σ * ha.eigenvalues k ≤ β) : SideForm A σ β := by
  let U := ha.eigenvectorUnitary
  refine ⟨(star (U : Matrix (Fin n) (Fin n) ℝ)) p, ?_⟩
  intro x hx
  have hx' : eigCoord U x p=0 := hx
  unfold quadratic normSq
  rw [← eigCoord_dot U x (A *ᵥ x), ← eigCoord_dot U x x]
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [eigCoord_apply ha]
  by_cases hk : k=p
  · subst k; simp [hx']
  · nlinarith only [mul_le_mul_of_nonneg_right (hh k hk) (sq_nonneg (eigCoord U x k))]
end
end IntervalSpread
end

-- module BandScalar
section
namespace IntervalSpread
/-- The same midpoint coefficient works over the whole parameter interval. -/
theorem uniform_center_bound {b h v α : ℝ}
    (hb : 1 ≤ b) (hb₂ : b ≤ 2) (hα : 0 ≤ α) (hα2 : 8 ≤ 3*α^2) :
    |(2-b)*h/2-v| ≤ α/2*Real.sqrt ((2-b)*(4-b)*h^2/2+2*v^2) := by
  let g := 2-b
  let Q := g*(4-b)*h^2/2+2*v^2
  change |g*h/2-v| ≤ α/2*Real.sqrt Q
  have hg0 : 0 ≤ g := by dsimp [g]; linarith
  have h4 : 0 < 4-b := by linarith
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_left h4).mp
  have aux : (3-b)*Q-(4-b)*(g*h/2-v)^2 = g*(v+(4-b)*h/2)^2 := by dsimp [Q,g]; ring
  rw [mul_pow (α/2), Real.sq_sqrt hQ0]
  have hr := mul_le_mul_of_nonneg_right
    (show 3*(3-b) ≤ 2*(4-b) by linarith) hQ0
  have ha := mul_le_mul_of_nonneg_right hα2 (mul_nonneg h4.le hQ0)
  nlinarith only [aux, mul_nonneg hg0 (sq_nonneg (v+(4-b)*h/2)), hr, ha]

/-- The moment inequalities control the positive and total bulk sums `z²` and `ρ² + z²`
    and the displacement of `c - b*m` from `(2-b)*M`. `unified_box` uses these bounds
    to control the spectrum and trace. -/
theorem scalar_unified {b M c m d ρ z R G ε e : ℝ}
    {α f γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hα2 : 8 ≤ 3*α^2)
    (fa : b*(3-b)*ε ≤ (f*b*e)^2)
    (fu : b*(3-b)*ε ≤ b/2*(γ*b*e)^2)
    (hb : 1  ≤  b) (hb₂ : b ≤ 2) (hM : (4-b)*M = 1)
    (he : 0 < e)
    (hε : 0  ≤  ε) (hd : d^2=M-ε)
    (hm : 0 < m) (hr : 0  ≤  ρ) (hcd : 0  ≤  c^2-d^2)
    (hR : m*R = m*(2*c-1)-(c^2-d^2))
    (hG : (b*m)*R-G  ≤  ρ*max 0 R)
    (hid : 2*(c-b*m)^2+(2-b)*(c-1)^2+(2-b)*b*m+b*d^2-1+ρ^2+z^2+(2-b)*G  ≤  0) :
    z^2 ≤ (f*b*e)^2 ∧ ρ^2+z^2 ≤ (γ*b*e)^2 ∧
    |c-b*m-(2-b)*M| ≤ α/2*(γ*b*e) := by
  let g := 2-b
  let h := c-2*M
  let k := m-M
  let L := b*k-2*h
  let v := b*(k-h/2)
  let Q := g*(4-b)*h^2/2 + 2*v^2
  let F := b*(3-b)*ε
  have hg0 : 0 ≤ g := by dsimp [g]; linarith
  have h4 : 0 < 4-b := by linarith
  have h3 : 0  ≤  3-b := by linarith
  have b0 : 0 < b := by linarith
  have hM0 : 0 < M := pos_of_mul_pos_right (hM.symm ▸ zero_lt_one) (by linarith : 0  ≤  4-b)
  have hQ0 : 0  ≤  Q := by dsimp [Q]; positivity
  let s := Real.sqrt Q
  have hs : 0  ≤  s := Real.sqrt_nonneg _
  have hs2 : s^2=Q := Real.sq_sqrt hQ0
  have Rform : m*R=M*L+2*h*k-h^2-ε := by
    dsimp [L,h,k]
    linear_combination hR+hd+(m-M)*hM
  have main : ρ^2+z^2+Q  ≤  F+g*ρ*max 0 R := by
    have eqn : 2*(c-b*m)^2+g*(c-1)^2+g*b*m+b*d^2-1+g*b*(m*R) = Q-F := by
      rw [hR,hd]
      dsimp [Q,F,v,g,h,k]
      linear_combination ((2-b)*(2*c-1-2*M)+1)*hM
    dsimp [g] at eqn ⊢
    nlinarith only [eqn,hid,mul_le_mul_of_nonneg_left hG hg0]
  have legendre : g*L^2  ≤  (3-b)*Q := by
    dsimp [Q,v,L,g]
    nlinarith only [mul_nonneg (show 0  ≤  4-b by linarith) (sq_nonneg (b*h-b*k-h))]
  have correction : m*(R-L)=4*h*k-h^2-b*k^2-ε := by
    rw [mul_sub,Rform];dsimp [L,k,h];ring
  have center : abs (c-b*m-(2-b)*M) ≤ α/2*s := by
    have eq : c-b*m-(2-b)*M=g*h/2-v := by dsimp [g,h,k,v];ring
    rw [eq]
    exact uniform_center_bound hb hb₂ hα hα2
  change F ≤ (f*b*e)^2 at fa
  let η := Real.sqrt (2*g)
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηbound : η^2 = 2*g := Real.sq_sqrt (by positivity)
  have slope : g*max 0 R ≤ η*s := by
    have bound (x : ℝ) (hx : g*x^2 ≤ 2*Q) : g*x ≤ η*s := by
      apply le_of_abs_le
      apply abs_le_of_sq_le_sq _ (mul_nonneg hη hs)
      rw [mul_pow η,hs2]
      rw [hηbound]
      nlinarith only [mul_le_mul_of_nonneg_left hx hg0]
    have bl := bound L (by nlinarith only [legendre,mul_nonneg (sub_nonneg.mpr hb) hQ0])
    rw [mul_max_of_nonneg _ _ hg0,mul_zero]
    refine max_le (mul_nonneg hη hs) ?_
    by_cases rl : R ≤ L
    · exact (mul_le_mul_of_nonneg_left rl hg0).trans bl
    have D : 0 < 4*h*k-h^2-b*k^2 := by
      linarith only [correction,mul_pos hm (sub_pos.mpr (lt_of_not_ge rl)),hε]
    by_cases hk : k ≤ 0
    · let r := Real.sqrt (4-b)
      have r0 : 0 < r := Real.sqrt_pos.mpr h4
      have r2 : r^2 = 4-b := Real.sq_sqrt h4.le
      have prod : ((2+r)*k-h)*((2-r)*k-h) < 0 := by
        nlinarith only [D,congrArg (fun x : ℝ => x*k^2) r2]
      have left : (2+r)*k-h ≤ 0 := by
        by_contra! hp
        have hq : 0 < (2-r)*k-h := by nlinarith only [hp,mul_nonpos_of_nonneg_of_nonpos r0.le hk]
        exact (not_lt_of_ge (mul_nonneg hp.le hq.le)) prod
      have br := bound (-r*h) (by
        rw [mul_pow,neg_sq,r2]; dsimp [Q]; nlinarith only [sq_nonneg v])
      suffices R ≤ -r*h from (mul_le_mul_of_nonneg_left this hg0).trans br
      by_cases hc : c ≤ r*M
      · have rM : r^2*M=1 := by
          nlinarith only [congrArg (fun x : ℝ => x*M) r2,hM]
        have le : R ≤ 2*c-1 := by
          apply (mul_le_mul_iff_of_pos_left hm).mp
          linarith only [hR,hcd]
        dsimp [h]
        nlinarith only [le,rM,hM,mul_le_mul_of_nonneg_left hc (show 0 ≤ 2+r by positivity)]
      · apply (mul_le_mul_iff_of_pos_left hm).mp
        have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge hc)) left
        have eq : m*R-m*(-r*h)=(c-r*M)*((2+r)*k-h)-ε := by
          rw [Rform]
          dsimp [L,k,h]
          linear_combination M*(m-M)*r2
        linarith only [eq,H,hε]
    · have k0 := le_of_not_ge hk
      -- Bounding `k` by the same quadratic `Q` works for either sign of `h`.
      have bk := bound k (by
        have gb : g ≤ b^2 := by dsimp [g]; nlinarith only [hb,sq_nonneg (b-1)]
        dsimp only [Q,v]
        nlinarith only [mul_le_mul_of_nonneg_right gb (sq_nonneg (2*k-h)),
          mul_nonneg hg0 (mul_nonneg h3 (sq_nonneg h)),
          mul_nonneg hg0 (sq_nonneg (h-k)),mul_nonneg hg0 (sq_nonneg k)])
      have aux : g*(2*h*k-h^2) ≤ k*(η*s) := by
        nlinarith only [mul_le_mul_of_nonneg_left bk k0,mul_nonneg hg0 (sq_nonneg (h-k))]
      apply (mul_le_mul_iff_of_pos_left hm).mp
      rw [show m*(g*R)=g*(m*R) by ring,Rform,show m=M+k by dsimp [k];ring]
      nlinarith only [aux,mul_le_mul_of_nonneg_left bl hM0.le,mul_nonneg hg0 hε]
  have coeff_eq : 1-η^2/4 = b/2 := by rw [hηbound]; dsimp [g]; ring
  have coeff : 0 < 1-η^2/4 := coeff_eq.symm ▸ half_pos b0
  have Fγ : F ≤ (1-η^2/4)*(γ*b*e)^2 := by
    rw [coeff_eq]
    exact fu
  have H := mul_le_mul_of_nonneg_left slope hr
  have zbd : z^2 ≤ (f*b*e)^2 := by
    nlinarith only [main,H,hs2,fa,sq_nonneg (ρ-η*s/2),
      mul_nonneg coeff.le (sq_nonneg s)]
  refine ⟨zbd,?_,center.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  · apply (mul_le_mul_iff_of_pos_left coeff).mp
    nlinarith only [main,H,hs2,Fγ,sq_nonneg (s-η*ρ/2),sq_nonneg (η*z)]
  · apply le_of_abs_le;apply abs_le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_of_pos_left coeff).mp
    nlinarith only [main,H,hs2,Fγ,sq_nonneg (ρ-η*s/2),sq_nonneg z]
end IntervalSpread
end

-- module BandMoments
section
namespace SP08
open scoped BigOperators

noncomputable section

def momentKernel {ι : Type*} (X : ι → ℝ) (c d : ℝ) (i : ι) : ℝ :=
  (c+d-X i)*(X i-(c-d))
/-- The bulk is the set of spectral indices other than the chosen extreme indices
    `p` and `q`. `bulk X p q t` is their sum of squared deviations from `t`. -/
def bulk {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ℝ)
    (p q : ι) (t : ℝ) : ℝ :=
  ∑ i, if i=p ∨ i=q then 0 else (X i-t)^2

/-- The exact identity is valid at any half-spread d. -/
theorem perturbed_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (X τ : ι → ℝ)
    {p q : ι} (hpq : p ≠ q) {b c d t : ℝ}
    (hp : X p = c+d) (hq : X q = c-d)
    (mom1 : (∑ i, X i*τ i) = 1) (mom2 : (∑ i, (X i)^2*τ i) = 1)
    (hF : 0 = (∑ i, (X i-t)^2)-1+(2-b)*(1+t-∑ i, (X i)^3*τ i)) :
    let G := ∑ i, X i*(momentKernel X c d i*τ i)
    let g := 2-b
    0 = 2*(c-t)^2+g*(c-1)^2+g*t+(2-g)*d^2-1+bulk X p q t+g*G := by
  classical
  dsimp only
  have heG : (∑ i, X i*(momentKernel X c d i*τ i)) =
      2*c-(∑ i, (X i)^3*τ i)-(c^2-d^2) := calc
    _ = ∑ i, (2*c*((X i)^2*τ i)-(X i)^3*τ i-(c^2-d^2)*(X i*τ i)) := by
      apply Finset.sum_congr rfl; intro i _; dsimp [momentKernel]; ring
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mom1, mom2, mul_one]
  have hs : (∑ i, (X i-t)^2) = 2*(c-t)^2+2*d^2+bulk X p q t := by
    have he (i : ι) : (X i-t)^2 =
        (if i=p then (X p-t)^2 else 0) + (if i=q then (X q-t)^2 else 0) +
          (if i=p ∨ i=q then 0 else (X i-t)^2) := by
      by_cases h1 : i=p
      · subst i; simp [hpq]
      · by_cases h2 : i=q
        · subst i; simp [Ne.symm hpq]
        · simp [h1,h2]
    calc
      _ = ∑ i, ((if i=p then (X p-t)^2 else 0) + (if i=q then (X q-t)^2 else 0) +
          (if i=p ∨ i=q then 0 else (X i-t)^2)) :=
        Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by
        simp only [bulk, Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        rw [hp,hq]
        ring
  rw [hF,hs,heG]
  ring

end
end SP08

namespace SP08
open scoped BigOperators
noncomputable def bulkNeg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ℝ) (p q : ι) (t : ℝ) := ∑ i, if i=p ∨ i=q then 0 else (min (X i-t) 0)^2
theorem kernel_negative_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (X τ : ι → ℝ)
    {p q : ι} {c d m t : ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (ht0 : 0 ≤ t) (hρ2 : ρ^2 = bulkNeg X p q t)
    (hm : 0 < m) (hl : 0 ≤ c-d)
    (hp : X p = c+d) (hq : X q = c-d)
    (hb : ∀ i, c-d ≤ X i ∧ X i ≤ c+d)
    (ht : ∀ i, 0 ≤ τ i) (hmass : m*(∑ i, τ i) ≤ 1)
    (mom1 : (∑ i, X i*τ i) = 1) (mom2 : (∑ i, (X i)^2*τ i) = 1) :
    let G := ∑ i, X i*(momentKernel X c d i*τ i)
    let R := 2*c-1-(c^2-d^2)/m
    t*R-G ≤ ρ*max 0 R := by
  classical
  let W := fun i => momentKernel X c d i*τ i
  let G := ∑ i, X i*W i
  let R := 2*c-1-(c^2-d^2)/m
  change t*R-G ≤ ρ*max 0 R
  have hR : m*R = m*(2*c-1)-(c^2-d^2) := by
    dsimp [R]; field_simp
  have hK (i) : 0 ≤ W i := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hb i).2) (sub_nonneg.mpr (hb i).1)) (ht i)
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => mul_nonneg (hl.trans (hb i).1) (hK i)
  have heH : (∑ i, W i) = 2*c-1-(c^2-d^2)*(∑ i, τ i) := calc
    _ = ∑ i, (2*c*(X i*τ i)-(X i)^2*τ i-(c^2-d^2)*τ i) := by
      apply Finset.sum_congr rfl; intro i _; dsimp [W,momentKernel]; ring
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mom1, mom2, mul_one]
  have hxl : 0 ≤ c^2-d^2 := by
    linarith only [mul_nonneg hl (hp ▸ hl.trans (hb p).1)]
  have hRH : R ≤ ∑ i, W i := by
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [hR, heH]
    nlinarith only [mul_nonneg hxl (sub_nonneg.mpr hmass)]
  have lower : max 0 (t-ρ)*R ≤ G := by
    apply (mul_le_mul_of_nonneg_left hRH (le_max_left 0 (t-ρ))).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i=p ∨ i=q
    · rcases h with rfl|rfl <;> simp [W,momentKernel,hp,hq]
    have bound := Finset.single_le_sum (f := fun i => if i=p ∨ i=q then 0 else (min (X i-t) 0)^2)
      (fun i _ => by split <;> positivity) (Finset.mem_univ i)
    rw [ite_eq_right h] at bound
    have abs := abs_le_of_sq_le_sq (bound.trans_eq hρ2.symm) hρ
    apply mul_le_mul_of_nonneg_right _ (hK i)
    exact max_le (hl.trans (hb i).1) (by linarith only [(abs_le.mp abs).1,min_le_left (X i-t) 0])
  rcases le_total R 0 with hr|hr
  · rw [max_eq_left hr,mul_zero]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht0 hr,hG]
  rw [max_eq_right hr]
  nlinarith only [lower,mul_le_mul_of_nonneg_right (le_max_right 0 (t-ρ)) hr]

end SP08
end

-- module BandComplement
section
namespace SP08
open Matrix
open scoped BigOperators

noncomputable section

def boxMatrix {n : ℕ} (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => 1-b*H i j

lemma box_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (b : ℝ) : (boxMatrix b H).IsHermitian := by
  ext i j
  have he := congrFun (congrFun hH j) i
  have h : H i j = H j i := by simpa using he
  simpa [boxMatrix] using congrArg (fun z : ℝ => 1-b*z) h.symm

lemma box_mulVec {n : ℕ} (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    boxMatrix b H *ᵥ v = (fun _ => ∑ i, v i) - b • (H *ᵥ v) := by
  ext i
  simp [boxMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- Rayleigh bounds at a coordinate vector. -/
lemma diagonal_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian) (i : Fin n) :
    sInf (spectrum ℝ A) ≤ A i i ∧ A i i ≤ sSup (spectrum ℝ A) := by
  simpa [quadratic,normSq,dotProduct,Matrix.mulVec,Pi.single_apply,ite_mul,mul_ite] using
    rayleigh_bounds ha (Pi.single i 1)

/-- The Perron eigenvector normalized to have coordinate sum one. -/
theorem complement_perron {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hdiag : ∃ i, H i i = 1)
    (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i j, H i j ≤ 1) :
    let μ := sSup (spectrum ℝ H)
    0 < μ ∧ (∀ z ∈ spectrum ℝ (boxMatrix b H), 0 ≤ z+b*μ) ∧
      ∃ y : Fin n → ℝ, (∑ i, y i) = 1 ∧ μ*(y ⬝ᵥ y) ≤ 1 ∧
        boxMatrix b H *ᵥ y + (b*μ) • y = (fun _ => 1) := by
  classical
  dsimp only
  let μ := sSup (spectrum ℝ H)
  have hμ : 0 < μ := by
    obtain ⟨i,hi⟩ := hdiag
    exact lt_of_lt_of_le (by rw [hi];norm_num : 0 < H i i) (diagonal_bounds hH i).2
  refine ⟨hμ, ?_, ?_⟩
  · intro z hz
    obtain ⟨v,hv,he⟩ := unit_eigenvector (box_hermitian hH b) hz
    have h := (rayleigh_bounds hH v).2
    rw [hv, mul_one] at h
    have hs : v ⬝ᵥ (fun _ => ∑ i, v i) = (∑ i, v i)^2 := by
      simp [dotProduct, ← Finset.sum_mul,pow_two]
    have hq := quadratic_eigen he
    rw [hv, mul_one, quadratic, box_mulVec, dotProduct_sub, dotProduct_smul, hs] at hq
    change (∑ i, v i)^2 - b * quadratic H v = z at hq
    change 0 ≤ z+b*sSup (spectrum ℝ H)
    linarith only [hq, sq_nonneg (∑ i, v i), mul_le_mul_of_nonneg_left h hb.le]
  · obtain ⟨q,hq,hunit,he⟩ := positive_top hn hH hH0
    have hnq : ∃ i, 0 < q i := by
      by_contra! h
      have hz : q = 0 := funext fun i => le_antisymm (h i) (hq i)
      simp [hz,normSq] at hunit
    have hs : 0 < ∑ i, q i := Finset.sum_pos' (fun i _ => hq i) (by
      obtain ⟨i,hi⟩ := hnq; exact ⟨i,Finset.mem_univ _,hi⟩)
    let y := (∑ i, q i)⁻¹ • q
    have hy (i) : 0 ≤ y i := mul_nonneg (inv_nonneg.mpr hs.le) (hq i)
    have hsum : ∑ i, y i = 1 := by simp [y,← Finset.mul_sum,hs.ne']
    have he' : H *ᵥ y = μ • y := by
      dsimp [y]; rw [mulVec_smul,he,smul_comm]
    have hbound (i) : (H *ᵥ y) i ≤ 1 := calc
      _ ≤ ∑ j, y j := Finset.sum_le_sum fun j _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH1 i j) (hy j)
      _ = _ := hsum
    refine ⟨y, hsum, ?_, ?_⟩
    · calc μ*(y ⬝ᵥ y) = y ⬝ᵥ (H *ᵥ y) := by rw [he']; exact (dotProduct_smul μ y y).symm
           _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => by
             simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound i) (hy i)
           _ = _ := hsum
    · rw [box_mulVec, hsum, he', smul_smul, sub_add_cancel]

/-- Shifted moments for a zero-one complement. -/
theorem complement_measure {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (hdiag : ∃ i, H i i = 1)
    (hbin : ∀ i j, H i j=0 ∨ H i j=1) :

    let HA := box_hermitian hH b
    ∃ m : ℝ, 0 < m ∧ ∃ τ : Fin n → ℝ,
      let X := fun i => HA.eigenvalues i / (n:ℝ) + b*m
      (∀ i, 0 ≤ X i) ∧ (∀ i, 0 ≤ τ i) ∧ m*(∑ i, τ i) ≤ 1 ∧
      (∑ i, X i*τ i) = 1 ∧ (∑ i, (X i)^2*τ i) = 1 ∧
      0 = (∑ i, (X i-b*m)^2) - 1 +
        (2-b)*(1+b*m-∑ i, (X i)^3*τ i) := by
  classical
  dsimp only
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hμ,hshift,y,hy,hmass,hyA⟩ := complement_perron hn hb hH hdiag
    (fun i j => by rcases hbin i j with h|h <;> rw [h]; norm_num)
    (fun i j => by rcases hbin i j with h|h <;> rw [h]; norm_num)
  let μ := sSup (spectrum ℝ H)
  let A := boxMatrix b H
  let HA := box_hermitian hH b
  let U := HA.eigenvectorUnitary
  let o : Fin n → ℝ := fun _ => 1
  let Y := eigCoord U y
  let O := eigCoord U o
  let X := fun i => HA.eigenvalues i/n+b*(μ/n)
  have hXY (i) : (n:ℝ)*X i*Y i = O i := by
    have he := congrArg (fun v => eigCoord U v i) hyA
    have hlin : eigCoord U (A *ᵥ y + (b*μ) • y) i =
        eigCoord U (A *ᵥ y) i + (b*μ) * Y i := by simp [eigCoord,Y,mulVec_add,mulVec_smul]
    change eigCoord U (A *ᵥ y + (b*μ) • y) i = O i at he
    rw [hlin,eigCoord_apply HA y i] at he
    have hs : (n:ℝ)*X i = HA.eigenvalues i+b*μ := by dsimp [X]; field_simp
    rw [hs]
    change HA.eigenvalues i * Y i + (b*μ) * Y i = O i at he
    linarith only [he]
  have hYO : (∑ i, Y i * O i) = 1 := by
    change eigCoord U y ⬝ᵥ eigCoord U o = _
    rw [eigCoord_dot]
    simpa [dotProduct,o] using hy
  have hOO : (∑ i, (O i)^2) = n := by
    simpa only [dotProduct, ← sq, o,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,O] using eigCoord_dot U o o
  have hYO3 : (∑ i, HA.eigenvalues i*(O i)^2) = ∑ i, ∑ j, A i j := calc
    _ = eigCoord U o ⬝ᵥ eigCoord U (A *ᵥ o) := by
      unfold dotProduct; apply Finset.sum_congr rfl; intro i _
      rw [eigCoord_apply HA o i]; dsimp only [O,U]; ring
    _ = _ := by rw [eigCoord_dot]; simp [o, dotProduct,Matrix.mulVec]
  have hF : (∑ i, (HA.eigenvalues i)^2) = ∑ i, ∑ j, (A i j)^2 := by
    have he := spectralMatrix_sqsum U HA.eigenvalues
    rw [← spectralMatrix_eq HA] at he
    exact he.symm
  refine ⟨μ/n, div_pos hμ hn', fun i => (n:ℝ)*(Y i)^2, ?_, fun i => by positivity, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ X i
    have hs : X i = (HA.eigenvalues i+b*μ)/n := by dsimp [X]; rw [add_div,mul_div_assoc]
    rw [hs]
    exact div_nonneg (hshift _ (HA.eigenvalues_mem_spectrum_real i)) hn'.le
  · rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hn'.ne']
    have h := eigCoord_dot U y y
    simpa only [dotProduct, ← sq,Y] using (show μ*(eigCoord U y ⬝ᵥ eigCoord U y) ≤ 1 by rwa [h])
  · rw [← hYO]; apply Finset.sum_congr rfl; intro i _
    change X i *((n:ℝ)*Y i^2) = _
    rw [← hXY]; ring
  · calc
      _ = ∑ i, (O i)^2/n := by
        apply Finset.sum_congr rfl; intro i _
        change X i ^2 * ((n:ℝ)*Y i^2) = _
        rw [← hXY]; field_simp
      _ = 1 := by rw [← Finset.sum_div,hOO,div_self hn'.ne']
  · have h3 : (∑ i, X i^3*((n:ℝ)*Y i^2)) =
          (∑ i, HA.eigenvalues i*(O i)^2)/(n:ℝ)^2+b*(μ/n) := calc
      _ = ∑ i, (HA.eigenvalues i*(O i)^2/(n:ℝ)^2 + b*μ*(O i)^2/(n:ℝ)^2) := by
        apply Finset.sum_congr rfl; intro i _
        rw [← hXY]; dsimp [X]; field_simp
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
                    ← Finset.mul_sum,hOO]; field_simp
    change 0 =
      (∑ i, (X i-b*(μ/n))^2) - 1 +
        (2-b)*(1+b*(μ/n)-∑ i, X i^3*((n:ℝ)*Y i^2))
    have heig : (∑ i, (X i-b*(μ/n))^2) = (∑ i, (HA.eigenvalues i)^2)/(n:ℝ)^2 := by
      simp [X,div_pow,Finset.sum_div]
    rw [h3,hYO3,heig,hF]
    have entry (i j) : (A i j)^2=1-(2-b)*(1-A i j) := by
      change (1-b*H i j)^2=1-(2-b)*(1-(1-b*H i j))
      rcases hbin i j with h|h <;> rw [h] <;> ring
    have hsq : (∑ i, ∑ j,(A i j)^2) = (n:ℝ)^2-(2-b)*((n:ℝ)^2-∑ i, ∑ j,A i j) := by
      simp [entry,Finset.sum_sub_distrib,← Finset.mul_sum,pow_two]
    rw [hsq]
    field_simp; ring

end
end SP08
end

-- module BandSpectrum
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
open scoped BigOperators
noncomputable section
/-- `unified_box` uses `TailOK` and the squared-spread bounds to control the
    interior eigenvalues and the sum of the two extreme eigenvalues. The resulting
    `SideForm` bounds exclude local entry patterns, and the trace bound supplies
    a lower bound on the number of diagonal ones. -/
theorem unified_box {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    {b M : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) (hmul : (4-b)*M=1)
    {α f γ D : ℝ} (hα : 0 ≤ α) (hf : 0 ≤ f) (hγ : 0 ≤ γ)
    (hα2 : 8 ≤ 3*α^2) (budget : TailOK f γ b D)
    (hH : H.IsHermitian)
    (hbin : ∀ i j, H i j=0 ∨ H i j=1)
    (hdiag : ∃ i, H i i=1) (hzero : ∃ i, H i i=0)
    (hlo : 4*M*(n:ℝ)^2-b*D ≤ (spread (boxMatrix b H))^2)
    (hupper : (spread (boxMatrix b H))^2 ≤ 4*M*(n:ℝ)^2) :
    let A := boxMatrix b H
    SideForm A 1 (f*b) ∧ SideForm A (-1) (γ*b) ∧
    (1-b*M)*(n:ℝ)-b*γ*α ≤ sSup (spectrum ℝ A)+sInf (spectrum ℝ A) ∧
    |A.trace-(1-b*M)*(n:ℝ)| ≤ b*γ*(Real.sqrt ((n:ℝ)-2)+α) := by
  classical
  let A := boxMatrix b H
  let HA := box_hermitian hH b
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hnorm : (2:ℝ) ≤ n := by exact_mod_cast hn
  change _ ≤ (spread A)^2 at hlo
  change (spread A)^2 ≤ _ at hupper
  have hb0 : 0 < b := by linarith
  have hmin : sInf (spectrum ℝ A) ≤ 0 := by
    obtain ⟨i,hi⟩ := hdiag
    apply (diagonal_bounds HA i).1.trans
    simp [boxMatrix,hi,hb]
  have hmax : 1 ≤ sSup (spectrum ℝ A) := by
    obtain ⟨i,hi⟩ := hzero
    exact le_trans (by simp [boxMatrix,hi] : 1 ≤ boxMatrix b H i i) (diagonal_bounds HA i).2
  obtain ⟨m,hm,τ,hX0,hτ,hmass,hmom1,hmom2,hF⟩ :=
    complement_measure hn0 hb0 hH hdiag hbin
  let X := fun i => HA.eigenvalues i / (n:ℝ) + b*m
  let u := sSup (spectrum ℝ A)/(n:ℝ)+b*m
  let l := sInf (spectrum ℝ A)/(n:ℝ)+b*m
  let c := (u+l)/2
  let d := spread A/(2*(n:ℝ))
  have hd : 0 < d := div_pos (by unfold spread;linarith only [hmin,hmax]) (by positivity)
  have hdn : 2*d*(n:ℝ) = spread A := by dsimp [d]; field_simp
  have hgap : u-l = 2*d := by
    dsimp [u,l,d,spread]; field_simp; ring
  have huc : u = c+d := by dsimp [c]; linarith only [hgap]
  have hlc : l = c-d := by dsimp [c]; linarith only [hgap]
  obtain ⟨hlom,hhi⟩ := spectrum_extremes hn0 HA
  rw [HA.spectrum_real_eq_range_eigenvalues] at hlom hhi
  obtain ⟨p,hp⟩ := hhi
  obtain ⟨q,hq⟩ := hlom
  rw [← HA.spectrum_real_eq_range_eigenvalues] at hp hq
  have hp' : X p = c+d := by dsimp [X]; rw [hp]; exact huc
  have hq' : X q = c-d := by dsimp [X]; rw [hq]; exact hlc
  have hpq : p ≠ q := by
    intro he
    rw [he,hq'] at hp'
    linarith only [hp',hd]
  have hl0 : 0 ≤ c-d := by rw [← hq']; exact hX0 q
  have hX (i : Fin n) : c-d ≤ X i ∧ X i ≤ c+d := by
    rw [← hlc, ← huc]
    exact ⟨add_le_add
      (div_le_div_of_nonneg_right
        (csInf_le A.finite_real_spectrum.bddBelow (HA.eigenvalues_mem_spectrum_real i)) hn'.le) le_rfl,
      add_le_add
        (div_le_div_of_nonneg_right
          (le_csSup A.finite_real_spectrum.bddAbove (HA.eigenvalues_mem_spectrum_real i)) hn'.le) le_rfl⟩
  let t := b*m
  let T := bulk X p q t
  let G := ∑ i, X i*(momentKernel X c d i*τ i)
  let R := 2*c-1-(c^2-d^2)/m
  let Neg := bulkNeg X p q t
  let U := ∑ i, if i=p ∨ i=q then (0:ℝ) else (max (X i-t) 0)^2
  let ρ := Real.sqrt Neg
  let z := Real.sqrt U
  have hr : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : ρ^2 = Neg := Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by split <;> positivity))
  have hz2 : z^2 = U := Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by split <;> positivity))
  have hsum : T = ρ^2+z^2 := by
    rw [hr2,hz2]; dsimp only [T,Neg,U,bulk,bulkNeg]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : i=p ∨ i=q
    · simp [h]
    · rcases le_total (X i-t) 0 with hh|hh <;> simp [h,hh]
  have hRG := kernel_negative_moment X τ hr (show 0 ≤ t by dsimp [t];positivity) hr2
    hm hl0 hp' hq' hX hτ hmass hmom1 hmom2
  have hid := perturbed_identity X τ hpq hp' hq' hmom1 hmom2 hF
  change 0 = 2*(c-t)^2+(2-b)*(c-1)^2+(2-b)*t+(2-(2-b))*d^2-1+T+(2-b)*G at hid
  let e := 1/(n:ℝ)
  let ε := M-d^2
  have hd2 : (spread A)^2 = 4*d^2*(n:ℝ)^2 := by rw [← hdn]; ring
  have hε : 0 ≤ ε := by
    apply nonneg_of_mul_nonneg_right (a := (n:ℝ)^2) _ (sq_pos_of_pos hn')
    dsimp [ε]; nlinarith only [hd2,hupper]
  have en : e^2*(n:ℝ)^2=1 := by dsimp [e]; field_simp
  have gap : 4*ε*(n:ℝ)^2 ≤ b*D := by dsimp [ε]; linarith only [hd2,hlo]
  have scaled : b*(3-b)*ε ≤ b^2*((3-b)*D)*e^2/4 := by
    have ge := mul_le_mul_of_nonneg_left gap
      (show 0 ≤ b*(3-b)*e^2 by exact mul_nonneg (mul_nonneg hb0.le (by linarith)) (sq_nonneg e))
    nlinarith only [ge,congrArg (fun x : ℝ => b*(3-b)*ε*x) en]
  have fa : b*(3-b)*ε ≤ (f*b*e)^2 := by
    nlinarith only [scaled,mul_le_mul_of_nonneg_left budget.1
      (mul_nonneg (sq_nonneg b) (sq_nonneg e))]
  have fu : b*(3-b)*ε ≤ b/2*(γ*b*e)^2 := by
    nlinarith only [scaled,mul_le_mul_of_nonneg_left budget.2
      (mul_nonneg (sq_nonneg b) (sq_nonneg e))]
  have e0 : 0<e := div_pos zero_lt_one hn'
  have hmain := scalar_unified (z := z) (e := e) (ε := ε) (c := c) (d := d) (m := m) (ρ := ρ)
    (R := R) (G := G) hα hγ hα2 fa fu hb hb' hmul e0
    hε (by dsimp [ε]; ring) hm hr
    (by nlinarith only [mul_nonneg hl0 (show 0 ≤ c+d by linarith only [hl0,hd])])
    (by dsimp [R]; field_simp) hRG (by
      dsimp only [t] at hid
      nlinarith only [hid,hsum])
  let g (i : Fin n) := if i=p ∨ i=q then (0:ℝ) else HA.eigenvalues i
  have htail : (∑ i, (g i)^2) = (n:ℝ)^2*(ρ^2+z^2) := by
    rw [← hsum]; dsimp only [T,bulk]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [g,X,t]; split <;> field_simp <;> ring
  have hh : (∑ i, (g i)^2) ≤ (γ*b)^2 := calc
    _ = (n:ℝ)^2*(ρ^2+z^2) := htail
    _ ≤ (n:ℝ)^2*((γ*b*e)^2) := mul_le_mul_of_nonneg_left hmain.2.1 (sq_nonneg _)
    _ = _ := by dsimp [e]; field_simp
  have tracesplit : A.trace = (∑ i, g i)+HA.eigenvalues p+HA.eigenvalues q := calc
    A.trace = ∑ i, HA.eigenvalues i := HA.trace_eq_sum_eigenvalues
    _ = ∑ i, (g i+(if i=p then HA.eigenvalues p else 0)+(if i=q then HA.eigenvalues q else 0)) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i=p
      · subst i; simp [g,hpq]
      by_cases hj : i=q
      · subst i; simp [g,hpq.symm]
      simp [g,hi,hj]
    _ = _ := by simp [Finset.sum_add_distrib]
  let mask (i : Fin n) : ℝ := if i=p ∨ i=q then 0 else 1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ mask g
  have eqm (i) : mask i*g i = g i := by dsimp [mask,g];split <;> simp
  have em (i) : mask i ^ 2 = 1-(if i=p then (1:ℝ) else 0)-(if i=q then 1 else 0) := by
    by_cases h : i=p
    · subst i; simp [mask,hpq]
    by_cases j : i=q <;> simp [mask,h,j,hpq.symm]
  simp only [eqm,em,Finset.sum_sub_distrib] at hcs
  simp at hcs
  have nn : 0 ≤ (n:ℝ)-2 := by linarith
  have htr := abs_le_of_sq_le_sq (show (∑ i,g i)^2 ≤ (γ*b*Real.sqrt ((n:ℝ)-2))^2 by
    rw [mul_pow,Real.sq_sqrt nn]
    nlinarith only [hcs,mul_le_mul_of_nonneg_left hh nn]) (by positivity)
  have hcent := abs_le.mp hmain.2.2
  have hsum1 : (HA.eigenvalues p+HA.eigenvalues q) = 2*(c-b*m)*n := by
    dsimp [c,u,l]; rw [hp,hq]; field_simp; ring
  have he' : e*(n:ℝ)=1 := by dsimp [e]; field_simp
  have hcenlo := mul_le_mul_of_nonneg_right hcent.1 hn'.le
  have hcenhi := mul_le_mul_of_nonneg_right hcent.2 hn'.le
  have hi_bound (i : Fin n) (hip : i ≠ p) (hiq : i ≠ q) : HA.eigenvalues i ≤ f*b := by
    have hsingle := Finset.single_le_sum
      (f := fun j => if j=p ∨ j=q then (0:ℝ) else (max (X j-t) 0)^2)
      (fun j _ => by split <;> positivity) (Finset.mem_univ i)
    change _ ≤ U at hsingle
    simp only [ite_eq_right (not_or_intro hip hiq)] at hsingle
    have hpos := (hsingle.trans_eq hz2.symm).trans hmain.1
    have hxi : X i-t = HA.eigenvalues i/(n:ℝ) := by dsimp [X,t]; ring
    rw [hxi] at hpos
    by_cases hh' : 0 ≤ HA.eigenvalues i
    · rw [max_eq_left (div_nonneg hh' hn'.le)] at hpos
      dsimp [e] at hpos
      field_simp at hpos
      apply le_of_abs_le;apply abs_le_of_sq_le_sq _ (by positivity)
      nlinarith only [hpos]
    · exact (lt_of_not_ge hh').le.trans (by positivity)
  have lo_bound (i : Fin n) (hip : i ≠ p) (hiq : i ≠ q) : -HA.eigenvalues i ≤ γ*b := by
    have hi2 := (Finset.single_le_sum (f := fun j => (g j)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hh
    simp only [g, ite_eq_right (not_or_intro hip hiq)] at hi2
    exact (neg_le_abs _).trans (abs_le_of_sq_le_sq hi2 (by positivity))
  refine ⟨side_of_spectrum HA p 1 _ ?_, side_of_spectrum HA q (-1) _ ?_, ?_⟩
  · intro i hip
    rw [one_mul]
    by_cases hi : i=q
    · rw [hi, hq]
      exact hmin.trans (by positivity)
    · exact hi_bound i hip hi
  · intro i hiq
    rw [neg_one_mul]
    by_cases hi : i=p
    · rw [hi, hp]
      exact (neg_nonpos.mpr (zero_le_one.trans hmax)).trans (by positivity)
    · exact lo_bound i hi hiq
  have hf' : 1-b*M=2*((2-b)*M) := by linarith only [hmul]
  have er := congrArg (fun x : ℝ => α*γ*b*x) he'
  constructor
  · rw [hf',← hp,← hq,hsum1]
    nlinarith only [hcenlo,er]
  rw [hf',abs_le,tracesplit,add_assoc _ (HA.eigenvalues p),hsum1]
  constructor <;> nlinarith only [(abs_le.mp htr).1,(abs_le.mp htr).2,hcenlo,hcenhi,er]
end
end IntervalSpread
end

-- module BandSmallEnergy
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section
/-- At orders four and seven, too few diagonal ones force enough entries equal to
    `a` within the two sign classes to bound the squared Frobenius norm.
    `unified_counts` uses this in the exceptional branches of `Valid.count`. -/
theorem small_energy {n p : ℕ} {a E : ℝ} (hl : -1<a) (hu : a≤0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hend : ∀ i j, A i j=a ∨ A i j=1)
    (P : Finset (Fin n)) (dd : ∀ i, i∉P → A i i=a)
    (g : Fin n → ℝ) (sign : ∀ i j, A i i=a → A j j=a →
      g i≠0 ∧ (A i j=a ↔ 0<g i*g j) ∧ (A i j=1 ↔ g i*g j<0))
    (cases : (n=4 ∧ p=2 ∧ E=5) ∨ (n=7 ∧ p=3 ∧ E=13))
    (hp : P.card<p) :
    (∑ i, ∑ j,(A i j)^2) ≤ (n:ℝ)^2-(1-a^2)*E := by
  classical
  let K := Finset.univ.filter (fun i => i∉P ∧ 0<g i)
  let L := Finset.univ.filter (fun i => i∉P ∧ ¬0<g i)
  let χ (X : Finset (Fin n)) (i : Fin n) : ℝ := if i∈X then 1 else 0
  have k (i) : i∈K ↔ i∉P ∧ 0<g i := by simp [K]
  have l (i) : i∈L ↔ i∉P ∧ ¬0<g i := by simp [L]
  have dis (i) (hi : i∈K) : i∉L := fun h => ((l i).mp h).2 ((k i).mp hi).2
  have count (X : Finset (Fin n)) : ∑ i,χ X i=(X.card:ℝ) := by
    dsimp only [χ];rw [← Finset.sum_filter];simp
  have tot (i) : (1:ℝ)=χ P i+χ K i+χ L i := by
    by_cases h : i∈P <;> by_cases t : 0<g i <;> simp [χ,k,l,h,t]
  have NN := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => tot i)
  simp only [Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at NN
  have R : 0≤1-a^2 := by nlinarith
  have entry (i j) : (A i j)^2 ≤ 1-(1-a^2)*(χ K i*χ K j+χ L i*χ L j) := by
    by_cases h : i∈K ∧ j∈K
    · obtain ⟨ip,ig⟩ := (k i).mp h.1
      obtain ⟨jp,jg⟩ := (k j).mp h.2
      rw [(sign i j (dd i ip) (dd j jp)).2.1.mpr (mul_pos ig jg)]
      simp [χ,h.1,h.2,dis i h.1]
    by_cases t : i∈L ∧ j∈L
    · obtain ⟨ip,ig⟩ := (l i).mp t.1
      obtain ⟨jp,jg⟩ := (l j).mp t.2
      have neg (s) (u : s∉P) (v : ¬0<g s) := lt_of_le_of_ne (le_of_not_gt v) (sign s s (dd s u) (dd s u)).1
      rw [(sign i j (dd i ip) (dd j jp)).2.1.mpr (mul_pos_of_neg_of_neg (neg i ip ig) (neg j jp jg))]
      simp [χ,t.1,t.2,show i∉K from fun z => dis i z t.1]
    have z (X : Finset (Fin n)) (u : ¬(i∈X ∧ j∈X)) : χ X i*χ X j=0 := by
      by_cases x : i∈X
      · simp [χ,show j∉X from fun y => u ⟨x,y⟩]
      simp [χ,x]
    rw [z K h,z L t]
    rcases hend i j with e|e <;> rw [e] <;> linarith
  have F := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => entry i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,count,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at F
  have step (x : ℕ) (j : ℕ) : 0 ≤ ((x:ℝ)-j)*(x-j-1) := by
    rcases le_or_gt x j with h|h
    · have hx : (x:ℝ)≤j := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hx : (j:ℝ)+1≤x := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have bound : E ≤ (K.card:ℝ)^2+L.card^2 := by
    rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have a1 : (P.card:ℝ) ≤ 1 := by exact_mod_cast (show P.card ≤ 1 by omega)
      norm_num at NN
      have sk := step K.card 1
      have sl := step L.card 1
      norm_num at sk sl
      nlinarith only [a1,NN,sk,sl]
    · have a1 : (P.card:ℝ) ≤ 2 := by exact_mod_cast (show P.card ≤ 2 by omega)
      norm_num at NN
      have sk := step K.card 2
      have sl := step L.card 2
      norm_num at sk sl
      nlinarith only [a1,NN,sk,sl]
  nlinarith only [F,mul_le_mul_of_nonneg_left bound R]

end
end IntervalSpread
end

-- module SmallPair
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section
/-- The two unit vectors in the frame have the same squared norm, so their
    coordinate squares cannot be strictly ordered everywhere. Both endpoints
    therefore occur on the diagonal, as needed by `unified_box`. -/
theorem both_diagonals {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (pub : PublishedInputs) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    (∃ i, A i i=1) ∧ (∃ i, A i i=a) := by
  obtain ⟨f,g,hf,hg,one,low,_⟩ := maximizer_frame hn hl hu pub ha hm
  have ep := pub.2 a hl hu n hn A ha hm
  rw [normSq_eq] at hf hg
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  constructor
  · by_contra! h
    have lt : ∑ i, f i^2 < ∑ i,g i^2 := Finset.sum_lt_sum_of_nonempty ne fun i _ => by
      nlinarith only [(low i i).mp ((ep i i).resolve_right (h i))]
    linarith
  · by_contra! h
    have lt : ∑ i, g i^2 < ∑ i,f i^2 := Finset.sum_lt_sum_of_nonempty ne fun i _ => by
      nlinarith only [(one i i).mp ((ep i i).resolve_left (h i))]
    linarith
/-- With exactly two diagonal `a` entries and all other entries `1`, the squared
    spread is below the size-one candidate. `unified_window_structure` uses
    this comparison when there are only two indices outside the diagonal-one block. -/
theorem two_exceptions {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (hl : -1<a) (hu : a ≤ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm)
    (hs : (n:ℝ) < spread A) {i j : Fin n} (ij : i≠j)
    (pat : ∀ s t, A s t = if (s=i ∧ t=i) ∨ (s=j ∧ t=j) then a else 1) :
    (spread A)^2 < candSq n 1 a := by
  classical
  let b := 1-a
  have bp : 0 < b := by dsimp [b];linarith
  let L := sSup (spectrum ℝ A)
  let l := sInf (spectrum ℝ A)
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have form (x : Fin n → ℝ) (s) :
      (A *ᵥ x) s=(∑ t,x t)-(if s=i then b*x i else 0)-(if s=j then b*x j else 0) := by
    have eq (t) : A s t*x t=x t-(if t=i then (if s=i then b*x i else 0) else 0)-
        (if t=j then (if s=j then b*x j else 0) else 0) := by
      rw [pat]
      by_cases ti : t=i
      · subst t; simp [ij,b]; split <;> ring
      by_cases tj : t=j
      · subst t; simp [ij.symm,b]; split <;> ring
      simp [ti,tj]
    simp [Matrix.mulVec,dotProduct,eq,Finset.sum_sub_distrib]
  obtain ⟨lo,hi⟩ := spectrum_extremes (by omega : 0<n) (show A.IsHermitian from ha)
  obtain ⟨y,hy,ey⟩ := unit_eigenvector ha lo
  have lb : -b ≤ l := by
    have H := quadratic_eigen ey
    rw [hy,mul_one] at H
    have eq : quadratic A y=(∑ t,y t)^2-b*(y i^2+y j^2) := by
      simp only [quadratic,dotProduct,form,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      simp;ring
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t => y t^2)
      (Finset.subset_univ ({i,j} : Finset _)) (fun t _ _ => sq_nonneg _)
    rw [Finset.sum_pair ij,← normSq_eq,hy] at bound
    change quadratic A y=l at H
    nlinarith only [H,eq,sq_nonneg (∑ t,y t),mul_le_mul_of_nonneg_left bound bp.le]
  obtain ⟨x,hx,ex⟩ := unit_eigenvector ha hi
  let S := ∑ t, x t
  have eq (s) : S-(if s=i then b*x i else 0)-(if s=j then b*x j else 0)=L*x s :=
    (form x s).symm.trans (congrFun ex s)
  have e1 : (L+b)*x i=S := by have h := eq i; simp [ij] at h; linarith
  have e2 : (L+b)*x j=S := by have h := eq j; simp [ij.symm] at h; linarith
  change (n:ℝ)<L-l at hs
  have ll : 0<L := by
    dsimp [b] at lb
    linarith
  have sn : S ≠ 0 := by
    intro h
    have xi := (mul_eq_zero.mp (e1.trans h)).resolve_left (by positivity)
    have xj := (mul_eq_zero.mp (e2.trans h)).resolve_left (by positivity)
    have z (s) : x s=0 := by
      have H := eq s
      simp [h,xi,xj] at H
      exact H.resolve_left ll.ne'
    simp [normSq_eq,z] at hx
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ => eq s)
  simp [Finset.sum_sub_distrib,← Finset.mul_sum] at sum
  change (n:ℝ)*S-b*x i-b*x j=L*S at sum
  have poly : L^2=(n-b)*L+b*(n-2) := by
    apply mul_right_cancel₀ sn
    linear_combination -(L+b)*sum - b*e1 - b*e2
  have lt : L<n := by
    have h : 0<((n:ℝ)-L)*(L+b) := by nlinarith only [poly,bp]
    linarith only [pos_of_mul_pos_left h (add_pos ll bp).le]
  have strict : (n:ℝ)*L+b*L < (n:ℝ)^2+b*n-2*b := by
    have h : 0<((n:ℝ)-L)^2 := sq_pos_of_pos (sub_pos.mpr lt)
    nlinarith only [poly,h]
  change (L-l)^2 < _
  have hle := pow_le_pow_left₀ (by linarith : 0≤L-l) (show L-l≤L+b by linarith) 2
  unfold candSq
  rw [Nat.cast_one]
  dsimp [b] at poly strict hle
  nlinarith only [poly,strict,hle]
end
end IntervalSpread
end

-- module PatternPlanes
section
namespace IntervalSpread
open Matrix SP08
open scoped BigOperators Matrix
noncomputable section

private theorem side_plane {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {σ β : ℝ}
    (hh : SideForm A σ β) (L : Matrix (Fin n) (Fin 2) ℝ) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      σ*quadratic A (L *ᵥ ![x,y]) ≤ β*normSq (L *ᵥ ![x,y]) := by
  obtain ⟨f,hf⟩ := hh
  let D := f ᵥ* L
  have nz : ∃ x y : ℝ, (x≠0 ∨ y≠0) ∧ D 0*x+D 1*y=0 := by
    by_cases h : D 0=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨-(D 1),D 0,Or.inr h,by ring⟩
  obtain ⟨x,y,hz,H⟩ := nz
  refine ⟨x,y,hz,hf _ ?_⟩
  rw [dotProduct_mulVec]
  simpa only [dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons] using H
/-- `Forbids B d σ β` witnesses a two-dimensional family on which the signed
    form of `B` exceeds the squared-norm bound computed at the minimum group sizes `d`.
    `exclude_groups` lifts this family to vectors constant on each group,
    where a nonzero choice of coefficients satisfies the `SideForm` orthogonality condition. -/
def Forbids {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℕ) (σ β : ℝ) : Prop :=
  ∃ W : Matrix (Fin m) (Fin 2) ℝ, ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
    let w := W *ᵥ ![x,y]
    β*(∑ i, (w i)^2/(d i:ℝ)) < σ*quadratic B w

theorem exclude_groups {m : ℕ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {σ β : ℝ} (hb : 0 ≤ β) (hh : SideForm A σ β)
    {B : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (H : Forbids B d σ β) (S : Fin m → Finset (Fin n))
    (hS : ∀ i, d i ≤ (S i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hA : ∀ i j u v, u ∈ S i → v ∈ S j → A u v=B i j) : False := by
  classical
  let U : Matrix (Fin n) (Fin m) ℝ := fun i j => if i ∈ S j then 1/((S j).card:ℝ) else 0
  have hc (i) : 0 < ((S i).card:ℝ) := by exact_mod_cast (hd i).trans_le (hS i)
  have avg (i : Fin m) (f : Fin n → ℝ) :
      (∑ u, U u i * f u) = (∑ u ∈ S i, f u) / ((S i).card:ℝ) := by
    simp [U,ite_mul,Finset.sum_ite_mem,← Finset.mul_sum,div_eq_inv_mul]
  have avg' (i : Fin m) (f : Fin n → ℝ) :
      (∑ u, f u * U u i) = (∑ u ∈ S i, f u) / ((S i).card:ℝ) := by
    simpa only [mul_comm] using avg i f
  have hq : Uᵀ*(A*U)=B := by
    ext i j
    rw [Matrix.mul_apply]; simp only [transpose_apply,avg]
    have row (u : Fin n) (hu : u ∈ S i) : (A*U) u j=B i j := by
      rw [Matrix.mul_apply,avg']
      rw [Finset.sum_congr rfl (fun v hv => hA i j u v hu hv)]
      simp [nsmul_eq_mul,(hc j).ne']
    rw [Finset.sum_congr rfl row]; simp [nsmul_eq_mul,(hc i).ne']
  have hnorm : Uᵀ*U=diagonal (fun i => 1/((S i).card:ℝ)) := by
    ext i j
    rw [Matrix.mul_apply]; simp only [transpose_apply,avg]
    by_cases hij : i=j
    · subst j
      rw [Finset.sum_congr rfl (fun u hu => show U u i=1/((S i).card:ℝ) by simp [U,hu])]
      simp [nsmul_eq_mul,(hc i).ne']
    · have zero (u : Fin n) (hu : u ∈ S i) : U u j=0 := by
        have hn := Finset.disjoint_left.mp (hdis i j hij) hu
        simp [U,hn]
      rw [Finset.sum_congr rfl zero]; simp [diagonal_apply_ne _ hij]
  obtain ⟨W,hW⟩ := H
  obtain ⟨x,y,hnz,hbound⟩ := side_plane hh (U*W)
  let w := W *ᵥ ![x,y]
  have e1 : quadratic A (U *ᵥ w)=quadratic B w := by
    change (U *ᵥ w) ⬝ᵥ (A *ᵥ (U *ᵥ w)) = _
    rw [dotProduct_comm,← dotProduct_transpose_mulVec,mulVec_mulVec,mulVec_mulVec]
    rw [Matrix.mul_assoc,hq]
  have e2 : normSq (U *ᵥ w)=∑ i,(w i)^2/((S i).card:ℝ) := by
    change (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = _
    rw [← dotProduct_transpose_mulVec,mulVec_mulVec,hnorm]
    unfold dotProduct
    apply Finset.sum_congr rfl; intro i _
    rw [mulVec_diagonal]; ring
  rw [← mulVec_mulVec] at hbound
  change σ*quadratic A (U *ᵥ w) ≤ β*normSq (U *ᵥ w) at hbound
  rw [e1,e2] at hbound
  have hle : (∑ i,(w i)^2/((S i).card:ℝ)) ≤ ∑ i,(w i)^2/(d i:ℝ) := by
    apply Finset.sum_le_sum; intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast hd i) (by exact_mod_cast hS i)
  exact (not_lt_of_ge (hbound.trans (mul_le_mul_of_nonneg_left hle hb))) (hW x y hnz)
theorem group_rule {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (HA : A.IsSymm) {σ β : ℝ} (hβ : 0 ≤ β) (hh : SideForm A σ β)
    (X Y Z : Finset (Fin n)) {a b c d e f : ℝ} {x y z : ℕ}
    (hcert : Forbids !![a,b,c;b,d,e;c,e,f] ![x,y,z] σ β)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hX : x ≤ X.card) (hY : y ≤ Y.card) (hZ : z ≤ Z.card)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (h11 : ∀ i ∈ X, ∀ j ∈ X, A i j=a) (h12 : ∀ i ∈ X, ∀ j ∈ Y, A i j=b)
    (h13 : ∀ i ∈ X, ∀ j ∈ Z, A i j=c) (h22 : ∀ i ∈ Y, ∀ j ∈ Y, A i j=d)
    (h23 : ∀ i ∈ Y, ∀ j ∈ Z, A i j=e) (h33 : ∀ i ∈ Z, ∀ j ∈ Z, A i j=f) : False := by
  have symm (i j) : A j i=A i j := congrFun (congrFun (show A.IsSymm from HA) i) j
  apply exclude_groups hβ hh (fun i => by fin_cases i <;> assumption) hcert ![X,Y,Z]
    (fun i => by fin_cases i <;> assumption)
  · intro i j hij; fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | exact hxy | exact hxz | exact hyz |
      exact hxy.symm | exact hxz.symm | exact hyz.symm
  · intro i j u v hu hv; fin_cases i <;> fin_cases j
    all_goals first | exact h11 _ hu _ hv | exact h12 _ hu _ hv | exact h13 _ hu _ hv |
      exact h22 _ hu _ hv | exact h23 _ hu _ hv | exact h33 _ hu _ hv |
      exact (symm v u).trans (h12 _ hv _ hu) | exact (symm v u).trans (h13 _ hv _ hu) |
      exact (symm v u).trans (h23 _ hv _ hu)


end
end IntervalSpread
end

-- module MixedDet
section
namespace IntervalSpread
open SP08 Matrix
noncomputable section

theorem plane_pd {u v w x y : ℝ} (hu : 0<u) (hd : v^2<u*w)
    (hn : x≠0 ∨ y≠0) : 0<u*x^2+2*v*x*y+w*y^2 := by
  by_cases hh : y=0
  · subst y;rcases hn with h|h <;> first | exact (h rfl).elim | simpa using mul_pos hu (sq_pos_of_ne_zero h)
  · apply pos_of_mul_pos_right (a := u) _ hu.le
    nlinarith only [sq_nonneg (u*x+v*y),mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hh)]
/-- A positive leading coefficient and determinant give a `Forbids` plane for
    an outside index with both `1` and `a` connections to the all-ones block.
    `refined_neighborhood` uses the plane to exclude such a split. -/
theorem mixed_det_pattern {a β : ℝ} {u v : ℕ} (hu : 0<u) (hv : 0<v) (hb : 0<β)
    (hr : β<1) (hdet : 0<β*(a-β)*((u:ℝ)+v-β)+(1-a)^2*u*v-β*(u+a^2*v)) :
    Forbids !![1,1,1;1,1,a;1,a,a] ![u,v,1] 1 β := by
  let A := β/(u:ℝ)
  let B := β/(v:ℝ)
  let b := 1-a
  have u0 : 0<(u:ℝ) := by exact_mod_cast hu
  have v0 : 0<(v:ℝ) := by exact_mod_cast hv
  have A0 : 0<A := div_pos hb u0
  have B0 : 0<B := div_pos hb v0
  have a1 : A<1 := by
    have h : (1:ℝ) ≤ u := by exact_mod_cast hu
    exact (div_lt_iff₀ u0).mpr (by simpa using hr.trans_le h)
  let Z := A+B
  have z0 : 0<Z := add_pos A0 B0
  let U := Z-A*B
  let V := Z-A*b
  let W := Z*(a-β)+b^2
  have U0 : 0<U := by dsimp [U,Z];nlinarith only [A0,mul_pos (sub_pos.mpr a1) B0]
  have posdet : V^2<U*W := by
    have eq : (U*W-V^2)*(u:ℝ)*v=Z*(β*(a-β)*((u:ℝ)+v-β)+(1-a)^2*u*v-β*(u+a^2*v)) := by
      dsimp [U,W,V,Z,A,B,b];field_simp;ring
    have H := mul_pos z0 hdet
    apply sub_pos.mp;apply pos_of_mul_pos_left (b := (u:ℝ)*v) _ (mul_nonneg u0.le v0.le)
    nlinarith only [eq,H]
  refine ⟨!![B,b;A,-b;0,Z],?_⟩
  intro x y nxy
  have H := plane_pd U0 posdet nxy
  let w1 := B*x+b*y
  let w2 := A*x-b*y
  let w3 := Z*y
  have eq : (w1+w2)^2+2*w1*w3+2*a*w2*w3+a*w3^2-
      (A*w1^2+B*w2^2+β*w3^2)=Z*(U*x^2+2*V*x*y+W*y^2) := by
    dsimp [w1,w2,w3,Z,U,V,W,b];ring
  have H' := mul_pos z0 H
  have E1 : β*(w1^2/(u:ℝ))=A*w1^2 := by dsimp [A];ring
  have E2 : β*(w2^2/(v:ℝ))=B*w2^2 := by dsimp [B];ring
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three]
  simp only [← sub_eq_add_neg]
  change β*(w1^2/(u:ℝ)+w2^2/(v:ℝ)+w3^2) <
    w1*(w1+w2+w3)+w2*(w1+w2+a*w3)+w3*(w1+a*w2+a*w3)
  rw [mul_add,mul_add,E1,E2]
  apply sub_pos.mp
  calc
    0 < _ := H'
    _ = _ := by rw [← eq];ring
end
end IntervalSpread
end

-- module BandThirdVertex
section
namespace IntervalSpread
open SP08 Matrix
noncomputable section

private theorem four_plane {w : UnifiedRow} (V : w.Valid) (room : ¬(w.N < 28 ∧ w.N≤w.p+2)) {a b c : ℝ}
    (hb : b=1-a) (hb1 : w.L ≤ b) (hc : c=a ∨ c=1) :
    Forbids !![1,1,1,c;1,a,1,a;1,1,a,1;c,a,1,a] ![w.p,1,1,1] (-1) (w.u*b) := by
  obtain ⟨x1,x2,y1,y2⟩ := V.four.resolve_left room
  have l0 : 0<w.L := by linarith [V.lo]
  have b0 : 0 < b := by linarith
  have ha : a = 1-b := by linarith
  rcases hc with rfl | rfl
  · refine ⟨!![-1,-1/2;1,0;0,1;0,-1/2],?_⟩
    intro x y hn
    have E := mul_pos b0 (plane_pd y1 y2 hn)
    dsimp [UnifiedRow.Y] at E
    norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ha]
    linear_combination E
  · refine ⟨!![-4/5,-4/5;0,1/2;1,0;0,1/2],?_⟩
    intro x y hn
    have E := mul_pos b0 (plane_pd x1 x2 hn)
    dsimp [UnifiedRow.X] at E
    norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ha]
    have le : 1 ≤ b*(1/w.L) := by rw [← mul_div_assoc,mul_one];exact (one_le_div l0).mpr hb1
    have H := mul_nonneg (sub_nonneg.mpr le) (sq_nonneg (x+y))
    linear_combination E + H / 25
/-- For an opposite-sign pair with all-one connections to `P`, a third outside index
    gives a forbidden four-group pattern when its connections to `P` are uniform.
    `four_plane` uses the `Valid.four` determinants for the two possible connections to `P`. -/
theorem third_vertex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsSymm) {w : UnifiedRow} {a b : ℝ} (hb : b=1-a) (hb1 : w.L ≤ b)
    (V : w.Valid) (room : ¬(w.N < 28 ∧ w.N≤w.p+2)) (side : SideForm A (-1) (w.u*b))
    (P : Finset (Fin n)) (pcard : w.p ≤ P.card)
    (pp : ∀ s∈P, ∀ t∈P, A s t=1)
    {i j k : Fin n} (ip : i∉P) (jp : j∉P) (kp : k∉P)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (pi' : ∀ t∈P, A t i=1) (pj : ∀ t∈P, A t j=1)
    (pk : (∀ t∈P, A t k=a) ∨ (∀ t∈P, A t k=1))
    (ii : A i i=a) (jj : A j j=a) (kk : A k k=a)
    (hij : A i j=1) (hik : A i k=a) (hjk : A j k=1) : False := by
  obtain ⟨c,hc,pk'⟩ : ∃ c, (c=a ∨ c=1) ∧ ∀ t∈P, A t k=c := by
    rcases pk with h|h
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨1,Or.inr rfl,h⟩
  have sym (s t) : A t s=A s t := congrFun (congrFun ha s) t
  have nn : 0 ≤ w.u*b := mul_nonneg V.u_pos.le (by linarith [V.lo])
  have wp := V.p_pos
  apply exclude_groups nn side (fun u => by fin_cases u <;> first | exact wp | exact Nat.zero_lt_one)
    (four_plane V room hb hb1 hc) ![P,{i},{j},{k}]
    (fun u => by fin_cases u <;> first | exact pcard | exact le_of_eq (Finset.card_singleton _).symm)
  · intro s t st
    fin_cases s <;> fin_cases t
    all_goals first | exact False.elim (st rfl) | simp [ip,jp,kp,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
  · intro s t x y hx hy
    fin_cases s <;> fin_cases t
    all_goals simp at hx hy ⊢
    all_goals try subst x
    all_goals try subst y
    all_goals try assumption
    all_goals try rwa [sym]
    all_goals first | exact pp _ hx _ hy | exact pi' _ hx | exact pj _ hx | exact pk' _ hx |
      exact (sym _ _).trans (pi' _ hy) | exact (sym _ _).trans (pj _ hy) | exact (sym _ _).trans (pk' _ hy)

end
end IntervalSpread
end

-- module SimplifiedTrace
section
namespace IntervalSpread
open SP08 Matrix
noncomputable section

private theorem plane_eigen {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {p q : Fin n} (hpq : p≠q)
    {σ : ℝ} (hp : 0<σ*hB.eigenvalues p) (hq : 0<σ*hB.eigenvalues q) (s : SideForm B σ 0) : False := by
  classical
  let U := hB.eigenvectorUnitary
  obtain ⟨f,hf⟩ := s
  let v := f ᵥ* (U : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨x,y,hxy,he⟩ : ∃ x y : ℝ, (x≠0 ∨ y≠0) ∧ v p*x+v q*y=0 := by
    by_cases h : v p=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨-(v q),v p,Or.inr h,by ring⟩
  let z : Fin n → ℝ := Pi.single p x+Pi.single q y
  let w := (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ z
  have hkill : f ⬝ᵥ w=0 := by
    dsimp only [w]; rw [dotProduct_mulVec];simpa [v,z,dotProduct_add] using he
  have coord : eigCoord U w=z := by
    dsimp [eigCoord,w];rw [mulVec_mulVec,Unitary.coe_star_mul_self,one_mulVec]
  have form : quadratic B w=hB.eigenvalues p*x^2+hB.eigenvalues q*y^2 := by
    unfold quadratic
    rw [← eigCoord_dot U,coord]
    dsimp only [z];rw [add_dotProduct,single_dotProduct,single_dotProduct,eigCoord_apply hB,eigCoord_apply hB]
    change x*(hB.eigenvalues p*eigCoord U w p)+y*(hB.eigenvalues q*eigCoord U w q)=_
    rw [coord];simp [z,hpq,hpq.symm,Pi.single_eq_of_ne];ring
  have H := hf _ hkill
  rw [form,zero_mul] at H
  rcases hxy with hh|hh
  · nlinarith only [H,mul_pos hp (sq_pos_of_ne_zero hh),mul_nonneg hq.le (sq_nonneg y)]
  · nlinarith only [H,mul_pos hq (sq_pos_of_ne_zero hh),mul_nonneg hp.le (sq_nonneg x)]
/-- `SideForm B σ 0` permits at most one eigenvalue with `σ * λ > 0`.
    After removing both extremes, the sum of the signed eigenvalues is nonpositive.
    `trace_update` combines this with quadratic-form order to bound the residual trace. -/
theorem trace_side {n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : SideForm B σ 0) :
    σ*(B.trace-sSup (spectrum ℝ B)-sInf (spectrum ℝ B)) ≤ 0 := by
  classical
  obtain ⟨L,H⟩ := spectrum_extremes (by omega : 0<n) hB
  rw [hB.spectrum_real_eq_range_eigenvalues] at L H
  obtain ⟨i,hi⟩ := H
  obtain ⟨j,hj⟩ := L
  rw [← hB.spectrum_real_eq_range_eigenvalues] at hi hj
  have pair : ∃ k, i≠k ∧ hB.eigenvalues k=sInf (spectrum ℝ B) := by
    by_cases hh : i=j
    · let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨k,hk⟩ := exists_ne i
      have mm : sSup (spectrum ℝ B)=sInf (spectrum ℝ B) := hi.symm.trans (hh ▸ hj)
      refine ⟨k,hk.symm,le_antisymm ?_ (csInf_le B.finite_real_spectrum.bddBelow (hB.eigenvalues_mem_spectrum_real k))⟩
      rw [← mm]
      exact le_csSup B.finite_real_spectrum.bddAbove (hB.eigenvalues_mem_spectrum_real k)
    · exact ⟨j,hh,hj⟩
  obtain ⟨q,hiq,hq⟩ := pair
  have no (k : Fin n) (hk : k ∉ ({i,q} : Finset (Fin n))) : 0 ≤ -(σ*hB.eigenvalues k) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    by_contra! h
    have pos : 0 < σ*hB.eigenvalues k := by linarith
    rcases hσ with eq | eq
    · have bound := le_csSup B.finite_real_spectrum.bddAbove (hB.eigenvalues_mem_spectrum_real k)
      have hi' : 0 < σ*hB.eigenvalues i := by
        rw [hi, eq, one_mul]
        exact (by simpa [eq] using pos : 0 < hB.eigenvalues k).trans_le bound
      exact plane_eigen hB hk.1 pos hi' hs
    · have bound := csInf_le B.finite_real_spectrum.bddBelow (hB.eigenvalues_mem_spectrum_real k)
      have hq' : 0 < σ*hB.eigenvalues q := by
        rw [hq, eq, neg_one_mul]
        exact (by simpa [eq] using pos : 0 < -hB.eigenvalues k).trans_le (neg_le_neg bound)
      exact plane_eigen hB hk.2 pos hq' hs
  have small := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => -(σ*hB.eigenvalues k))
    (Finset.subset_univ ({i,q} : Finset (Fin n))) (fun k _ hk => no k hk)
  simp only [Finset.sum_pair hiq, Finset.sum_neg_distrib, ← Finset.mul_sum, hi, hq] at small
  have ht : B.trace = ∑ k, hB.eigenvalues k := hB.trace_eq_sum_eigenvalues
  rw [ht]
  nlinarith only [small]

theorem trace_one_negative_left {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) (hs : SideForm A (-1) 0) :
    0 ≤ A.trace-sSup (spectrum ℝ A)-sInf (spectrum ℝ A) := by
  simpa using trace_side hn ha (Or.inr rfl) hs

theorem trace_update {n : ℕ} (hn : 2 ≤ n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hs : SideForm B 1 0)
    (hmono : ∀ x, quadratic B x ≤ quadratic A x) :
    A.trace-sSup (spectrum ℝ A)-sInf (spectrum ℝ A) ≤ A.trace-B.trace := by
  obtain ⟨ub,hv,hev⟩ := unit_eigenvector hB (spectrum_extremes (by omega : 0<n) hB).2
  obtain ⟨ua,hw,hew⟩ := unit_eigenvector hA (spectrum_extremes (by omega : 0<n) hA).1
  have H := (hmono ub).trans (rayleigh_bounds hA ub).2
  have L := (rayleigh_bounds hB ua).1.trans (hmono ua)
  rw [quadratic_eigen hev,hv,mul_one,mul_one] at H
  rw [quadratic_eigen hew,hw,mul_one,mul_one] at L
  have ht := trace_side hn hB (Or.inl rfl) hs
  linarith only [ht,H,L]

end
end IntervalSpread
end

-- module MixedEnergy
section
namespace IntervalSpread

/-- The lower bound from `benchmark` dominates the quadratic used in `mixed_energy_gap`. -/
theorem middle_benchmark {n b M : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) (hm : (4-b)*M=1) :
    (1+b^2/4)*n^2-1 ≤ 4*M*n^2-b*(4-b)/4 := by
  have coef : 1+b^2/4 ≤ 4*M := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 4-b by linarith)).mp
    nlinarith only [hm,mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg (2-b))]
  nlinarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg n),sq_nonneg (2-b)]

/-- For nonpositive trace with `m ≥ l+1`, twice the squared Frobenius norm
    falls strictly below `(1+b²/4)*n² - 1`, the lower bound in `middle_benchmark`.
    The proof also uses the integer bound `2p ≤ n-1`. -/
theorem mixed_energy_gap {n k p l m b : ℝ}
    (hb : 1 ≤ b) (hu : b ≤ 15/8) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (he : n=k+p+l) (hm : l+1 ≤ m) (hs : 2*p+1 ≤ n) (ht : b*p ≤ (b-1)*n) :
    2*(n^2-b*(2-b)*(k^2+l^2+2*p*m))+1 < (1+b^2/4)*n^2 := by
  have g : 0 ≤ 2-b := by linarith
  have r : 15/64 ≤ b*(2-b) := by
    nlinarith only [mul_nonneg (show 0 ≤ 15/8-b by linarith) (show 0 ≤ b-1/8 by linarith)]
  have r0 : 0 ≤ b*(2-b) := by linarith
  have hpp : 2*b*p^2 ≤ (b-1)*n*(n-1) := by
    nlinarith only [mul_le_mul ht (show 2*p ≤ n-1 by linarith) (by linarith)
      (mul_nonneg (by linarith : 0 ≤ b-1) (by linarith : 0 ≤ n))]
  have cost : 1 < ((2-b)*n/2)^2+(2-b)*(b-1)*n+4*b*(2-b)*p := by
    nlinarith only [r,pow_le_pow_left₀ g (show 2-b ≤ (2-b)*n/2 by
      nlinarith only [mul_le_mul_of_nonneg_left hn g]) 2,
      mul_le_mul_of_nonneg_left hn (mul_nonneg g (sub_nonneg.mpr hb)),
      mul_le_mul_of_nonneg_left hp r0]
  have ident : 2*(n^2-b*(2-b)*(k^2+l^2+2*p*m)) =
      (2-b*(2-b))*n^2+2*b*(2-b)*p^2-b*(2-b)*(2*k-n)^2-4*b*(2-b)*p*(m-l) := by
    rw [he]; ring
  rw [ident]
  nlinarith only [cost,mul_le_mul_of_nonneg_left hpp g,mul_nonneg r0 (sq_nonneg (2*k-n)),
    mul_le_mul_of_nonneg_left hm (mul_nonneg r0 (show 0 ≤ p by linarith))]

end IntervalSpread
end

-- module NonpositiveTrace
section
namespace IntervalSpread
/-- For a nonpositive trace and a nonnegative residual trace `z`, the energy
    bound puts the squared spread strictly below a candidate of size `k` or `k+l`. -/
theorem compare_nonpositive_trace {a k p l z S : ℝ}
    (ha : -1 < a) (ha' : a ≤ 0) (hp : 0 < p) (hl : 0 < l)
    (hz : 0 ≤ z)
    (ht : p+a*(k+l) ≤ 0)
    (he : S ≤ 2*((k+p+l)^2-(1-a^2)*(k^2+l^2+2*p*l))-(p+a*(k+l)-z)^2) :
    let n := k+p+l
    let C := fun j : ℝ => n^2+2*(1-a)*n*j-(1-a)*(3+a)*j^2
    S < C k ∨ S < C (k+l) := by
  dsimp only
  let b := 1-a
  let r := 1-a^2
  let g := 1+a
  let n := k+p+l
  let T := p+a*(k+l)
  let C := fun j : ℝ => n^2+2*b*n*j-b*(3+a)*j^2
  let U := 2*(n^2-r*(k^2+l^2+2*p*l))-T^2
  change S < C k ∨ S < C (k+l)
  have hu : S ≤ U := by
    dsimp [U,T,n,r]
    nlinarith only [he, mul_nonpos_of_nonpos_of_nonneg ht hz, sq_nonneg z]
  have hb : 0 < b := by dsimp [b]; linarith
  have hg : 0 < g := by dsimp [g]; linarith
  have hr : 0 < r := by
    have id : r = b*g := by dsimp [r,b,g]; ring
    rw [id]
    positivity
  by_cases h : k < p
  · right
    have id : U-C (k+l) = -4*(p-k)*r*l := by dsimp [U,C,n,T,r,b]; ring
    have H : 0 < (p-k)*r*l := mul_pos (mul_pos (sub_pos.mpr h) hr) hl
    linarith
  · left
    have id : U-C k = 2*a*b*(k-p)*l-2*b*g*p*l-r*l^2 := by
      dsimp [U,C,n,T,r,b,g]
      ring
    have n₁ : 2*a*b*(k-p)*l ≤ 0 := by
      have hh : 0 ≤ k-p := sub_nonneg.mpr (le_of_not_gt h)
      have hha : 2*a ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hha hb.le) hh) hl.le
    have n₂ : 0 < 2*b*g*p*l := by positivity
    have n₃ : 0 < r*l^2 := by positivity
    linarith

end IntervalSpread
end

-- module ResidualComparison
section
namespace IntervalSpread
open NLA.Statements.SP08
/-- For positive trace, the upper bound on the residual trace `z` gives a strict
    comparison with a candidate of size `k` or `k+l`. The proof first bounds
    the expression at `m = l`, where the comparison reduces to two scalar inequalities. -/
theorem residual_compare {a k p l m z F S : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (hk : 0 ≤ k) (hp : 0<p) (hl' : 0<l) (hlm : l ≤ m) (hz : z ≤ (1-a^2)*m)
    (hT : 0<p+a*(k+l))
    (hF : F=(k+p+l)^2-(1-a^2)*(k^2+l^2+2*p*m))
    (hS : S ≤ 2*F-(p+a*(k+l)-z)^2) :
    let n := k+p+l
    let c (j : ℝ) := n^2+2*(1-a)*n*j-(1-a)*(3+a)*j^2
    S<c k ∨ S<c (k+l) := by
  let n := k+p+l
  let T := p+a*(k+l)
  let b := 1-a
  let r := 1-a^2
  let c (j : ℝ) := n^2+2*b*n*j-b*(3+a)*j^2
  change S<c k ∨ S<c (k+l)
  have b0 : 0<b := by dsimp [b];linarith
  have aa : a^2 < 1 := by nlinarith only [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  have r0 : 0<r := by dsimp [r];linarith only [aa]
  have hh : 2*T*z-z^2<2*T*r*m := by
    have zbd : z ≤ r*m := hz
    have tpos : 0<T := hT
    by_cases eq : z=0
    · subst z; nlinarith only [mul_pos tpos (mul_pos r0 (hl'.trans_le hlm))]
    · nlinarith only [mul_le_mul_of_nonneg_left zbd tpos.le,sq_pos_of_ne_zero eq]
  have tp : T ≤ p := by dsimp [T];nlinarith only [mul_nonpos_of_nonpos_of_nonneg (by linarith : a ≤ 0) (add_nonneg hk hl'.le)]
  have surplus : (2*T-4*p)*r*(m-l) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hlm)
    apply mul_nonpos_of_nonpos_of_nonneg _ r0.le;linarith only [tp,hp]
  have bound : S < 2*((k+p+l)^2-r*(k^2+l^2+2*p*l))-T^2+2*T*r*l := by
    change S ≤ 2*F-(T-z)^2 at hS
    change F=(k+p+l)^2-r*(k^2+l^2+2*p*m) at hF
    nlinarith only [hh,hS,hF,surplus]
  by_cases cmp : T ≤ 2*(p-k)
  · right
    have eq : 2*((k+p+l)^2-r*(k^2+l^2+2*p*l))-T^2+2*T*r*l-c (k+l)=
        (2*T-4*(p-k))*r*l := by dsimp [r,T,c,n,b];ring
    nlinarith only [bound,eq,mul_le_mul_of_nonneg_right cmp (mul_nonneg r0.le hl'.le)]
  · left
    have cond : 2*l ≤ (2+a)*(k+l)-p := by dsimp [T] at cmp;linarith
    have eq : 2*((k+p+l)^2-r*(k^2+l^2+2*p*l))-T^2+2*T*r*l-c k=
        2*a*b*l*((2+a)*(k+l)-p)+(b^2-2*r)*l^2 := by dsimp [r,T,c,n,b];ring
    have coeff : 2*a*b*l ≤ 0 := by apply mul_nonpos_of_nonpos_of_nonneg _ hl'.le;apply mul_nonpos_of_nonpos_of_nonneg _ b0.le;linarith
    have fin : 4*a*b+b^2-2*r= -b^2 := by dsimp [r,b];ring
    nlinarith only [bound,eq,mul_le_mul_of_nonpos_left cond coeff,congrArg (fun w : ℝ => w*l^2) fin,
      mul_pos (sq_pos_of_pos b0) (sq_pos_of_pos hl')]
end IntervalSpread
end

-- module BandResidualMatrix
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section

theorem spread_energy {n : ℕ} (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsHermitian) (hs : 0<spread A) :
    (spread A)^2 ≤ 2*(∑ i, ∑ j,(A i j)^2)-(sSup (spectrum ℝ A)+sInf (spectrum ℝ A))^2 := by
  obtain ⟨L,H⟩ := spectrum_extremes hn ha
  rw [ha.spectrum_real_eq_range_eigenvalues] at L H
  obtain ⟨p,hp⟩ := H
  obtain ⟨q,hq⟩ := L
  rw [← ha.spectrum_real_eq_range_eigenvalues] at hp hq
  have pq : p≠q := by rintro rfl; unfold spread at hs;linarith only [hs,hp,hq]
  have hF := spectralMatrix_sqsum ha.eigenvectorUnitary ha.eigenvalues
  rw [← spectralMatrix_eq ha] at hF
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (ha.eigenvalues i)^2)
    (Finset.subset_univ ({p,q} : Finset (Fin n))) (fun i _ _ => sq_nonneg _)
  simp only [Finset.sum_pair pq,hp,hq,← hF] at hb
  unfold spread; linarith only [hb]

private def ch {n : ℕ} (P : Finset (Fin n)) (i : Fin n) : ℝ := if i∈P then 1 else 0

private theorem outer_form {n : ℕ} (f x : Fin n → ℝ) :
    quadratic (fun i j => f i*f j) x=(f ⬝ᵥ x)^2 := by
  have H (i : Fin n) : (∑ j, f i*f j*x j)=f i*(f ⬝ᵥ x) := by
    simp [dotProduct,Finset.mul_sum,mul_assoc]
  dsimp only [quadratic,Matrix.mulVec,dotProduct]
  simp_rw [H]
  simp only [← mul_assoc,← Finset.sum_mul,pow_two,dotProduct];simp_rw [mul_comm (x _) (f _)]

/-- Entrywise decomposition of the two-sign residual pattern into four outer products. -/
theorem residual_entry_decomposition {n : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (P K L D : Finset (Fin n))
    (types : ∀ i, (i∈P ∧ i∉K ∧ i∉L ∧ i∉D) ∨
      (i∉P ∧ i∈K ∧ i∉L) ∨ (i∉P ∧ i∉K ∧ i∈L))

    (hentry : ∀ i j, A i j=if (i∈K ∧ j∈K) ∨ (i∈L ∧ j∈L) ∨
        (i∈P ∧ j∈D) ∨ (i∈D ∧ j∈P) then a else 1)
    (i j : Fin n) :
    let b := 1-a
    let d := ch D
    let h (i : Fin n) := 1-b*d i
    let u (i : Fin n) := ch K i-d i
    let v (i : Fin n) := ch L i-d i
    A i j=h i*h j-b*(u i*u j+v i*v j)+(1-a^2)*d i*d j := by
  dsimp only
  rw [hentry]
  rcases types i with hi|hi|hi <;> rcases types j with hj|hj|hj <;>
    by_cases di : i∈D <;> by_cases dj : j∈D <;>
    simp_all only [ch,ite_true,ite_false,and_true,and_false,
      or_true,or_false] <;> ring
/-- The outer-product decomposition bounds the part `z` of the trace remaining
    after subtracting the extreme eigenvalues. The entry count gives the squared
    Frobenius norm, and the two bounds yield a strict comparison with a candidate
    or with `middle_benchmark`, according to the trace and whether `D = L`. -/
theorem residual_matrix {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm) (hbig : 0<spread A)
    (P K L D : Finset (Fin n))
    (types : ∀ i, (i∈P ∧ i∉K ∧ i∉L ∧ i∉D) ∨
      (i∉P ∧ i∈K ∧ i∉L) ∨ (i∉P ∧ i∉K ∧ i∈L))
    (hsub : L⊆D) (hnL : 0<L.card) (hnP : 0<P.card)
    (hentry : ∀ i j, A i j=if (i∈K ∧ j∈K) ∨ (i∈L ∧ j∈L) ∨ (i∈P ∧ j∈D) ∨ (i∈D ∧ j∈P) then a else 1)
    (halt : D ≠ L → 1-a ≤ 15/8)
    (hmid : (1+(1-a)^2/4)*(n:ℝ)^2-1 ≤ (spread A)^2) :
    (spread A)^2<candSq n K.card a ∨ (spread A)^2<candSq n (K.card+L.card) a := by
  classical
  let b := 1-a
  let r := 1-a^2
  let d := ch D
  let h (i : Fin n) := 1-b*d i
  let u (i : Fin n) := ch K i-d i
  let v (i : Fin n) := ch L i-d i
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => h i*h j-b*(u i*u j+v i*v j)
  have enc (i j : Fin n) : A i j=B i j+r*d i*d j :=
    residual_entry_decomposition P K L D types hentry i j
  have R0 : 0 ≤ r := by
    dsimp [r];nlinarith only [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  have b0 : 0 ≤ b := by dsimp [b];linarith
  have HB : B.IsHermitian := by ext i j;change B j i=B i j;dsimp [B];ring
  have bil (Z : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
      quadratic Z x=∑ i, ∑ j,x i*(Z i j*x j) := by simp [quadratic,dotProduct,Matrix.mulVec,Finset.mul_sum]
  have outer (w x : Fin n → ℝ) : (w ⬝ᵥ x)^2=∑ i, ∑ j,x i*(w i*w j*x j) := by
    exact (outer_form w x).symm.trans (bil (fun i j => w i*w j) x)
  have formB (x : Fin n → ℝ) : quadratic B x=(h ⬝ᵥ x)^2-b*((u ⬝ᵥ x)^2+(v ⬝ᵥ x)^2) := by
    rw [bil B x,outer h x,outer u x,outer v x]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _
    try simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro j _;dsimp [B];ring
  have formA (x : Fin n → ℝ) : quadratic A x=quadratic B x+r*(d ⬝ᵥ x)^2 := by
    rw [bil A x,bil B x,outer d x]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;rw [enc];ring
  have side : SideForm B 1 0 := by
    refine ⟨h,fun x hx => ?_⟩
    rw [formB,hx];nlinarith only [mul_nonneg b0 (add_nonneg (sq_nonneg (u ⬝ᵥ x)) (sq_nonneg (v ⬝ᵥ x)))]
  have mono (x) : quadratic B x ≤ quadratic A x := by rw [formA];nlinarith only [mul_nonneg R0 (sq_nonneg (d ⬝ᵥ x))]
  let z := A.trace-sSup (spectrum ℝ A)-sInf (spectrum ℝ A)
  have count (X : Finset (Fin n)) : ∑ i,ch X i=(X.card:ℝ) := by dsimp only [ch];rw [← Finset.sum_filter];simp
  have tr : A.trace-B.trace=r*D.card := by
    simp only [Matrix.trace,Matrix.diag,← Finset.sum_sub_distrib,← count D,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [enc];by_cases di : i∈D <;> simp [ch,d,di]
  have hz : z ≤ r*D.card := (trace_update hn ha HB side mono).trans_eq tr
  have diag (i) : A i i=ch P i+a*(ch K i+ch L i) := by
    rw [hentry]
    clear * - types i
    rcases types i with h|h|h <;> simp_all [ch]
  have tEq : A.trace=(P.card:ℝ)+a*(K.card+L.card) := by
    simp only [Matrix.trace,Matrix.diag,diag,Finset.sum_add_distrib,← Finset.mul_sum,count]
  have tot (i) : (1:ℝ)=ch P i+ch K i+ch L i := by
    rcases types i with ⟨ip,ik,il,_⟩ | ⟨ip,ik,il⟩ | ⟨ip,ik,il⟩ <;> simp [ch,ip,ik,il]
  have NN := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => tot i)
  simp only [Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at NN
  have energy (i j) : (A i j)^2=1-r*(ch K i*ch K j+ch L i*ch L j+ch P i*ch D j+ch D i*ch P j) := by
    -- The entry square depends only on the membership pattern.
    rw [hentry]
    clear * - types r i j
    rcases types i with hi|hi|hi <;> rcases types j with hj|hj|hj <;>
      by_cases di : i∈D <;> by_cases dj : j∈D <;> simp_all [r,ch]
  have F := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun j _ => energy i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,count,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at F
  let N : ℝ := K.card+P.card+L.card
  have nEq : (n:ℝ)=N := by dsimp [N];linarith only [NN]
  have F' : (∑ i, ∑ j,(A i j)^2)=N^2-(1-a^2)*((K.card:ℝ)^2+L.card^2+2*P.card*D.card) := by
    rw [F,nEq];dsimp [r];ring
  have hh := spread_energy (by omega : 0<n) ha hbig
  have HS : (spread A)^2 ≤ 2*(∑ i, ∑ j,(A i j)^2)-((P.card:ℝ)+a*(K.card+L.card)-z)^2 := by
    rw [← tEq];dsimp [z];convert hh using 1; ring
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast hnP
  have hll : 0 < (L.card:ℝ) := by exact_mod_cast hnL
  unfold candSq
  rw [nEq,Nat.cast_add]
  by_cases ht : 0<A.trace
  · exact residual_compare hl hu (Nat.cast_nonneg (α := ℝ) K.card) hp hll
      (show (L.card:ℝ) ≤ D.card by exact_mod_cast Finset.card_le_card hsub) hz (tEq ▸ ht) F' HS
  have ht' := le_of_not_gt ht
  by_cases eq : D=L
  · have vv (x : Fin n → ℝ) : v ⬝ᵥ x = 0 := by simp [v,d,eq,dotProduct]
    have neg : SideForm A (-1) 0 := by
      refine ⟨u, fun x hx => ?_⟩
      rw [formA,formB,hx,vv]
      nlinarith only [sq_nonneg (h ⬝ᵥ x),mul_nonneg R0 (sq_nonneg (d ⬝ᵥ x))]
    have zl : 0 ≤ z := trace_one_negative_left hn ha neg
    apply compare_nonpositive_trace hl (by linarith) hp hll zl (tEq ▸ ht')
    rw [F',eq] at HS
    exact HS
  · have proper : L ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm eq⟩
    have more : (L.card:ℝ)+1 ≤ D.card := by exact_mod_cast Finset.card_lt_card proper
    have t : b*P.card ≤ (b-1)*n := by
      dsimp [b]
      rw [nEq]
      dsimp [N]
      nlinarith only [tEq,ht']
    have slack : 2*P.card+1 ≤ n := by
      by_contra! bad
      have nd : (n:ℝ) ≤ 2*P.card := by exact_mod_cast (show n ≤ 2*P.card by omega)
      have bl : 1 ≤ b := by dsimp [b]; linarith
      have bu : b < 2 := by dsimp [b]; linarith
      nlinarith only [t,mul_le_mul_of_nonneg_left nd (sub_nonneg.mpr bl),
        mul_lt_mul_of_pos_right bu hp]
    have gap := mixed_energy_gap (b := b) (n := n) (p := P.card) (k := K.card)
      (by dsimp [b]; linarith) (halt eq) (by exact_mod_cast hn) (by exact_mod_cast hnP)
      nEq more (by exact_mod_cast slack) t
    rw [show b*(2-b)=1-a^2 by dsimp [b];ring,nEq] at gap
    rw [nEq] at hmid
    dsimp only [b] at gap
    nlinarith only [gap,hmid,HS,F',sq_nonneg ((P.card:ℝ)+a*(K.card+L.card)-z)]
end
end IntervalSpread
end

-- module SignedClasses
section
namespace IntervalSpread
open SP08 Matrix NLA.Statements.SP08
noncomputable section
/-- `signed_classes` uses the maximizer frame to show that the diagonal-one
    indices form an all-ones block. The remaining indices split by the sign of `g`.
    Entries within either sign class are `a`, and entries between the classes are `1`. -/
theorem signed_classes {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (pub : PublishedInputs) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    (∀ i j, A i i=1 → A j j=1 → A i j=1) ∧
    ∃ g : Fin n → ℝ, ∀ i j, A i i=a → A j j=a →
      (g i≠0 ∧ (A i j=a ↔ 0<g i*g j) ∧ (A i j=1 ↔ g i*g j<0)) := by
  obtain ⟨f,g,hf,hg,one,low,flip⟩ := maximizer_frame hn hl hu pub ha hm
  let F := ∑ i, f i
  let G := ∑ i, g i
  have total := Finset.sum_le_sum fun i (_ : i∈(Finset.univ : Finset (Fin n))) => flip i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,← normSq_eq,← normSq_eq,hf,hg] at total
  have scale : |G| ≤ |F| := by
    apply abs_le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs];dsimp [F,G];nlinarith only [total]
  have pos (i) (hi : A i i=1) : |g i| < |f i| := by
    have hh := (one i i).mp hi
    nlinarith only [sq_abs (g i),sq_abs (f i),hh,abs_nonneg (f i),abs_nonneg (g i)]
  have neg (i) (hi : A i i=a) : |f i| < |g i| := by
    have hh := (low i i).mp hi
    nlinarith only [sq_abs (g i),sq_abs (f i),hh,abs_nonneg (f i),abs_nonneg (g i)]
  have orient (i) (hi : A i i=1) : 0<f i*F := by
    have H : 0<f i*F-g i*G := by
      have hh := (one i i).mp hi
      dsimp [F,G];nlinarith only [flip i,hh]
    have hh := mul_le_mul (pos i hi).le scale (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul,← abs_mul] at hh
    by_contra! he
    rw [abs_of_nonpos he] at hh
    linarith only [H,hh,neg_le_abs (g i*G)]
  constructor
  · intro i j hi hj
    apply (one i j).mpr
    have fg : 0<f i*f j := by
      apply pos_of_mul_pos_left (b := F^2) _ (sq_nonneg _)
      nlinarith only [mul_pos (orient i hi) (orient j hj)]
    have delta := mul_lt_mul_of_nonneg (pos i hi) (pos j hj) (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul,← abs_mul,abs_of_pos fg] at delta
    linarith only [delta,le_abs_self (g i*g j)]
  · refine ⟨g,?_⟩
    intro i j hi hj
    have gi := neg i hi
    have gj := neg j hj
    have gi' : g i≠0 := abs_pos.mp ((abs_nonneg _).trans_lt gi)
    have gj' : g j≠0 := abs_pos.mp ((abs_nonneg _).trans_lt gj)
    have H := mul_lt_mul_of_nonneg gi gj (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul,← abs_mul] at H
    refine ⟨gi',?_,?_⟩
    all_goals
      first | rw [low] | rw [one]
      rcases lt_or_gt_of_ne (mul_ne_zero gi' gj') with h|h
      · rw [abs_of_neg h] at H
        constructor <;> intro he <;> linarith only [H,h,he,neg_le_abs (f i*f j)]
      · rw [abs_of_pos h] at H
        constructor <;> intro he <;> linarith only [H,h,he,le_abs_self (f i*f j)]
end
end IntervalSpread
end

-- module BandResidualStructure
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section
/-- The all-ones connections from `P` to `G` and the all-`a` entries on `G × G`
    put `G` in a single sign class. `residual_matrix` excludes the other
    class, and any remaining `a` connection to `P` would give a constant `a` row. -/
theorem residual_structure {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm) (hend : ∀ i j, A i j=a ∨ A i j=1)
    (hs : 0<spread A)
    (bench : ∀ k ≤ n, candSq n k a ≤ (spread A)^2)
    (hrow : ∀ i, (∀ j, A i j=a) → False) (P G : Finset (Fin n))
    (hP : ∀ i, i∈P ↔ A i i=1) (p0 : P.Nonempty) (p1 : ∃ i, i∉P)
    (hG : ∀ i, i∈G ↔ i∉P ∧ ∀ j∈P, A j i=1)
    (hD : ∀ i∈P, ∀ j, j∉P → j∉G → A i j=a)
    (pp : ∀ i∈P, ∀ j∈P, A i j=1)
    (gg : ∀ i∈G, ∀ j∈G, A i j=a)
    (hmid : (1+(1-a)^2/4)*(n:ℝ)^2-1 ≤ (spread A)^2)
    (alt : 1-a ≤ 15/8 ∨
      ∀ i, i∉P → i∉G → ∀ j, j∉P → j∉G → A i j=a)
    (g : Fin n → ℝ) (sign : ∀ i j, A i i=a → A j j=a →
      g i≠0 ∧ (A i j=a ↔ 0<g i*g j) ∧ (A i j=1 ↔ g i*g j<0)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ i, i∉S) ∧
      ∀ i j, A i j=if i∈S ∧ j∈S then a else 1 := by
  classical
  have dd (i) (hi : i∉P) : A i i=a := (hend i i).resolve_right (fun h => hi ((hP i).mpr h))
  have pick : ∃ r, r∉P ∧ (G.Nonempty → r∈G) := by
    by_cases hh : G.Nonempty
    · obtain ⟨r,hr⟩ := hh;exact ⟨r,((hG r).mp hr).1,fun _ => hr⟩
    · obtain ⟨r,hr⟩ := p1;exact ⟨r,hr,fun he => (hh he).elim⟩
  obtain ⟨r,hr,hrG⟩ := pick
  let K := Finset.univ.filter (fun i => i∉P ∧ 0<g r*g i)
  let L := Finset.univ.filter (fun i => i∉P ∧ g r*g i<0)
  let D := Finset.univ.filter (fun i => i∉P ∧ i∉G)
  have km (i) : i∈K ↔ i∉P ∧ 0<g r*g i := by simp [K]
  have lm (i) : i∈L ↔ i∉P ∧ g r*g i<0 := by simp [L]
  have dm (i) : i∈D ↔ i∉P ∧ i∉G := by simp [D]
  have zz (i) (hi : i∉P) : g i≠0 := (sign i i (dd i hi) (dd i hi)).1
  have types (i) : (i∈P ∧ i∉K ∧ i∉L ∧ i∉D) ∨ (i∉P ∧ i∈K ∧ i∉L) ∨ (i∉P ∧ i∉K ∧ i∈L) := by
    by_cases h : i∈P
    · simp [km,lm,dm,h]
    · rcases lt_or_gt_of_ne (mul_ne_zero (zz r hr) (zz i h)) with hi|hi <;> simp [km,lm,h,hi,not_lt_of_gt hi]
  have sub : L⊆D := by
    intro i hi;obtain ⟨np,neg⟩ := (lm i).mp hi
    refine (dm i).mpr ⟨np,?_⟩;intro hg
    have HH := (sign r i (dd r hr) (dd i np)).2.1.mp (gg r (hrG ⟨i,hg⟩) i hg)
    exact (not_lt_of_ge HH.le) neg
  have sym (i j) : A j i=A i j := congrFun (congrFun ha i) j
  let pat (i j : Fin n) := (i∈K ∧ j∈K) ∨ (i∈L ∧ j∈L) ∨ (i∈P ∧ j∈D) ∨ (i∈D ∧ j∈P)
  have symP (i j) : pat i j ↔ pat j i := by
    simp only [pat, and_comm, or_comm, or_left_comm, or_assoc]
  have pm (i) (hi : i∈P) (j) : A i j=if pat i j then a else 1 := by
    obtain ⟨ik,il,id⟩ : i∉K ∧ i∉L ∧ i∉D := by simp [km,lm,dm,hi]
    simp only [pat,ik,il,id,hi,false_and,true_and,false_or,or_false]
    by_cases jd : j∈D
    · exact (ite_eq_left jd).symm ▸ hD i hi j ((dm j).mp jd).1 ((dm j).mp jd).2
    · rw [ite_eq_right jd]
      by_cases jp : j∈P
      · exact pp i hi j jp
      · have jg : j∈G := by by_contra ng;exact jd ((dm j).mpr ⟨jp,ng⟩)
        exact ((hG j).mp jg).2 i hi
  have entry (i j) : A i j=if pat i j then a else 1 := by
    by_cases ip : i∈P
    · exact pm i ip j
    by_cases jp : j∈P
    · rw [sym j i,pm j jp i];by_cases H : pat i j
      · rw [ite_eq_left H,ite_eq_left ((symP i j).mp H)]
      · rw [ite_eq_right H,ite_eq_right (fun hh => H ((symP i j).mpr hh))]
    have H := sign i j (dd i ip) (dd j jp)
    have yz : (g r*g i)*(g r*g j)=(g r)^2*(g i*g j) := by ring
    have posr := sq_pos_of_ne_zero (zz r hr)
    rcases lt_or_gt_of_ne (mul_ne_zero (zz r hr) (zz i ip)) with hi|hi <;>
      rcases lt_or_gt_of_ne (mul_ne_zero (zz r hr) (zz j jp)) with hj|hj <;>
      simp only [pat,km,lm,ip,jp,hi,hj,not_lt_of_gt hi,not_lt_of_gt hj,false_and,and_false,
        and_true,or_false,or_true,ite_true,ite_false,not_false_eq_true]
    · apply H.2.1.mpr;apply pos_of_mul_pos_right (a := (g r)^2) _ posr.le
      rw [← yz];exact mul_pos_of_neg_of_neg hi hj
    · apply H.2.2.mpr;apply neg_of_mul_neg_right (a := (g r)^2) _ posr.le
      rw [← yz];exact mul_neg_of_neg_of_pos hi hj
    · apply H.2.2.mpr;apply neg_of_mul_neg_right (a := (g r)^2) _ posr.le
      rw [← yz];exact mul_neg_of_pos_of_neg hi hj
    · apply H.2.1.mpr;apply pos_of_mul_pos_right (a := (g r)^2) _ posr.le
      rw [← yz];exact mul_pos hi hj
  have empty : L=∅ := by
    by_contra hL
    have halt : D ≠ L → 1-a ≤ 15/8 := by
      intro ne
      rcases alt with h|h
      · exact h
      · exfalso
        apply ne
        apply Finset.Subset.antisymm _ sub
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hL
        intro i hi
        have di := (dm i).mp hi
        have dj := (dm j).mp (sub hj)
        have hij := h i di.1 di.2 j dj.1 dj.2
        rw [entry] at hij
        by_contra il
        have kj := ((types j).resolve_left (fun he => dj.1 he.1)).resolve_left (fun he => he.2.2 hj)
        simp [pat,il,kj.2.1,di.1,dj.1] at hij
        linarith only [hu,hij]
    have H := residual_matrix hn hl hu ha hs P K L D types sub (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL))
      (Finset.card_pos.mpr p0) entry halt hmid
    have KL : Disjoint K L := Finset.disjoint_left.mpr (fun i hk hl' => (not_lt_of_gt ((km i).mp hk).2) ((lm i).mp hl').2)
    have num (X : Finset (Fin n)) : X.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ X)
    rcases H with h|h
    · exact (not_lt_of_ge (bench K.card (num K))) h
    · exact (not_lt_of_ge (bench _ (by rw [← Finset.card_union_of_disjoint KL];exact num _))) h
  have outside (i) (hi : i∉P) : i∈K := by
    rcases types i with h|h|h
    · exact (hi h.1).elim
    · exact h.2.1
    · have ff := h.2.2;rw [empty] at ff;simp at ff
  have nn (i j) (hi : i∉P) (hj : j∉P) : A i j=a := by rw [entry,ite_eq_left (Or.inl ⟨outside i hi,outside j hj⟩)]
  have allG (i) (hi : i∉P) : i∈G := by
    by_contra ng;apply hrow i;intro j;by_cases jp : j∈P
    · rw [sym j i];exact hD j jp i hi ng
    · exact nn i j hi jp
  obtain ⟨k,hk⟩ := p0;obtain ⟨s,hs⟩ := p1
  refine ⟨Finset.univ\P,⟨s,by simpa using hs⟩,⟨k,by simpa using hk⟩,?_⟩
  intro i j
  by_cases hi : i∈P <;> by_cases hj : j∈P <;>
    simp only [Finset.mem_sdiff,Finset.mem_univ,hi,hj,not_true_eq_false,not_false_eq_true,
      and_false,and_true,ite_false,ite_true]
  · exact pp i hi j hj
  · exact ((hG j).mp (allG j hj)).2 i hi
  · rw [sym j i];exact ((hG i).mp (allG i hi)).2 j hj
  · exact nn i j hi hj
end
end IntervalSpread
end

-- module BandPatterns
section
namespace IntervalSpread
open SP08 Matrix
noncomputable section
theorem refined_neighborhood {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm)
    {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (hend : ∀ i j, A i j=a ∨ A i j=1) (S : Finset (Fin n)) {p : ℕ} (hS : p ≤ max S.card 2)
    {B : ℝ} (hpos : SideForm A 1 B) (B0 : 0<B) (B1 : B<1)
    (slope : 0 < (1-a)^2+B*(a-B)-B)
    (margin : 0<B*(a-B)*((p:ℝ)-B)+(1-a)^2*(p-1)-B*(p-1+a^2))
    (clique : ∀ i∈S, ∀ j∈S, A i j=1) (k : Fin n) (hk : k∉S) (hkk : A k k=a) :
    (∀ i∈S, A i k=1) ∨ (∀ i∈S, A i k=a) := by
  classical
  let U := S.filter (fun i => A i k=1)
  let V := S\U
  have uu (i) (hi : i∈U) : i∈S ∧ A i k=1 := Finset.mem_filter.mp hi
  have vv (i) (hi : i∈V) : i∈S ∧ A i k=a := by
    have H := Finset.mem_sdiff.mp hi
    exact ⟨H.1,(hend i k).resolve_right (fun h => H.2 (Finset.mem_filter.mpr ⟨H.1,h⟩))⟩
  have dis : Disjoint U V := Finset.disjoint_left.mpr (fun i hi hv => (Finset.mem_sdiff.mp hv).2 hi)
  have du : Disjoint U {k} := by simpa using fun h => hk (uu k h).1
  have dv : Disjoint V {k} := by simpa using fun h => hk (vv k h).1
  have cc : V.card+U.card=S.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_contra! bad
  obtain ⟨i,hi,hik⟩ := bad.1
  obtain ⟨j,hj,hjk⟩ := bad.2
  have vb : 1 ≤ V.card := Finset.card_pos.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun h => hik (uu i h).2⟩⟩
  have ub : 1 ≤ U.card := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,(hend j k).resolve_left hjk⟩⟩
  have urow (i) (hi : i∈U) : ∀ j∈({k} : Finset _), A i j=1 := by simpa using (uu i hi).2
  have vrow (i) (hi : i∈V) : ∀ j∈({k} : Finset _), A i j=a := by simpa using (vv i hi).2
  have kk : ∀ i∈({k} : Finset _), ∀ j∈({k} : Finset _), A i j=a := by simpa using hkk
  have sP : (p:ℝ) ≤ (U.card:ℝ)+V.card := by exact_mod_cast (show p ≤ U.card+V.card by omega)
  have uc : (1:ℝ) ≤ U.card := by exact_mod_cast ub
  have vc : (1:ℝ) ≤ V.card := by exact_mod_cast vb
  have va : 0 ≤ 1-a^2 := by nlinarith only [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  have det : 0 < B*(a-B)*((U.card:ℝ)+V.card-B)+(1-a)^2*U.card*V.card-B*(U.card+a^2*V.card) := by
    nlinarith only [margin,mul_nonneg slope.le (sub_nonneg.mpr sP),
      mul_nonneg (sq_nonneg (1-a)) (mul_nonneg (sub_nonneg.mpr uc) (sub_nonneg.mpr vc)),
      mul_nonneg B0.le (mul_nonneg va (sub_nonneg.mpr vc))]
  exact group_rule ha (by linarith) hpos U V {k} (mixed_det_pattern ub vb B0 B1 det)
    ub vb (by decide) le_rfl le_rfl (by simp) dis du dv
    (fun i hi j hj => clique i (uu i hi).1 j (uu j hj).1)
    (fun i hi j hj => clique i (uu i hi).1 j (vv j hj).1) urow
    (fun i hi j hj => clique i (vv i hi).1 j (vv j hj).1) vrow kk

theorem pair_bad_short {a β : ℝ} (hβ : β < 1-a)
    (room : 3*β < 6*(1-a)-9) :
    Forbids !![1,a,a;a,a,1;a,1,a] ![1,1,1] (-1) β := by
  refine ⟨!![0,1;1,1;-1,1],?_⟩
  intro x y hn
  have x0 : 0 < 2*(1-a-β) := by linarith
  have y0 := sub_pos.mpr room
  have pos : 0 < 2*(1-a-β)*x^2+(6*(1-a)-9-3*β)*y^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos x0 (sq_pos_of_ne_zero h)) (mul_nonneg y0.le (sq_nonneg y))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg x0.le (sq_nonneg x)) (mul_pos y0 (sq_pos_of_ne_zero h))
  norm_num [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three]
  nlinarith only [pos]

/-- Multiply the slope and margin inequalities by `b²` to obtain the
    `refined_neighborhood` hypotheses at the bound `b*t`. -/
theorem mixed_margins {b t p : ℝ} (hb : 1 ≤ b)
    (slope : 0 < 1-t-t^2) (room : t^2*(1-t) < (p-1-(b-1)*t)*(1-t-t^2)) :
    0 < b^2+(b*t)*(1-b-b*t)-b*t ∧
    0 < (b*t)*(1-b-b*t)*(p-b*t)+b^2*(p-1)-(b*t)*(p-1+(1-b)^2) := by
  have b2 : 0 < b^2 := sq_pos_of_pos (by linarith)
  have pos : 0 < (p-1-(b-1)*t)*(1-t-t^2)-t^2*(1-t) := by
    linarith only [room]
  constructor
  · convert mul_pos b2 slope using 1; ring
  · convert mul_pos b2 pos using 1; ring

end
end IntervalSpread
end

-- module FourEnergy
section
namespace IntervalSpread

/-- With only one diagonal one at order four, the five forced exceptional
entries leave too little Frobenius energy to reach the candidate spread. -/
theorem four_energy_gap {b M u α c S : ℝ} (hb : 1 ≤ b) (hB : b < 2)
    (hm : (4-b)*M=1) (hu : u*α < 3/2)
    (hc : (1-b*M)*4-b*u*α ≤ c)
    (hone : 16+8*b-b*(4-b) ≤ S)
    (htwo : 16+16*b-4*b*(4-b) ≤ S) :
    2*(16-(1-(1-b)^2)*5) < S+c^2 := by
  have b0 : 0 < b := by linarith
  by_cases h : b ≤ 4/3
  · have hm' : M ≤ 3/8 := by
      by_contra! hh
      have H := mul_lt_mul_of_pos_left hh (show 0 < 4-b by linarith)
      rw [hm] at H
      linarith only [h,H]
    have cp : 4-3*b < c := by
      nlinarith only [hc, mul_pos b0 (sub_pos.mpr hu),
        mul_nonneg b0.le (sub_nonneg.mpr hm')]
    have hs : (4-3*b)^2 < c^2 := by
      nlinarith only [mul_pos (sub_pos.mpr cp)
        (show 0 < c+(4-3*b) by linarith)]
    nlinarith only [hone, hs, show
      16+8*b-b*(4-b)+(4-3*b)^2=2*(16-(1-(1-b)^2)*5) by ring]
  · have gap : 0 < 2*(3*b-4)*(2-b) := by
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    nlinarith only [htwo, sq_nonneg c, gap, show
      16+16*b-4*b*(4-b)-2*(16-(1-(1-b)^2)*5)=2*(3*b-4)*(2-b) by ring]

end IntervalSpread
end

-- module BandBounds
section
namespace IntervalSpread
noncomputable section
/-- The trace estimate gives the row’s lower bound `w.p` on the number of
    diagonal ones. At orders four and seven, the squared Frobenius bound and
    the lower bound on the sum of the extreme eigenvalues handle the exceptional counts. -/
theorem unified_counts {w : UnifiedRow} (V : w.Valid)
    {n p : ℕ} {b M T : ℝ} (W : w.At n b) (hm : (4-b)*M=1) (hb2 : b < 2)
    (hp0 : 0 < p) (hT : T=(1-b)*n+b*p) (ht : |T-(1-b*M)*n| ≤ b*w.u*(Real.sqrt ((n:ℝ)-2)+w.α))
    {S C : ℝ} (hcent : (1-b*M)*n-b*w.u*w.α ≤ C)
    (hseven : n=7 → 49+12*b+4*b^2 ≤ S)
    (hbench : n=4 → 16+8*b-b*(4-b) ≤ S ∧ 16+16*b-4*b*(4-b) ≤ S)
    (hen : ((n=4 ∧ w.p=2 ∧ w.E=5) ∨ (n=7 ∧ w.p=3 ∧ w.E=13)) →
      p<w.p → S ≤ 2*((n:ℝ)^2-(1-(1-b)^2)*w.E)-C^2) :
    w.p ≤ p := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (w.N:ℝ) ≤ n := by exact_mod_cast W.order
  have hn8 : (2:ℝ) ≤ n := by exact_mod_cast V.order.trans W.order
  have b0 : 0 < b := by linarith [V.lo,W.lower]
  have b1 := V.lo.trans W.lower
  have b2 := W.upper.trans V.hi
  have mEq : M=1/(4-b) := (eq_div_iff (by linarith : 4-b≠0)).mpr (by linarith only [hm])
  have mU : M ≤ 1/(4-w.H) := by
    rw [mEq]; apply one_div_le_one_div_of_le <;> linarith [V.hi,W.upper]
  let s := Real.sqrt ((n:ℝ)-2)
  have err : |(p:ℝ)-(1-M)*n| ≤ w.u*(s+w.α) := by
    apply (mul_le_mul_iff_of_pos_left b0).mp
    rw [← abs_of_pos b0, ← abs_mul, abs_of_pos b0]
    have eq : b*((p:ℝ)-(1-M)*n)=T-(1-b*M)*n := by rw [hT]; ring
    rw [eq,← mul_assoc b w.u]
    exact ht
  by_contra! hp
  rcases V.count with one | ⟨sc,mc⟩ | ⟨four,size,hαu⟩ | ⟨seven,size,hH,hu⟩
  · omega
  · have hcast : (p:ℝ)+1 ≤ w.p := by exact_mod_cast (show p+1 ≤ w.p by omega)
    have c : 1/(4-w.H) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [V.hi])
    have low : w.gap+((n:ℝ)-w.N)/2 ≤ w.u*s := by
      dsimp [UnifiedRow.gap]
      nlinarith only [mul_le_mul_of_nonneg_right mU n0,(abs_le.mp err).1,hcast,
        mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hn)]
    have x0 := (sq_nonneg _).trans sc
    have upper := pow_le_pow_left₀ (by linarith : 0 ≤ w.gap+((n:ℝ)-w.N)/2) low 2
    rw [mul_pow,show s^2=(n:ℝ)-2 from Real.sq_sqrt (by linarith)] at upper
    nlinarith only [upper,mc,mul_le_mul_of_nonneg_right sc (sub_nonneg.mpr hn),
      sq_nonneg ((n:ℝ)-w.N)]
  · have en : n=4 := (W.exactN (by omega)).trans four
    obtain ⟨h₁,h₂⟩ := hbench en
    have bound := hen (Or.inl ⟨en,size,by simp [UnifiedRow.E,four]⟩) hp
    rw [en, show w.E=5 by simp [UnifiedRow.E,four]] at bound
    push_cast at bound
    have center : (1-b*M)*4-b*w.u*w.α ≤ C := by simpa [en] using hcent
    have gap := four_energy_gap b1 hb2 hm hαu center h₁ h₂
    nlinarith only [bound,gap]
  have en := (W.exactN (by omega)).trans seven
  have up := hen (Or.inr ⟨en,size,by simp [UnifiedRow.E,seven]⟩) hp
  rw [en,show w.E=13 by simp [UnifiedRow.E,seven]] at up
  have gap := hseven en
  have bu := W.upper.trans hH
  have bound : M ≤ 3/8 := by
    rw [mEq]; apply (div_le_iff₀ (by linarith : 0 < 4-b)).mpr; linarith
  rw [en] at hcent
  push_cast at hcent up
  have low : 7-23/6*b ≤ C := by
    nlinarith only [hcent,b0,mul_le_mul_of_nonneg_left bound b0.le,mul_le_mul_of_nonneg_left hu b0.le]
  nlinarith only [up,gap,pow_le_pow_left₀ (by linarith : 0 ≤ 7-23/6*b) low 2,
    mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr bu),b1,bu]

end
end IntervalSpread
end

-- module BandWindow
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section
/-- Counting the diagonal ones determines the trace of an endpoint matrix. -/
theorem endpoint_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hb : b=1-a) (P : Finset (Fin n)) (one : ∀ i∈P, A i i=1)
    (low : ∀ i∉P, A i i=a) : A.trace=(1-b)*n+b*P.card := by
  classical
  have entry (i : Fin n) : A i i=a+b*(if i∈P then (1:ℝ) else 0) := by
    by_cases ip : i∈P
    · rw [one i ip,ite_eq_left ip]; linarith
    · rw [low i ip,ite_eq_right ip]; ring
  have tr : A.trace=a*n+b*P.card := by
    simp only [Matrix.trace,Matrix.diag,entry,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
    simp
    ring
  rw [tr,hb]
  ring
/-- In an applicable window, the trace bounds give the required size of the diagonal-one block.
    The `SideForm` bounds force each outside index to meet this block uniformly and
    reduce the remaining entries to the cases handled by `residual_structure`. -/
theorem unified_window_structure {n : ℕ} {a b M : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    (hb : b=1-a) (hm : (4-b)*M=1)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm) (hend : ∀ i j, A i j=a ∨ A i j=1)
    {w : UnifiedRow} (V : w.Valid) (W : w.At n b)
    (miss : ∃ i, A i i=a)
    (hbig : (n:ℝ)<spread A) (hmid : (1+(1-a)^2/4)*(n:ℝ)^2-1 ≤ (spread A)^2)
    (hcent : (1-b*M)*n-b*w.u*w.α ≤ sSup (spectrum ℝ A)+sInf (spectrum ℝ A))
    (one : ∃ i, A i i=1)
    (htrace : |A.trace-(1-b*M)*(n:ℝ)| ≤ b*w.u*(Real.sqrt ((n:ℝ)-2)+w.α))
    (hpos : SideForm A 1 (w.t*b))
    (bench : ∀ k ≤ n, candSq n k a ≤ (spread A)^2) (hspr : 0<spread A)
    (hneg : SideForm A (-1) (w.u*b))
    (clique : ∀ i j, A i i=1 → A j j=1 → A i j=1)
    (g : Fin n → ℝ) (sign : ∀ i j, A i i=a → A j j=a →
      g i≠0 ∧ (A i j=a ↔ 0<g i*g j) ∧ (A i j=1 ↔ g i*g j<0))
    (hrow : ∀ i, (∀ j, A i j=a) → False) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ i, i∉S) ∧
      ∀ i j, A i j=if i∈S ∧ j∈S then a else 1 := by
  classical
  let P := Finset.univ.filter (fun i => A i i=1)
  let G := Finset.univ.filter (fun i => i∉P ∧ ∀ j∈P,A j i=1)
  have hP (i) : i∈P ↔ A i i=1 := by simp [P]
  have hG (i) : i∈G ↔ i∉P ∧ ∀ j∈P,A j i=1 := by simp [G]
  have dd (i) (hi : i∉P) : A i i=a := (hend i i).resolve_right (fun h => hi ((hP i).mpr h))
  have sym (i j) : A j i=A i j := congrFun (congrFun ha i) j
  have pp (i) (hi : i∈P) (j) (hj : j∈P) := clique i j ((hP i).mp hi) ((hP j).mp hj)
  have hn : 2 ≤ n := V.order.trans W.order
  have lo := V.lo
  have p0 : 0 < P.card := Finset.card_pos.mpr (by
    obtain ⟨i,hi⟩ := one
    exact ⟨i,(hP i).mpr hi⟩)
  have B1 := V.mixed_bound
  have Q1 : 0 < 1-w.t-w.t^2 := V.mixed_slope
  have Q2 := V.mixed_margin
  let t := w.t
  have t0 : 0 < t := V.t_pos
  have b0 : 0 < b := by linarith [W.lower,V.lo]
  have Bt : b*t < 1 := (mul_le_mul_of_nonneg_right W.upper t0.le).trans_lt (by simpa [t,mul_comm] using B1)
  let m := max w.p 2
  have margin : t^2*(1-t) < ((m:ℝ)-1-(b-1)*t)*(1-t-t^2) := by
    exact Q2.trans_le (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (show b-1≤w.H-1 by linarith [W.upper]) t0.le) _) Q1.le)
  obtain ⟨slope,det⟩ := mixed_margins (lo.trans W.lower) Q1 margin
  have pos : SideForm A 1 (b*t) := by rw [mul_comm b]; exact hpos
  have slope' : 0 < (1-a)^2+(b*t)*(a-b*t)-b*t := by
    rw [← hb,show a=1-b by linarith]
    exact slope
  have det' : 0 < (b*t)*(a-b*t)*((m:ℝ)-b*t)+(1-a)^2*(m-1)-(b*t)*(m-1+a^2) := by
    rw [← hb,show a=1-b by linarith]
    exact det
  have T := endpoint_trace hb P (fun i hi => (hP i).mp hi) dd
  have pcard : w.p ≤ P.card := unified_counts (S := (spread A)^2) V W hm (by linarith) p0 T htrace hcent (by
    intro h7
    have h₂ := bench 2 (by omega)
    rw [show candSq n 2 a = candSq 7 2 a from congrArg (fun order => candSq order 2 a) h7] at h₂
    norm_num [candSq] at h₂
    rw [hb]
    nlinarith only [h₂]) (by
    intro h4
    have h₁ := bench 1 (by omega)
    have h₂ := bench 2 (by omega)
    have e (j : ℕ) : candSq n j a = candSq 4 j a :=
      congrArg (fun order => candSq order j a) h4
    rw [e 1] at h₁
    rw [e 2] at h₂
    norm_num [candSq] at h₁ h₂
    rw [hb]
    constructor <;> nlinarith only [h₁,h₂]) (by
    intro cases hp
    have en := small_energy hl hu hend P dd g sign cases hp
    have es := spread_energy (by omega : 0<n) ha hspr
    rw [show 1-b=a by linarith]
    linarith only [en,es])
  have mcard : m ≤ max P.card 2 := max_le_max pcard le_rfl
  have rowD (i) (hi : i∈P) (j) (hj : j∉P) (hg : j∉G) : A i j=a := by
    rcases refined_neighborhood ha hl hu hend P mcard pos (mul_pos b0 t0) Bt slope' det' pp j hj (dd j hj) with H|H
    · exact False.elim (hg ((hG j).mpr ⟨hj,H⟩))
    · exact H i hi
  have pg (i) (hi : i∈P) (j) (hj : j∈G) : A i j=1 := ((hG j).mp hj).2 i hi
  have ng (i) (hi : i∈G) : A i i=a := dd i ((hG i).mp hi).1
  have u0 := V.u_pos.le
  have hside : SideForm A (-1) (w.u*b) := hneg
  have gg (i) (hi : i∈G) (j) (hj : j∈G) : A i j=a := by
    rcases hend i j with H|H
    · exact H
    · exfalso
      have ij : i≠j := by rintro rfl; linarith only [H,ng i hi,hu]
      have ip := ((hG i).mp hi).1
      have jp := ((hG j).mp hj).1
      have hn3 : 3 ≤ n := by
        have bound := Finset.card_le_univ (insert i (insert j P))
        simp [ij,ip,jp] at bound
        omega
      by_cases more : ∃ k, k∉P ∧ k≠i ∧ k≠j
      swap
      · have ty (s) : s∈P ∨ s=i ∨ s=j := by
          by_contra! h
          exact more ⟨s,h⟩
        have pat : ∀ s t, A s t = if (s=i ∧ t=i) ∨ (s=j ∧ t=j) then a else 1 := by
          intro s t
          by_cases st : (s=i ∧ t=i) ∨ (s=j ∧ t=j)
          · rw [ite_eq_left st]
            rcases st with ⟨e,f⟩|⟨e,f⟩
            · rw [e,f]; exact ng _ hi
            · rw [e,f]; exact ng _ hj
          rw [ite_eq_right st]
          rcases ty s with sp|si|sj <;> rcases ty t with tp|ti|tj
          · exact pp _ sp _ tp
          · rw [ti]; exact pg _ sp _ hi
          · rw [tj]; exact pg _ sp _ hj
          · rw [si]; exact (sym _ _).trans (pg _ tp _ hi)
          · exact False.elim (st (Or.inl ⟨si,ti⟩))
          · rw [si,tj]; exact H
          · rw [sj]; exact (sym _ _).trans (pg _ tp _ hj)
          · rw [sj,ti]; exact (sym _ _).trans H
          · exact False.elim (st (Or.inr ⟨sj,tj⟩))
        exact (two_exceptions hn3 hl hu ha hbig ij pat).not_ge (bench 1 (by omega))
      obtain ⟨k,kp,ki,kj⟩ := more
      have room : ¬(w.N < 28 ∧ w.N≤w.p+2) := by
        rintro ⟨ns,sm⟩
        have sz := W.exactN ns
        have bound := Finset.card_le_univ (insert k (insert i (insert j P)))
        simp [ij,ip,jp,kp,ki,kj] at bound
        omega
      have pk : (∀ t∈P, A t k=a) ∨ (∀ t∈P, A t k=1) := by
        by_cases kg : k∈G
        · exact Or.inr (fun t ht => pg t ht k kg)
        exact Or.inl (fun t ht => rowD t ht k kp kg)
      have hk := dd k kp
      have sij := (sign i j (ng i hi) (ng j hj)).2.2.mp H
      have si := sign i k (ng i hi) hk
      have sj := sign j k (ng j hj) hk
      have prod : (g i*g k)*(g j*g k)<0 := by
        nlinarith only [mul_neg_of_neg_of_pos sij (sq_pos_of_ne_zero (sign k k hk hk).1)]
      rcases mul_neg_iff.mp prod with ⟨a1,a2⟩ | ⟨a1,a2⟩
      · exact third_vertex ha hb W.lower V room hside P pcard pp ip jp kp
          ij ki.symm kj.symm ((hG i).mp hi).2 ((hG j).mp hj).2 pk (ng i hi) (ng j hj) hk
          H (si.2.1.mpr a1) (sj.2.2.mpr a2)
      · exact third_vertex ha hb W.lower V room hside P pcard pp jp ip kp
          ij.symm kj.symm ki.symm ((hG j).mp hj).2 ((hG i).mp hi).2 pk (ng j hj) (ng i hi) hk
          ((sym i j).trans H) (sj.2.1.mpr a2) (si.2.2.mpr a1)
  have p1 : ∃ i, i∉P := by
    obtain ⟨i,hi⟩ := miss
    exact ⟨i,fun h => by linarith only [hi,(hP i).mp h,hu]⟩
  have alt : 1-a ≤ 15/8 ∨ ∀ i, i∉P → i∉G → ∀ j, j∉P → j∉G → A i j=a := by
    by_cases low : b ≤ 15/8
    · exact Or.inl (hb ▸ low)
    have small := V.residual.resolve_left (fun hh => low (W.upper.trans hh))
    have bd : 3*(w.u*b) < 6*(1-a)-9 := by
      nlinarith only [mul_lt_mul_of_pos_right small b0,not_le.mp low,hb]
    have cer := pair_bad_short (by nlinarith only [mul_lt_mul_of_pos_right V.u_lt b0,hb] : w.u*b<1-a) bd
    right; intro i ip ig j jp jg
    rcases hend i j with h|h
    · exact h
    exfalso
    have ij : i≠j := by rintro rfl; linarith only [h,dd i ip,hu]
    apply group_rule ha (mul_nonneg u0 b0.le) hside P {i} {j} cer
      (by decide) (by decide) (by decide) (show 1 ≤ P.card by omega) (by simp) (by simp)
      (by simpa using ip) (by simpa using jp) (by simpa using ij) pp
    all_goals try simp only [Finset.mem_singleton,forall_eq]
    all_goals first | exact fun k hk => rowD k hk i ip ig | exact fun k hk => rowD k hk j jp jg |
      exact dd i ip | exact dd j jp | exact h
  exact residual_structure hn hl hu ha hend hspr bench hrow P G hP
    (Finset.card_pos.mp p0) p1 hG rowD pp gg hmid alt g sign

end
end IntervalSpread
end

-- module BandBlock
section
namespace IntervalSpread
open Matrix SP08 NLA.Statements.SP08
noncomputable section
/-- `single_block_unified` selects a valid window, compares the maximizer with
    a best candidate and applies `unified_box`. With the sign classes from
    `signed_classes`, `unified_window_structure` then gives a single nonempty proper
    block of `a` entries, which is reindexed to the candidate block. -/
theorem single_block_unified {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    {n : ℕ} (hn : 2 ≤ n) (pub : PublishedInputs)
    {k : ℕ} (hk : IsBestSize n k a)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ ∃ e : Equiv.Perm (Fin n),
      ∀ i j, A i j = candidate n k a (e i) (e j) := by
  classical
  let b := 1-a
  let M := 1/(3+a)
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ 2 := by dsimp [b]; linarith
  have hbpos : 0 < b := by linarith
  have hd : 0 < 3+a := by linarith
  have hMa : (3+a)*M=1 := by dsimp [M]; field_simp
  have hMb : (4-b)*M=1 := by dsimp [b]; linarith only [hMa]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hkl,hku⟩ := best_interior hl hu hn2 hk
  have hc := hmax _ (cand_mem (by linarith : a ≤ 1) n k)
  rw [candidate_value (by linarith) hkl hku] at hc
  obtain ⟨hlo,hstrict⟩ := benchmark hl hu hn2 hk hMa
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  rw [Real.sq_sqrt ((sq_nonneg _).trans hstrict.le)] at hsq
  have hbig : (n:ℝ) < spread A := by
    have hnn := (Real.sqrt_nonneg _).trans hc
    nlinarith only [hstrict,hsq,hnn,Nat.cast_nonneg (α := ℝ) n]
  have hend := pub.2 a hl hu n hn2 A ha hmax
  have both := both_diagonals hn2 hl hu pub ha hmax
  obtain ⟨S,hs,⟨j,hj⟩,hpat⟩ : ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ i, i∉S) ∧
      ∀ i j, A i j=if i∈S ∧ j∈S then a else 1 := by
    let H : Matrix (Fin n) (Fin n) ℝ := fun i j => (1-A i j)/b
    have hH : H.IsHermitian := by
      ext i j; have he := congrFun (congrFun ha.1 i) j
      change star ((1-A j i)/b) = (1-A i j)/b
      rw [star_trivial,show A j i=A i j from he]
    have hbin (i j) : H i j=0 ∨ H i j=1 := by
      rcases hend i j with h|h
      · right; simp [H,h,b,show 1-a ≠ 0 by linarith]
      · left; simp [H,h]
    have hbox : boxMatrix b H = A := by ext i j; dsimp [boxMatrix,H]; field_simp; ring
    have hdiag : ∃ i, H i i=1 := by
      obtain ⟨i,hi⟩ := both.2
      exact ⟨i,by simp [H,hi,b,show 1-a ≠ 0 by linarith]⟩
    have hzero : ∃ i, H i i=0 := by
      obtain ⟨i,hi⟩ := both.1
      exact ⟨i,by simp [H,hi]⟩
    obtain ⟨w,V,W⟩ := all_cover_simplified hn2 hb hb'
    obtain ⟨D,budget,hlow⟩ : ∃ D, TailOK w.t w.u b D ∧
        4*M*(n:ℝ)^2-b*D ≤ (spread (boxMatrix b H))^2 := by
      rw [hbox]
      rcases W.rounding with full|⟨j,hj,localBound⟩
      · refine ⟨_,full,?_⟩
        dsimp [b]; nlinarith only [hlo,hsq]
      refine ⟨_,localBound,?_⟩
      have id : candSq n j a=4*M*(n:ℝ)^2-b*(4-b)*((n:ℝ)*M-j)^2 := by
        unfold candSq;dsimp [b];linear_combination ((1-a)*M*(n:ℝ)^2-2*(1-a)*(n:ℝ)*j-(n:ℝ)^2)*hMa
      have eq : ((n:ℝ)-(4-b)*j)^2/(4-b) = (4-b)*((n:ℝ)*M-j)^2 := by
        rw [show (n:ℝ)-(4-b)*j = (4-b)*((n:ℝ)*M-j) by
          nlinarith only [congrArg (fun x : ℝ => (n:ℝ)*x) hMb]]
        have b4 : 0 < 4-b := by linarith
        field_simp
      rw [eq]
      nlinarith only [id,hk.2 j hj,hsq]
    obtain ⟨pos,neg,cent,ht⟩ := unified_box hn2 hb hb' hMb V.alpha_nonneg
      V.t_pos.le V.u_pos.le V.alpha_sq budget hH
      hbin hdiag hzero hlow (hbox ▸ perron_upper hl hu hMa hn2 pub ha)
    rw [hbox] at pos neg cent ht
    obtain ⟨clique,g,sg⟩ := signed_classes hn2 hl hu pub ha hmax
    have hmid : (1+(1-a)^2/4)*(n:ℝ)^2-1 ≤ (spread A)^2 := by
      apply (middle_benchmark hb hb' hMb).trans
      dsimp [b]
      nlinarith only [hlo,hsq]
    exact unified_window_structure hl hu (show b=1-a from rfl) hMb ha.1 hend V W both.2 hbig hmid cent both.1 ht pos (fun j hj => (hk.2 j hj).trans hsq)
      (lt_of_le_of_lt (Nat.cast_nonneg n) hbig) neg
      clique g sg (no_constant_row_from_frame hn2 hl hu pub ha hmax)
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
end IntervalSpread
end

-- module Final
section
def CitedInputs : Prop := True
def N_reached : ℕ := 2

namespace IntervalSpread
open Matrix NLA.Statements.SP08

private theorem perm_spread {n k : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, A i j = candidate n k a (e i) (e j)) :
    spread A=spread (candidate n k a) := by
  have eq : A = (Matrix.reindexAlgEquiv ℝ ℝ e.symm) (candidate n k a) := by ext i j; exact he i j
  have hs : spectrum ℝ A = spectrum ℝ (candidate n k a) := eq ▸ AlgEquiv.spectrum_eq _ _
  unfold spread; rw [hs]
/-- Compare the block supplied by `single_block_unified` with a best candidate
    to identify its size as best. Permutation invariance and `candidate_rank`
    then give the spread and rank of the maximizer. -/
theorem classify {a : ℝ} (hl : -1 < a) (hu : a ≤ 0)
    {n : ℕ} (hn : N_reached ≤ n) (pub : PublishedInputs)
    {k : ℕ} (hk : IsBestSize n k a) {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval a A)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval a B → spread B ≤ spread A) :
    spread A=Real.sqrt (candSq n k a) ∧
      (∃ j : ℕ, IsBestSize n j a ∧ ∃ e : Equiv.Perm (Fin n), ∀ u v, A u v=candidate n j a (e u) (e v)) ∧
      A.rank=2 := by
  have hn2 : 2 ≤ n := by unfold N_reached at hn; omega
  have hOne : a<1 := by linarith
  obtain ⟨j,hj,hjn,e,he⟩ := single_block_unified hl hu hn pub hk ha hmax
  obtain ⟨hkl,hku⟩ := best_interior hl hu hn2 hk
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
end IntervalSpread

open NLA.Statements.SP08 IntervalSpread in
theorem exactNegFrom_two_of_inputs : NLA.Statements.SP08.PublishedInputs → CitedInputs →
    NLA.Statements.SP08.ExactNegFrom N_reached := by
  intro pub _ a hl hu n hn k hk
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn' : N_reached ≤ n := (le_max_left _ _).trans hn
  have hOne : a<1 := by linarith
  obtain ⟨hkl,hku⟩ := best_interior hl hu hn2 hk
  refine ⟨candidate_value hOne hkl hku,?_⟩
  intro A ha
  obtain ⟨B,hB,hm⟩ := interval_attains hOne.le (by omega : 0<n)
  have hval := (classify hl hu hn' pub hk hB hm).1
  refine ⟨(hm A ha).trans_eq hval,?_,?_⟩
  · constructor
    · intro he
      exact (classify hl hu hn' pub hk ha fun C hc => (hm C hc).trans_eq (hval.trans he.symm)).2.1
    · rintro ⟨j,hj,e,he⟩
      obtain ⟨hjl,hju⟩ := best_interior hl hu hn2 hj
      have eq := le_antisymm (hk.2 j hj.1) (hj.2 k hk.1)
      exact (perm_spread e he).trans ((candidate_value hOne hjl hju).trans (congrArg Real.sqrt eq))
  · intro he
    exact (classify hl hu hn' pub hk ha fun C hc => (hm C hc).trans_eq (hval.trans he.symm)).2.2
end
