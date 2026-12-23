import IE24Planar.Collar
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric

/-- Sum of outgoing edge energies on row j and column j, counting the intersection twice. -/
def tally (x : Pt h Ω → ℝ) (j : ℤ) : ℝ :=
  ∑ p : Pt h Ω, ((if j = p.val.1 then edgeEnergy x p else 0) +
    (if j = p.val.2 then edgeEnergy x p else 0))

/-- Nonnegative coordinate charges with total at most twice the energy and a line oscillation bound. -/
def Account (h : ℝ) (Ω : Set (ℝ × ℝ)) (F : ℤ × ℤ → ℝ) (E : ℝ) (L : ℤ → ℝ) : Prop :=
  (∀ j, 0 ≤ L j) ∧ (∀ S : Finset ℤ, ∑ j ∈ S, L j ≤ 2*E) ∧
  ∀ (b : Bool) (i k j : ℤ) (d : ℝ), 0 < d → (∀ l ∈ betweenI i k, d ≤ face Ω b h l j) →
    h*d*(F (xy b i j)-F (xy b k j))^2 ≤ |i*h-k*h| * L j

/-- Row and column energy sums control oscillation on each line and cost at most twice A in total. -/
lemma tally_account (ho : SmoothDomain Ω) (hh : 0 < h) (F : ℤ × ℤ → ℝ)
    (x : Pt h Ω → ℝ) (hx : ∀ p, F p.val = x p) :
    Account h Ω F (x ⬝ᵥ (A h Ω *ᵥ x)) (tally x) := by
  have hn (p) : 0 ≤ edgeEnergy x p :=
    sum_nonneg fun q _ => mul_nonneg (forward_nonneg hh _ _) (sq_nonneg _)
  have htally (j : ℤ) (p : Pt h Ω) :
      0 ≤ (if j = p.val.1 then edgeEnergy x p else 0) +
        (if j = p.val.2 then edgeEnergy x p else 0) :=
    add_nonneg (ite_nonneg (hn _) le_rfl) (ite_nonneg (hn _) le_rfl)
  refine ⟨fun j => sum_nonneg fun p _ => htally j p,?_,?_⟩
  · intro S
    rw [A_energy,mul_sum]
    unfold tally
    rw [sum_comm]
    refine sum_le_sum fun p _ => ?_
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
    split_ifs <;> linarith [hn p]
  intro b i k j d hd hf
  let S := betweenI i k
  let f (l : ℤ) := F (xy b l j)
  have ht : (f i-f k)^2 = (∑ l ∈ S, (f (l+1)-f l))^2 := by
    rw [show S = Ico (min i k) (max i k) by rfl,telescope_int f min_le_max]
    rcases le_total i k with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]
  have hlen : h * S.card = |i*h-k*h| := by
    rw [show S = Ico (min i k) (max i k) by rfl,Int.card_Ico,← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr min_le_max)]
    rcases le_total i k with h1|h1
    · rw [min_eq_left h1,max_eq_right h1,abs_of_nonpos (sub_nonpos.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hh.le))]
      push_cast; ring
    · rw [min_eq_right h1,max_eq_left h1,abs_of_nonneg (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hh.le))]
      push_cast; ring
  have mem (l : ↥S) := face_mem ho hh (hd.trans_le (hf l l.property))
  let P (l : ↥S) : Pt h Ω := ⟨xy b l j,(mem l).1⟩
  let Q (l : ↥S) : Pt h Ω := ⟨xy b (l.val+1) j,(mem l).2⟩
  have hE : d*(∑ l ∈ S, (f (l+1)-f l)^2) ≤ tally x j := by
    rw [tally,mul_sum,← sum_attach]
    apply sum_le_sum_of_injOn P _ (subset_univ _)
    · intro l _
      have hle : edgeEnergy x (P l) ≤
          (if j = (P l).val.1 then edgeEnergy x (P l) else 0) +
          (if j = (P l).val.2 then edgeEnergy x (P l) else 0) := by
        have hor : j = (P l).val.1 ∨ j = (P l).val.2 := by
          cases b <;> simp [P,xy]
        split_ifs <;> first | linarith [hn (P l)] | tauto
      apply le_trans _ hle
      apply le_trans _ (single_le_sum
        (f := fun q => forward (P l) q * (x (P l)-x q)^2)
        (fun q _ => mul_nonneg (forward_nonneg hh _ _) (sq_nonneg _)) (mem_univ (Q l)))
      rw [← hx,← hx,face_forward (b := b) (i := l.val) (j := j) rfl rfl,sub_sq_comm]
      exact mul_le_mul_of_nonneg_right (hf l l.property) (sq_nonneg _)
    · exact fun p _ _ => htally j p
    · intro l _ m _ he
      have hh' : xy b l.val j = xy b m.val j := congrArg Subtype.val he
      apply Subtype.ext
      cases b <;> simpa [xy] using hh'
  change h*d*(f i-f k)^2 ≤ _
  rw [ht,← hlen]
  apply (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := S) (f := fun l => f (l+1)-f l))
    (show 0 ≤ h*d by positivity)).trans
  convert mul_le_mul_of_nonneg_left hE (show 0 ≤ h*S.card by positivity) using 1
  ring
variable {F : ℤ × ℤ → ℝ} {E H B : ℝ} {L : ℤ → ℝ}

/-- Both coordinate charges of a point are at most B. -/
def Affordable (L : ℤ → ℝ) (B : ℝ) (p : ℤ × ℤ) := L p.1 ≤ B ∧ L p.2 ≤ B

/-- The bound on both coordinate charges is independent of axis order. -/
lemma affordable_xy (b : Bool) (i j : ℤ) : Affordable L B (xy b i j) ↔ L i ≤ B ∧ L j ≤ B := by
  cases b <;> simp [Affordable,xy,and_comm]

/-- If 4hE ≤ HB and h < H, every radius-H interval contains a grid index of charge at most B. -/
lemma low_charge_index (hh : 0 < h) (hs : h < H) (hb : 4*h*E ≤ H*B)
    (hn : ∀ i, 0 ≤ L i) (hsum : ∀ S : Finset ℤ, ∑ i ∈ S, L i ≤ 2*E) (X : ℝ) :
    ∃ k : ℤ, |k*h-X| < H ∧ L k ≤ B := by
  let a := ⌊X/h⌋
  let n := ⌊H/2/h⌋
  have hH := hh.trans hs
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr (by positivity)
  let S := Icc a (a+n)
  obtain ⟨k,hk,hmin⟩ := exists_min_image S L ⟨a,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hsize : H/2 ≤ h*S.card := by
    rw [show S = Icc a (a+n) from rfl,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    have ht : H/2/h < (n:ℝ)+1 := Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ hh).mp ht]
  have hle : S.card * L k ≤ 2*E := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum hmin).trans (hsum S)
  refine ⟨k,?_,?_⟩
  · obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have ht : (k:ℝ) ≤ a+n := by exact_mod_cast hk2
    have ht1 := mul_le_mul_of_nonneg_right ht hh.le
    have ht2 := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ k by exact_mod_cast hk1) hh.le
    have ha : (a:ℝ)*h ≤ X := (le_div_iff₀ hh).mp (Int.floor_le _)
    have hna : (n:ℝ)*h ≤ H/2 := (le_div_iff₀ hh).mp (Int.floor_le _)
    have hr : |(a:ℝ)*h-X| < h := round_dist hh _
    rw [abs_lt] at hr ⊢
    constructor <;> linarith [hr.1]
  · apply le_of_mul_le_mul_left _ hH
    linarith only [mul_le_mul_of_nonneg_right hsize (hn k),mul_le_mul_of_nonneg_left hle hh.le,hb]

/-- Select a grid point within H of a given center with both coordinate charges at most B. -/
lemma low_charge_point (hh : 0 < h) (hs : h < H) (hb : 4*h*E ≤ H*B)
    (hc : Account h Ω F E L) (z : ℝ × ℝ) :
    ∃ p, dist (posn h p) z < H ∧ Affordable L B p := by
  obtain ⟨i,hi,hi'⟩ := low_charge_index hh hs hb hc.1 hc.2.1 z.1
  obtain ⟨j,hj,hj'⟩ := low_charge_index hh hs hb hc.1 hc.2.1 z.2
  exact ⟨(i,j),by simpa [posn,Prod.dist_eq,Real.dist_eq] using And.intro hi hj,hi',hj'⟩
end NLA.Statements.IE24Planar
end
