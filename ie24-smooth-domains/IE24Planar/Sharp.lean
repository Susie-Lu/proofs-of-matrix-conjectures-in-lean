import IE24Planar.Graph
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}

/-- The retained grid lies in a square of indices with uniformly bounded physical side length. -/
lemma grid_box (ho : SmoothDomain Ω) :
    ∃ D > (0:ℝ), ∀ h : ℝ, 0 < h → h < 1 →
      ∃ I : Finset ℤ, retained h Ω ⊆ I ×ˢ I ∧ h * I.card ≤ D := by
  obtain ⟨R,hR⟩ := ho.1.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨z,hz⟩ := ho.2.1.1
  have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hz))
  refine ⟨2*R+5,by positivity,?_⟩
  intro h hh hs
  let n := ⌈(R+1)/h⌉
  have hn : 0 ≤ n := Int.ceil_nonneg (by positivity)
  let I := Icc (-n) n
  have he : R+1 ≤ n*h := (div_le_iff₀ hh).mp (Int.le_ceil _)
  have hin (i : ℤ) (hi : |i*h| ≤ R+1) : i ∈ I := by
    rw [show I = Icc (-n) n by rfl,mem_Icc]
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    constructor
    · have ht : ((-n:ℤ):ℝ)*h ≤ i*h := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_right ht hh
    · exact_mod_cast le_of_mul_le_mul_right (hu.trans he) hh
  have sub : retained h Ω ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨u,hu,hm⟩ := (mem_retained_iff ho.1 hh p).mp hp
    have hd : dist (posn h p) 0 ≤ R+1 := by
      linarith [cell_dist hu,Metric.mem_closedBall.mp (hR hm),dist_triangle (posn h p) u 0]
    simp only [Prod.dist_eq,posn,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_le_iff] at hd
    exact mem_product.mpr ⟨hin _ hd.1,hin _ hd.2⟩
  have hi : h * I.card ≤ 2*R+5 := by
    rw [show I = Icc (-n) n by rfl,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    have hceil : (n:ℝ) < (R+1)/h + 1 := Int.ceil_lt_add_one _
    linarith [(lt_div_iff₀ hh).mp (show (n:ℝ)-1 < (R+1)/h by linarith)]
  exact ⟨I,sub,hi⟩

/-- In a square with h times side count ≤ D, the sum of endpoint charges times h is at most 4DE. -/
lemma tally_total {L : ℤ → ℝ} {F : ℤ × ℤ → ℝ} {E D : ℝ} (hh : 0 < h) (hE : 0 ≤ E)
    (hc : Account h Ω F E L) (I : Finset ℤ) (hi : retained h Ω ⊆ I ×ˢ I) (hs : h * I.card ≤ D) :
    h * ∑ p : Pt h Ω, (L p.val.1 + L p.val.2) ≤ 4*D*E := by
  have hle : (∑ p : Pt h Ω, (L p.val.1 + L p.val.2)) ≤ ∑ p ∈ I ×ˢ I, (L p.1 + L p.2) := by
    apply sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    · intro p hp
      obtain ⟨q,_,rfl⟩ := mem_image.mp hp
      exact hi q.property
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => add_nonneg (hc.1 _) (hc.1 _)
  apply (mul_le_mul_of_nonneg_left hle hh.le).trans
  simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hc.2.1 I) (show 0 ≤ h*I.card by positivity),
    mul_le_mul_of_nonneg_right hs hE]

/-- Summing the line estimates around a common reference gives the degree-weighted Poincaré bound at
scale h². -/
theorem weighted_poincare : PoincarePart 0 := by
  intro Ω ho
  obtain ⟨z,hz⟩ := ho.2.1.1
  obtain ⟨H,hH,C,hC,hb⟩ := uniform_oscillation ho hz
  obtain ⟨D,hD,hd⟩ := grid_box ho
  let K := D^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨C*(4*D+4*K/H),by positivity,min H 1,by positivity,?_⟩
  intro h hh hs x
  rw [lt_min_iff] at hs
  let F := extendGrid x
  let E := x ⬝ᵥ (A h Ω *ᵥ x)
  have hE : 0 ≤ E := A_nn hh x
  have hac := tally_account ho hh F x (extend_eq x)
  let T := 4*h*E/H
  have ht : 0 ≤ T := by unfold T; positivity
  have ht' : 4*h*E ≤ H*T := by unfold T; rw [mul_div_cancel₀ _ hH.ne']
  obtain ⟨q,hq,hq'⟩ := low_charge_point hh hs.1 ht' hac z
  refine ⟨F q,?_⟩
  have hpt (p : Pt h Ω) :
      h*a h Ω p*(x p-F q)^2 ≤ C*(tally x p.val.1 + tally x p.val.2 + T) := by
    have h1 := hac.1 p.val.1
    have h2 := hac.1 p.val.2
    obtain ⟨w,hw,hw'⟩ := (mem_retained_iff ho.1 hh _).mp p.property
    rw [← extend_eq x p]
    refine (hb h hh hs.1 F E _ (tally x p.val.1 + tally x p.val.2 + T)
      (by positivity) ?_ hac p ⟨w,hw,subset_closure hw'⟩ q hq ?_ ?_).2
    · exact ht'.trans (mul_le_mul_of_nonneg_left (by linarith) hH.le)
    · constructor <;> linarith
    · obtain ⟨_,_⟩ := hq'
      constructor <;> linarith
  have hsum := sum_le_sum (s := univ) (fun p _ => hpt p)
  rw [← mul_sum,sum_add_distrib (f := fun p : Pt h Ω => tally x p.val.1 + tally x p.val.2),
    sum_const,card_univ,nsmul_eq_mul] at hsum
  obtain ⟨I,hI,hI'⟩ := hd h hh hs.2
  have hL := tally_total hh hE hac I hI hI'
  have hk : h^2 * (Fintype.card (Pt h Ω) : ℝ) ≤ K := by
    have hc : (Fintype.card (Pt h Ω) : ℝ) ≤ (I.card:ℝ)^2 := by
      rw [Fintype.card_coe,sq]
      have ht := card_le_card hI
      rw [card_product] at ht
      exact_mod_cast ht
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg h)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hI' 2
  have hT : h*(Fintype.card (Pt h Ω)*T) ≤ 4*K/H*E := by
    unfold T
    have haux := mul_le_mul_of_nonneg_right hk hE
    field_simp
    linarith
  norm_num
  calc
    _ = h * ∑ p, h*a h Ω p*(x p-F q)^2 := by simp only [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hh.le
    _ ≤ C*(4*D+4*K/H)*E := by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hL hT) hC.le]

end NLA.Statements.IE24Planar
end
