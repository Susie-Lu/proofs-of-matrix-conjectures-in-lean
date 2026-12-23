import IE24Planar.Account
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology
variable {F : ℤ × ℤ → ℝ} {R E H B : ℝ} {L : ℤ → ℝ} {z : ℝ × ℝ}

/-- A full axial segment in a half ball on a line of charge ≤ B has h times squared oscillation ≤
RB. -/
lemma line_in_ball (hh : 0 < h) (hs : h < R) (hc : Account h Ω F E L)
    (b : Bool) (i k j : ℤ) (hjB : L j ≤ B) (X Y : ℝ) (hb : ball (xy b X Y) R ⊆ Ω)
    (hi : |i*h-X| < R/2) (hk : |k*h-X| < R/2) (hj : |j*h-Y| < R/2) :
    h*(F (xy b i j)-F (xy b k j))^2 ≤ R*B := by
  have h1 : ∀ l ∈ betweenI i k, 1 ≤ face Ω b h l j := by
    intro l hl
    apply le_of_eq
    symm
    apply full_frac hh
    intro t ht
    apply hb
    rw [mem_ball,xy_dist]
    refine max_lt ?_ (span_close ht hj hs)
    rw [abs_lt] at hi hk ⊢
    rcases between_bounds hh hl with ⟨_,_⟩|⟨_,_⟩ <;>
      constructor <;> linarith [hi.1,hi.2,hk.1,hk.2]
  have h2 := hc.2.2 b i k j 1 one_pos h1
  rw [mul_one] at h2
  apply h2.trans (mul_le_mul _ hjB (hc.1 j) (hh.trans hs).le)
  rw [abs_lt] at hi hk
  rw [abs_le]
  constructor <;> linarith [hi.1,hi.2,hk.1,hk.2]

/-- Two legs in an interior ball give h times squared oscillation ≤ 4RB between admissible
endpoints. -/
lemma oscillation_in_ball (hh : 0 < h) (hs : h < R) (hc : Account h Ω F E L)
    (hb : ball z R ⊆ Ω) {p q : ℤ × ℤ} (hpB : Affordable L B p) (hqB : Affordable L B q) (hp : dist (posn h p) z < R/2)
    (hq : dist (posn h q) z < R/2) : h*(F p-F q)^2 ≤ 4*R*B := by
  simp only [posn,Prod.dist_eq,Real.dist_eq,max_lt_iff] at hp hq
  have h1 := line_in_ball hh hs hc false p.1 q.1 p.2 hpB.2 z.1 z.2 hb hp.1 hq.1 hp.2
  have h2 := line_in_ball hh hs hc true p.2 q.2 q.1 hqB.1 z.2 z.1 hb hp.2 hq.2 hq.1
  convert join_sq hh.le h1 h2 using 1
  · rfl
  ring

/-- Interior neighborhoods where endpoints with charges ≤ B have h times squared oscillation ≤ CB. -/
def InteriorLink (Ω : Set (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ h : ℝ, 0 < h → h < H →
    ∀ F E L B, 0 ≤ B → 4*h*E ≤ H*B → Account h Ω F E L →
    ∀ p q, Affordable L B p → Affordable L B q →
      dist (posn h p) u < H → dist (posn h q) v < H → h*(F p-F q)^2 ≤ C*B

/-- Any two interior points admit a uniform oscillation bound via low-charge points in overlaps. -/
lemma interior_link (ho : SmoothDomain Ω) {u v : ℝ × ℝ} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    InteriorLink Ω u v := by
  apply ho.2.1.2.induction₂ (InteriorLink Ω) _ _ _ hu hv
  · intro x hx
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (domain_open ho) x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity : 0 < r/4))] with y hy
    refine ⟨r/4,by positivity,4*r,by positivity,?_⟩
    intro h hh hs F E L B _ _ hc p q h1 h2 hp hq
    rw [mem_ball] at hy
    exact oscillation_in_ball hh (by linarith) hc hb h1 h2 (by linarith)
      (by linarith [dist_triangle (posn h q) y x])
  · rintro x y z _ _ _ ⟨H,hH,C,hC,h1⟩ ⟨K,hK,D,hD,h2⟩
    refine ⟨min H K,by positivity,2*(C+D),by positivity,?_⟩
    intro h hh hs F E L B hB ht hc p q hp hq hp' hq'
    obtain ⟨w,hw,hw'⟩ := low_charge_point hh hs ht hc y
    have ha := ht.trans (mul_le_mul_of_nonneg_right (min_le_left H K) hB)
    have hb := ht.trans (mul_le_mul_of_nonneg_right (min_le_right H K) hB)
    rw [lt_min_iff] at hs hp' hq' hw
    linarith only [join_sq hh.le (h1 h hh hs.1 F E L B hB ha hc p w hp hw' hp'.1 hw.1)
      (h2 h hh hs.2 F E L B hB hb hc w q hw' hq hw.2 hq'.2)]
  · rintro x y _ _ ⟨H,hH,C,hC,h1⟩
    refine ⟨H,hH,C,hC,?_⟩
    intro h hh hs F E L B hB ht hc p q hp hq hp' hq'
    rw [sub_sq_comm]
    exact h1 h hh hs F E L B hB ht hc q p hq hp hq' hp'
end NLA.Statements.IE24Planar
end
