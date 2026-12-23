import IE24Planar.PaidLinks
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology
variable {b : Bool} {X Y R σ E : ℝ} {F : ℤ × ℤ → ℝ}

variable {L : ℤ → ℝ} {B : ℝ}

/-- An inward leg and an interior connection give positive degree and h aₚ times squared oscillation
≤ 16RB. -/
lemma collar_oscillation (ho : SmoothDomain Ω) (hh : 0 < h) (ht : h < R/32)
    (hs : σ = -1 ∨ σ = 1) (hc : InCone Ω b σ X Y R)
    (hb : ball (xy b (X+σ*R/2) Y) (R/8) ⊆ Ω)
    (p : Pt h Ω) (hp : dist (posn h p.val) (xy b X Y) < R/16)
    (hf : Account h Ω F E L)
    (q : ℤ × ℤ) (hq : dist (posn h q) (xy b (X+σ*R/2) Y) < R/16)
    (hpB : Affordable L B p.val) (hqB : Affordable L B q) :
    0 < a h Ω p ∧ h*a h Ω p*(F p.val-F q)^2 ≤ 16*R*B := by
  obtain ⟨i,j,hij⟩ := xy_repr b p.val
  rw [hij,xy_posn,xy_dist,max_lt_iff] at hp
  have hr : 0 < R := by linarith
  obtain ⟨d,hd,ha,had,hmono⟩ := inward_faces ho hh p hij hs hc
    (fun t ht' => span_close ht' (by linarith [hp.1]) (by linarith))
    (fun t ht' => span_close ht' (by linarith [hp.2]) (by linarith))
  refine ⟨ha,?_⟩
  obtain ⟨k,l,hkl⟩ := xy_repr b q
  rw [hkl,xy_posn,xy_dist,max_lt_iff] at hq
  rw [hij,affordable_xy] at hpB
  rw [hkl,affordable_xy] at hqB
  have hk := hq.1
  obtain ⟨hlen,hline⟩ := axial_bounds hh hs hp.1 hk
  have h1 := (hf.2.2 b i k j d hd (fun l hl => hmono _ (hline l hl).1 (hline l hl).2)).trans
    (mul_le_mul hlen hpB.2 (hf.1 j) hr.le)
  have hq' : dist (posn h q) (xy b (X+σ*R/2) Y) < R/8/2 := by
    rw [hkl,xy_posn,xy_dist]
    exact max_lt (by linarith) (by linarith [hq.2])
  have h2 := oscillation_in_ball hh (by linarith) hf hb (p := xy b k j) (q := q)
    ((affordable_xy _ _ _).mpr ⟨hqB.1,hpB.2⟩) (by rw [hkl,affordable_xy]; exact hqB)
    (by rw [xy_posn,xy_dist]; exact max_lt (by linarith) (by linarith [hp.2])) hq'
  rw [hij]
  have ha1 : h*a h Ω p*(F (xy b i j)-F (xy b k j))^2 ≤ 6*R*B := by
    linarith only [h1,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left had hh.le)
      (sq_nonneg (F (xy b i j)-F (xy b k j)))]
  have ha2 : h*a h Ω p*(F (xy b k j)-F q)^2 ≤ 2*R*B := by
    linarith only [h2,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (degree_bound ho hh p) hh.le) (sq_nonneg (F (xy b k j)-F q))]
  linarith only [join_sq (mul_nonneg hh.le ha.le) ha1 ha2]

/-- A uniform degree-weighted estimate from cells meeting a set to a neighborhood of an interior
point. -/
def OscillationBound (Ω : Set (ℝ × ℝ)) (z : ℝ × ℝ) (S : Set (ℝ × ℝ)) :=
  ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ h : ℝ, 0 < h → h < H →
    ∀ F E L B, 0 ≤ B → 4*h*E ≤ H*B → Account h Ω F E L →
    ∀ p : Pt h Ω, (cell h p.val ∩ S).Nonempty → ∀ q, dist (posn h q) z < H →
      Affordable L B p.val → Affordable L B q →
      0 < a h Ω p ∧ h*a h Ω p*(F p.val-F q)^2 ≤ C*B

/-- For a fixed interior point the degree and oscillation estimates hold uniformly over the closure. -/
lemma uniform_oscillation (ho : SmoothDomain Ω) {z : ℝ × ℝ} (hz : z ∈ Ω) :
    OscillationBound Ω z (closure Ω) := by
  refine ho.1.isCompact_closure.induction_on (p := OscillationBound Ω z) ?_ ?_ ?_ ?_
  · refine ⟨1,one_pos,1,one_pos,?_⟩
    rintro h hh hs F E L B hB hb hf p ⟨w,_,hw⟩
    exact False.elim hw
  · rintro S T hST ⟨H,hH,C,hC,h1⟩
    refine ⟨H,hH,C,hC,?_⟩
    rintro h hh hs F E L B hB hb hf p ⟨w,hw,hw'⟩
    exact h1 h hh hs F E L B hB hb hf p ⟨w,hw,hST hw'⟩
  · rintro S T ⟨H,hH,C,hC,h1⟩ ⟨K,hK,D,hD,h2⟩
    refine ⟨min H K,by positivity,max C D,by positivity,?_⟩
    rintro h hh hs F E L B hB hb hf p ⟨w,hw,hw'⟩ q hq hpB hqB
    rw [lt_min_iff] at hs hq
    rcases hw' with hw'|hw'
    · obtain ⟨ha,hbound⟩ := h1 h hh hs.1 F E L B hB (hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hB))
        hf p ⟨w,hw,hw'⟩ q hq.1 hpB hqB
      exact ⟨ha,hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)⟩
    · obtain ⟨ha,hbound⟩ := h2 h hh hs.2 F E L B hB (hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB))
        hf p ⟨w,hw,hw'⟩ q hq.2 hpB hqB
      exact ⟨ha,hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)⟩
  · intro w hw
    obtain ⟨b,σ,X,Y,R,rfl,hs,hr,hc⟩ := collar_chart ho hw
    have hb := cone_ball hw hs hr hc
    let u := xy b (X+σ*R/2) Y
    have hu : u ∈ Ω := hb (mem_ball_self (by positivity))
    obtain ⟨H,hH,C,hC,hlink⟩ := interior_link ho hu hz
    refine ⟨ball (xy b X Y) (R/32),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      min H (R/32),by positivity,2*(16*R+4*C),by positivity,?_⟩
    rintro h hh ht F E L B hB hcost hf p ⟨v,hv,hv'⟩ q hq hpB hqB
    obtain ⟨m,hm,hmB⟩ := low_charge_point hh ht hcost hf u
    rw [lt_min_iff] at ht hq hm
    rw [mem_ball] at hv'
    have hp : dist (posn h p.val) (xy b X Y) < R/16 := by
      linarith [cell_dist hv,ht.2,dist_triangle (posn h p.val) v (xy b X Y)]
    obtain ⟨ha,h1⟩ := collar_oscillation ho hh ht.2 hs hc hb p hp hf m
      (hm.2.trans (by linarith)) hpB hmB
    have haux := hlink h hh ht.1 F E L B hB
      (hcost.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hB)) hf m q hmB hqB hm.1 hq.1
    have h2 : h*a h Ω p*(F m-F q)^2 ≤ 4*C*B := by
      linarith only [haux,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (degree_bound ho hh p) hh.le)
        (sq_nonneg (F m-F q))]
    refine ⟨ha,?_⟩
    linarith only [join_sq (mul_nonneg hh.le ha.le) h1 h2]
end NLA.Statements.IE24Planar
end
