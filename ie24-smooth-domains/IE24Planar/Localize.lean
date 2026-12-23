import IE24Planar.Cutoff
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology

/-- Every nonzero entry has center in the specified open ball. -/
def SupportedAt (z : ℝ × ℝ) (δ : ℝ) (x : Pt h Ω → ℝ) :=
  ∀ p, x p ≠ 0 → dist (posn h p.val) z < δ

/-- For arrays supported near z, hA is controlled by a fixed multiple of the augmented energy on
fine meshes. -/
def PatchBound (Ω : Set (ℝ × ℝ)) (c : ℝ) (z : ℝ × ℝ) :=
  ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ H > (0:ℝ), ∀ h, 0 < h → h < H →
    ∀ e, Run h Ω (c*h^2) e → ∀ y, SupportedAt z δ y →
      h * (y ⬝ᵥ (A h Ω *ᵥ y)) ≤ C * total e y

/-- Energy at a tail counted only if its cell meets the specified set. -/
def tailCost (S : Set (ℝ × ℝ)) (x : Pt h Ω → ℝ) (p : Pt h Ω) :=
  if (cell h p.val ∩ S).Nonempty then edgeEnergy x p else 0

/-- For h < d/4 the cutoff preserves every outgoing jump from cells meeting the ball of radius d/4. -/
lemma local_plateau (g : Run h Ω r e) (z : ℝ × ℝ) {d : ℝ} (hd : 0 < d)
    (hs : h < d/4) (x : Pt h Ω → ℝ) (p : Pt h Ω) :
    tailCost (ball z (d/4)) x p ≤ edgeEnergy (plateau z d * x) p := by
  unfold tailCost
  split_ifs with hp
  · obtain ⟨v,hv,hv'⟩ := hp
    rw [mem_ball] at hv'
    have ht : dist (posn h p.val) z < d/2 := by
      linarith [cell_dist hv,dist_triangle (posn h p.val) v z]
    apply le_of_eq
    refine sum_congr rfl fun q _ => ?_
    rcases (forward_nonneg g.mesh p q).eq_or_lt with hz|hw
    · rw [← hz,zero_mul,zero_mul]
    have hq : dist (posn h q.val) z ≤ d := by
      linarith [forward_dist g.mesh hw,dist_comm (posn h q.val) (posn h p.val),
        dist_triangle (posn h q.val) (posn h p.val) z]
    rw [Pi.mul_apply,Pi.mul_apply,plateau_one hd (show dist (posn h p.val) z ≤ d by linarith),
      plateau_one hd hq,one_mul,one_mul]
  exact g.Q_nn _ _

/-- Uniform bound on h times the energy of all tails meeting a set for unrestricted arrays. -/
def TailBound (Ω : Set (ℝ × ℝ)) (c : ℝ) (S : Set (ℝ × ℝ)) :=
  ∃ C > (0:ℝ), ∃ H > (0:ℝ), ∀ h, 0 < h → h < H →
    ∀ e, Run h Ω (c*h^2) e → ∀ x, h * ∑ p, tailCost S x p ≤ C * total e x

/-- Local supported estimates imply a uniform energy estimate for tails meeting the closure. -/
lemma compact_localize (ho : SmoothDomain Ω) {c : ℝ}
    (patch : ∀ z ∈ closure Ω, PatchBound Ω c z) : TailBound Ω c (closure Ω) := by
  refine ho.1.isCompact_closure.induction_on (p := TailBound Ω c) ?_ ?_ ?_ ?_
  · refine ⟨1,one_pos,1,one_pos,?_⟩
    intro h hh hs e g x
    simpa [tailCost] using g.total_nn x
  · rintro S T sub ⟨C,hC,H,hH,h1⟩
    refine ⟨C,hC,H,hH,?_⟩
    intro h hh ht e g x
    apply le_trans _ (h1 h hh ht e g x)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) hh.le
    have hm : (cell h p.val ∩ S).Nonempty → (cell h p.val ∩ T).Nonempty :=
      fun hp => hp.mono (Set.inter_subset_inter_right _ sub)
    unfold tailCost
    split_ifs <;> first | exact le_rfl | exact g.Q_nn _ _ | tauto
  · rintro S T ⟨C,hC,H,hH,h1⟩ ⟨D,hD,K,hK,h2⟩
    refine ⟨C+D,by positivity,min H K,by positivity,?_⟩
    intro h hh ht e g x
    rw [lt_min_iff] at ht
    rw [add_mul]
    apply le_trans _ (add_le_add (h1 h hh ht.1 e g x) (h2 h hh ht.2 e g x))
    rw [← mul_add,← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) hh.le
    have hm : (cell h p.val ∩ (S ∪ T)).Nonempty →
        (cell h p.val ∩ S).Nonempty ∨ (cell h p.val ∩ T).Nonempty := by
      rintro ⟨w,hw,hw'|hw'⟩
      · exact .inl ⟨w,hw,hw'⟩
      · exact .inr ⟨w,hw,hw'⟩
    unfold tailCost
    split_ifs <;> first | linarith [g.Q_nn x p] | tauto
  · intro z hz
    obtain ⟨δ,hδ,C,hC,H,hH,h1⟩ := patch z hz
    let d := δ/4
    have hd : 0 < d := by unfold d; positivity
    refine ⟨ball z (d/4),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      C*(3+2*(1/d)^2),by positivity,min H (d/4),by positivity,?_⟩
    intro h hh ht e g x
    rw [lt_min_iff] at ht
    have hy : SupportedAt z δ (plateau z d * x) := by
      intro p hp
      by_contra! hn
      rw [Pi.mul_apply,plateau_zero hd (show 2*d ≤ dist (posn h p.val) z by unfold d; linarith),
        zero_mul] at hp
      exact hp rfl
    rw [mul_assoc C]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (g.cut_total (plateau_ok z d) (plateau_diff hh z hd) x) hC.le)
    apply le_trans _ (h1 h hh ht.1 e g _ hy)
    rw [A_energy]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => local_plateau g z hd ht.2 x p) hh.le

/-- Patch estimates on all smooth domains and the core mass bound imply hA ≤ U M for RILU. -/
theorem upper_of_local (patch : ∀ Ω, SmoothDomain Ω → ∀ c : ℝ, 0 < c →
    ∀ z ∈ closure Ω, PatchBound Ω c z) : UpperPart 0 := by
  intro Ω ho c hc
  obtain ⟨C,hC,H,hH,h1⟩ := compact_localize ho (patch Ω ho c hc)
  obtain ⟨G,hG,h2⟩ := eventually_reach_core ho
  refine ⟨C*(1+64^21/c),by positivity,min G H,by positivity,?_⟩
  intro h hh ht hg hr e he x
  rw [lt_min_iff] at ht
  have g : Run h Ω (c*h^2) e := ⟨ho,hh,hg,by positivity,hr,he⟩
  have hm := g.mass_bound (h2 h hh ht.1) x
  have htotal : total e x ≤ (1+64^21/c)*(x ⬝ᵥ (M h Ω e *ᵥ x)) := by
    rw [total,add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add le_rfl ((le_div_iff₀ hc).mpr (by linarith only [hm]))
  have heq (p : Pt h Ω) : tailCost (closure Ω) x p = edgeEnergy x p := by
    obtain ⟨u,hu,hm'⟩ := (mem_retained_iff ho.1 hh _).mp p.property
    exact ite_eq_left ⟨u,hu,subset_closure hm'⟩
  have hle := h1 h hh ht.2 e g x
  simp only [heq] at hle
  rw [Nat.cast_zero,zero_div,add_zero,Real.rpow_one,A_energy,mul_assoc C]
  exact hle.trans (mul_le_mul_of_nonneg_left htotal hC.le)
end NLA.Statements.IE24Planar
end
