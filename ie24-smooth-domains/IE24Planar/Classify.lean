import IE24Planar.Grazing
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology
variable {z : ℝ × ℝ} {ρ : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
  {σ X Y R : ℝ} {b : Bool}

/-- A strictly negative signed diagonal derivative gives diagonal monotonicity in a neighborhood. -/
lemma tangent_diag (hd : HasStrictFDerivAt ρ D z) (hs : σ = -1 ∨ σ = 1)
    (hn : σ * D (1,1) < 0) :
    ∃ R > (0:ℝ), Diag {u | ρ u < 0} z R σ := by
  let m := -(σ * D (1,1))
  have hm : 0 < m := neg_pos.mpr hn
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def (show 0 < m/2 by positivity))
  refine ⟨R,hR,?_⟩
  intro u v hu hv hmem t ht he
  have h := hball (y := (v,u)) (by rw [Prod.dist_eq]; exact max_lt hv hu)
  change ‖ρ v - ρ u - D (v-u)‖ ≤ m/2 * ‖v-u‖ at h
  have he' : (t,t) = t • ((1,1) : ℝ × ℝ) := by simp
  have hh : ‖((t,t) : ℝ × ℝ)‖ = |t| := by simp [Prod.norm_def]
  rw [he,hh,he',map_smul,smul_eq_mul,Real.norm_eq_abs] at h
  have ht' : t * D (1,1) = -m * |t| := by
    unfold m
    rcases hs with rfl|rfl
    · rw [abs_of_nonpos (by linarith : t ≤ 0)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ t)]; ring
  change ρ u < 0 at hmem
  change ρ v < 0
  linarith only [hmem,ht',(abs_le.mp h).2,mul_nonneg hm.le (abs_nonneg t)]

/-- Restricting the box preserves its cone implication. -/
lemma narrow {R' : ℝ} (hc : InCone Ω b σ X Y R) (hr : R' ≤ R) :
    InCone Ω b σ X Y R' :=
  fun x y u v hx hy hu hv => hc x y u v (hx.trans_le hr) (hy.trans_le hr)
    (hu.trans_le hr) (hv.trans_le hr)

/-- Restricting the ball preserves diagonal monotonicity. -/
lemma diag_narrow {R' : ℝ} (hc : Diag Ω z R σ) (hr : R' ≤ R) :
    Diag Ω z R' σ :=
  fun u v hu hv => hc u v (hu.trans_le hr) (hv.trans_le hr)

/-- The local geometry gives forward diagonal motion, backward motion with a cone, or two grazing
cones. -/
def Alternatives (Ω : Set (ℝ × ℝ)) (z : ℝ × ℝ) (R : ℝ) :=
  Diag Ω z R 1 ∨ ∃ b X Y, z = xy b X Y ∧
    ((Diag Ω z R (-1) ∧ InCone Ω b (-1) X Y R) ∨
      (InCone Ω b 1 X Y R ∧ InCone Ω (!b) (-1) Y X R))

/-- At every closure point one of the three geometric alternatives holds on a positive radius. -/
theorem classify (ho : SmoothDomain Ω) (hz : z ∈ closure Ω) :
    ∃ R > (0:ℝ), Alternatives Ω z R := by
  by_cases hz' : z ∈ Ω
  · obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp (domain_open ho) z hz'
    exact ⟨R,hR,.inl fun u v _ hv _ _ _ _ => hb hv⟩
  obtain ⟨_,_,ρ,hρ,rfl,hreg⟩ := ho
  have hle := closure_minimal (show {x | ρ x < 0} ⊆ {x | ρ x ≤ 0} from
    fun x h => le_of_lt (show ρ x < 0 from h)) (isClosed_le (hρ 1).continuous continuous_const) hz
  have hzero : ρ z = 0 := le_antisymm hle (not_lt.mp hz')
  let D := fderiv ℝ ρ z
  have hd : HasStrictFDerivAt ρ D z :=
    (hρ 1).contDiffAt.hasStrictFDerivAt (by simp)
  have ha : D (1,1) = D (1,0) + D (0,1) := by
    rw [← map_add]; simp
  rcases lt_trichotomy (D (1,1)) 0 with hn|hn|hn
  · obtain ⟨R,hR,hc⟩ := tangent_diag hd (.inr rfl) (by linarith)
    exact ⟨R,hR,.inl hc⟩
  · have hne : D (1,0) ≠ 0 := by
      intro h0
      have h1 : D (0,1) = 0 := by linarith
      apply hreg z hzero
      change D = 0
      apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      have he := split_map D false x y
      change D (x,y) = x * D (1,0) + y * D (0,1) at he
      simpa [h0,h1] using he
    obtain ⟨b,hu,hv⟩ : ∃ b : Bool, D (xy b 1 0) < 0 ∧ D (xy b 0 1) = -D (xy b 1 0) := by
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact ⟨false,hl,show D (0,1) = -D (1,0) by linarith⟩
      · exact ⟨true,show D (0,1) < 0 by linarith,show D (1,0) = -D (0,1) by linarith⟩
    obtain ⟨X,Y,hxy⟩ := xy_repr b z
    obtain ⟨R,hR,hc⟩ := tangent_cone hd hxy (.inr rfl) (by linarith) (by rw [hv,abs_neg])
    have hyx : z = xy (!b) Y X := by rw [swap_xy,hxy]
    obtain ⟨L,hL,hl⟩ := tangent_cone hd hyx (.inl rfl) (by rw [swap_xy]; linarith)
      (by rw [swap_xy,swap_xy,hv,abs_neg])
    exact ⟨min R L,by positivity,.inr ⟨b,X,Y,hxy,.inr
      ⟨narrow hc (min_le_left _ _),narrow hl (min_le_right _ _)⟩⟩⟩
  · obtain ⟨b,hu,hv⟩ : ∃ b : Bool, 0 < D (xy b 1 0) ∧ |D (xy b 0 1)| ≤ |D (xy b 1 0)| := by
      rcases le_total (D (0,1)) (D (1,0)) with hl|hl
      · refine ⟨false,show 0 < D (1,0) by linarith,?_⟩
        change |D (0,1)| ≤ |D (1,0)|
        rw [abs_of_pos (by linarith : 0 < D (1,0)),abs_le]
        constructor <;> linarith
      · refine ⟨true,show 0 < D (0,1) by linarith,?_⟩
        change |D (1,0)| ≤ |D (0,1)|
        rw [abs_of_pos (by linarith : 0 < D (0,1)),abs_le]
        constructor <;> linarith
    obtain ⟨X,Y,hxy⟩ := xy_repr b z
    obtain ⟨R,hR,hc⟩ := tangent_cone hd hxy (.inl rfl) (by linarith) hv
    obtain ⟨L,hL,hl⟩ := tangent_diag hd (.inl rfl) (by linarith)
    exact ⟨min R L,by positivity,.inr ⟨b,X,Y,hxy,.inl
      ⟨diag_narrow hl (min_le_right _ _),narrow hc (min_le_left _ _)⟩⟩⟩

end NLA.Statements.IE24Planar
end
