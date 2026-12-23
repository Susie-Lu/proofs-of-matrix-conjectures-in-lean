import IE24Planar.Graph
set_option autoImplicit false
noncomputable section
namespace NLA.Statements.IE24Planar
open MeasureTheory Matrix Finset GridOrder
open scoped Classical
variable {h r : ℝ} {Ω : Set (ℝ × ℝ)} {e f : Pt h Ω → ℝ}
open Metric Filter Topology

/-- A path of at most n steps to a center with its 4h ball in Ω, paying at least one sixth of each
tail degree per step. -/
def Reach : ℕ → Pt h Ω → Prop
  | 0,p => ball (posn h p.val) (4*h) ⊆ Ω
  | n+1,p => Reach n p ∨ ∃ q, a h Ω p ≤ 6*w h Ω p.val q.val ∧ Reach n q

variable {b : Bool} {X Y σ R : ℝ} {i j : ℤ}

/-- The inward neighbor is retained and shares at least one sixth of the tail degree. -/
lemma next_cell (ho : SmoothDomain Ω) (hh : 0 < h) (hs : σ = -1 ∨ σ = 1)
    (hc : InCone Ω b σ X Y R) (p : Pt h Ω) (hp : p.val = xy b i j)
    (hx : ∀ t ∈ spanI h (i*h), |t-X| < R) (hy : ∀ t ∈ spanI h (j*h), |t-Y| < R) :
    ∃ (q : Pt h Ω) (k : ℤ), q.val = xy b k j ∧ (k:ℝ) = i+σ ∧
      a h Ω p ≤ 6*w h Ω p.val q.val := by
  obtain ⟨d,hd,ha,had,hm⟩ := inward_faces ho hh p hp hs hc hx hy
  rcases hs with rfl|rfl
  · have hw : d ≤ face Ω b h (i-1) j := by
      rw [left_face]; apply hm _ (hx _ ⟨le_rfl,by linarith⟩); linarith
    have hq := (face_mem ho hh (hd.trans_le hw)).1
    refine ⟨⟨_,hq⟩,i-1,rfl,by push_cast; ring,?_⟩
    have he := w_face (h := h) (Ω := Ω) b (i-1) j
    rw [sub_add_cancel] at he
    rw [hp,w_symm]
    exact had.trans (mul_le_mul_of_nonneg_left (hw.trans he.ge) (by norm_num))
  · have hw : d ≤ face Ω b h i j := by
      apply hm _ (hx _ ⟨by linarith,le_rfl⟩); linarith
    have hq := (face_mem ho hh (hd.trans_le hw)).2
    refine ⟨⟨_,hq⟩,i+1,rfl,by push_cast; rfl,?_⟩
    rw [hp]
    exact had.trans (mul_le_mul_of_nonneg_left (hw.trans (w_face b i j).ge) (by norm_num))

/-- With the prescribed initial depth and box margin, n axial steps suffice to reach the core. -/
lemma core_from (ho : SmoothDomain Ω) (hh : 0 < h) (ht : h < R/100)
    (hs : σ = -1 ∨ σ = 1) (hc : InCone Ω b σ X Y R)
    (u v : ℝ) (hu : |u-X| < R) (hv : |v-Y| < R) (hm : xy b u v ∈ Ω)
    (n : ℕ) (p : Pt h Ω) (hp : p.val = xy b i j)
    (hx : |i*h-X| < R/2-n*h) (hy : |j*h-Y| < R/2)
    (hax : (20-(n:ℝ))*h-h/2 ≤ σ*(i*h-u)) (htr : |j*h-v| ≤ h/2) :
    Reach n p := by
  induction n generalizing p i with
  | zero =>
    rw [Reach,hp,xy_posn]
    intro z hz
    obtain ⟨a,b',rfl⟩ := xy_repr b z
    rw [mem_ball,xy_dist,max_lt_iff,abs_lt,abs_lt] at hz
    obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hz
    norm_num at hx hax
    rw [abs_lt] at hx hy
    rw [abs_le] at htr
    apply hc u v a b' hu hv _ _ hm
    · rw [show 2*|b'-v| = |2*(b'-v)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],abs_le]
      rcases hs with rfl|rfl <;> constructor <;> linarith [htr.1,htr.2]
    all_goals rw [abs_lt]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  | succ n ih =>
    push_cast at hx hax
    have hi : |i*h-X| < R/2 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le]
    obtain ⟨q,k,hq,hk,hw⟩ := next_cell ho hh hs hc p hp
      (fun t ht' => span_close ht' hi (by linarith))
      (fun t ht' => span_close ht' hy (by linarith))
    rw [Reach]
    refine Or.inr ⟨q,hw,ih q hq ?_ ?_⟩
    · rw [abs_lt] at hx ⊢
      rw [hk]
      rcases hs with rfl|rfl <;> constructor <;> linarith [hx.1,hx.2]
    · rw [hk]
      rcases hs with rfl|rfl <;> linarith

/-- A property valid near each closure point for small meshes holds uniformly for all retained
cells. -/
lemma uniform_cells (ho : SmoothDomain Ω) (P : ∀ h, Pt h Ω → Prop)
    (hlocal : ∀ z ∈ closure Ω, ∃ δ > (0:ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ p : Pt h Ω, dist (posn h p.val) z < δ → P h p) :
    ∃ H > (0:ℝ), ∀ h : ℝ, 0 < h → h < H → ∀ p, P h p := by
  let Q (S : Set (ℝ × ℝ)) := ∃ H > (0:ℝ), ∀ h : ℝ, 0 < h → h < H →
    ∀ p : Pt h Ω, (cell h p.val ∩ S).Nonempty → P h p
  suffices hQ : Q (closure Ω) by
    obtain ⟨H,hH,h1⟩ := hQ
    refine ⟨H,hH,?_⟩
    intro h hh hs p
    obtain ⟨w,hw,hw'⟩ := (mem_retained_iff ho.1 hh _).mp p.property
    exact h1 h hh hs p ⟨w,hw,subset_closure hw'⟩
  refine ho.1.isCompact_closure.induction_on (p := Q) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨H,hH,h1⟩
    exact ⟨H,hH,fun h hh hs p hp => h1 h hh hs p (hp.mono (Set.inter_subset_inter_right _ hST))⟩
  · rintro S T ⟨H,hH,h1⟩ ⟨K,hK,h2⟩
    refine ⟨min H K,by positivity,?_⟩
    rintro h hh hs p ⟨w,hw,hw'⟩
    rw [lt_min_iff] at hs
    rcases hw' with hw'|hw'
    · exact h1 h hh hs.1 p ⟨w,hw,hw'⟩
    · exact h2 h hh hs.2 p ⟨w,hw,hw'⟩
  · intro z hz
    obtain ⟨δ,hδ,h1⟩ := hlocal z hz
    refine ⟨ball z (δ/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by positivity)),
      δ/2,by positivity,?_⟩
    rintro h hh hs p ⟨w,hw,hw'⟩
    rw [mem_ball] at hw'
    apply h1 h hh (by linarith)
    linarith [cell_dist hw,dist_triangle (posn h p.val) w z]

/-- On sufficiently fine meshes every retained point reaches the core within twenty steps. -/
theorem eventually_reach_core (ho : SmoothDomain Ω) :
    ∃ H > (0:ℝ), ∀ h : ℝ, 0 < h → h < H → ∀ p : Pt h Ω, Reach 20 p := by
  refine uniform_cells ho (fun _ => Reach 20) ?_
  intro z hz
  obtain ⟨b,σ,X,Y,R,rfl,hs,hr,hc⟩ := collar_chart ho hz
  refine ⟨R/100,by positivity,?_⟩
  intro h hh ht p hp
  obtain ⟨i,j,hij⟩ := xy_repr b p.val
  rw [hij,xy_posn,xy_dist,max_lt_iff] at hp
  obtain ⟨u,hu,v,hv,hm⟩ := (grid_mem ho hh).mp (hij ▸ p.property : xy b i j ∈ retained h Ω)
  have hi : |i*h-X| < R/2 := by linarith [hp.1]
  have hj : |j*h-Y| < R/2 := by linarith [hp.2]
  refine core_from ho hh ht hs hc u v (span_close hu hi (by linarith))
    (span_close hv hj (by linarith)) hm 20 p hij ?_ hj ?_ ?_
  · norm_num; linarith [hp.1]
  · obtain ⟨_,_⟩ := Set.mem_Icc.mp hu
    norm_num; rcases hs with rfl|rfl <;> linarith
  · obtain ⟨_,_⟩ := Set.mem_Icc.mp hv
    rw [abs_le]; constructor <;> linarith
end NLA.Statements.IE24Planar
end
