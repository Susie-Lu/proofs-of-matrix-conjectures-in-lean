import SingleCover
import MarginCover
import EdgeCover
import ProductRegion

open RightSpread (fiveQuotient fiveMassVector)

/-! # From the three cone tables and the product region to all faces -/

/-! ## Far Coverage -/
section
namespace IntervalSpread.Certificate

theorem single_cover_0 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h1 : z ≤ w) (h2 : z ≤ c/21) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,z⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx0) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverSingle.covers0 v ok
  convert H using 1
  simp only [FarCoverSingle.target0,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem single_cover_1 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h0 : w ≤ z) (h2 : w ≤ c/21) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,w⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx1) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx1,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverSingle.covers1 v ok
  convert H using 1
  simp only [FarCoverSingle.target1,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem single_cover_2 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h0 : c/21 ≤ z) (h1 : c/21 ≤ w) :
    Represents FarCoverSingle.charts ⟨x,y,z,w,1,c/21⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverSingle.ctx2) : 0 ≤ f.eval v := by
    simp only [FarCoverSingle.ctx2,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverSingle.covers2 v ok
  convert H using 1
  simp only [FarCoverSingle.target2,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_0 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h1 : z ≤ w) (h2 : z ≤ c/21) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,z⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx0) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverMargin.covers0 v ok
  convert H using 1
  simp only [FarCoverMargin.target0,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_1 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h0 : w ≤ z) (h2 : w ≤ c/21) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,w⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx1) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx1,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverMargin.covers1 v ok
  convert H using 1
  simp only [FarCoverMargin.target1,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem margin_cover_2 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (h0 : c/21 ≤ z) (h1 : c/21 ≤ w) :
    Represents FarCoverMargin.charts ⟨x,y,z,w,1,c/21⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverMargin.ctx2) : 0 ≤ f.eval v := by
    simp only [FarCoverMargin.ctx2,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverMargin.covers2 v ok
  convert H using 1
  simp only [FarCoverMargin.target2,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem edge_cover_0 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (hx0 : c/10 ≤ x) (hz0 : z ≤ c/21) (hw0 : w ≤ c/21) :
    Represents FarCoverEdge.charts ⟨x,y,z,w,1,w⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverEdge.ctx0) : 0 ≤ f.eval v := by
    simp only [FarCoverEdge.ctx0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverEdge.covers0 v ok
  convert H using 1
  simp only [FarCoverEdge.target0,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

theorem edge_cover_1 {x y z w c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (mass : x+y+z+w=c)
    (hlo : 71/20 ≤ c) (hhi : c ≤ 193/50) (hx0 : c/10 ≤ x) (hz0 : z ≤ c/21) (hw0 : c/21 ≤ w) (hw1 : w ≤ c/10) :
    Represents FarCoverEdge.charts ⟨x,y,z,w,1,c/21⟩ := by
  let v : Fin 5 → ℝ := ![x/21,z/21,w/21,c/21,1/21]
  have ok (f : Form) (hf : f ∈ FarCoverEdge.ctx1) : 0 ≤ f.eval v := by
    simp only [FarCoverEdge.ctx1,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [v,Form.eval] <;> linarith
  have H := FarCoverEdge.covers1 v ok
  convert H using 1
  simp only [FarCoverEdge.target1,MassData.map,v,Form.eval]
  congr 1 <;> norm_num <;> linarith

end IntervalSpread.Certificate
end

/-! ## Far Family Cover -/
section
namespace IntervalSpread.FourFace.FarFamily
open Certificate

def catalogue : FarFamily → Array (MassData ChartRow)
  | .single => FarCoverSingle.charts
  | .margin => FarCoverMargin.charts
  | .edge => FarCoverEdge.charts
  | .cap => #[]

noncomputable def radius : FarFamily → ℝ → ℝ → ℝ → ℝ
  | .single,M,z,w => min z (min w (M/21))
  | .margin,M,z,w => min z (min w (M/21))
  | .edge,M,_,w => min w (M/21)
  | .cap,M,_,_ => M/21

def extraFactor : FarFamily → Bool
  | .cap => true
  | _ => false

theorem deficit_eq (f : FarFamily) (M b z w : ℝ) :
    f.deficit M b z w = (f.radius M z w)^2 * (if f.extraFactor then (93+52*(b))/111 else 1) := by
  cases f <;> simp [deficit,radius,extraFactor,mul_comm]

private theorem select_min {P : ℝ → Prop} (x y z : ℝ)
    (a : x≤y → x≤z → P x) (b : y≤x → y≤z → P y) (c : z≤x → z≤y → P z) :
    P (min x (min y z)) := by
  rcases le_total y z with hy|hz
  · rw [min_eq_left hy]
    rcases le_total x y with h|h
    · simpa only [min_eq_left h] using a h (h.trans hy)
    · simpa only [min_eq_right h] using b h hy
  · rw [min_eq_right hz]
    rcases le_total x z with h|h
    · simpa only [min_eq_left h] using a (h.trans hz) h
    · simpa only [min_eq_right h] using c h hz

theorem represents_radius (f : FarFamily) (ordinary : f ≠ .cap) {x y z w c : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (mass : x+y+z+w=c)
    (low : 71/20≤c) (high : c≤193/50) (guard : f.applies c x z w) :
    Represents f.catalogue ⟨x,y,z,w,1,f.radius c z w⟩ := by
  cases f with
  | single =>
    exact select_min (P := fun r => Represents FarCoverSingle.charts ⟨x,y,z,w,1,r⟩) z w (c/21)
      (single_cover_0 hx hy hz hw mass low high) (single_cover_1 hx hy hz hw mass low high)
      (single_cover_2 hx hy hz hw mass low high)
  | margin =>
    exact select_min (P := fun r => Represents FarCoverMargin.charts ⟨x,y,z,w,1,r⟩) z w (c/21)
      (margin_cover_0 hx hy hz hw mass low high) (margin_cover_1 hx hy hz hw mass low high)
      (margin_cover_2 hx hy hz hw mass low high)
  | edge =>
    rcases guard with ⟨a,b,d⟩
    rcases le_total w (c/21) with e|e
    · simpa only [radius,catalogue,min_eq_left e] using
        edge_cover_0 hx hy hz hw mass low high a b e
    · simpa only [radius,catalogue,min_eq_right e] using
        edge_cover_1 hx hy hz hw mass low high a b e d
  | cap => exact (ordinary rfl).elim

end IntervalSpread.FourFace.FarFamily
end

/-! ## Mid Static Bounds -/
section
namespace IntervalSpread.Certificate
open FourFace WordFlow NLA.Statements.SP08
noncomputable section

def FarChartConstants : Prop :=
  ∀ (f : FarFamily) (i : Fin f.catalogue.size) (v : Fin 4 → ℝ),
    (∀ k, 0≤v k) → 0≤farRow f.singleFace f.extraFactor f.catalogue[i] v

theorem normalized_constant {b : ℝ} (hb : 7/50 ≤ b) (hB : b ≤ 9/20) (checks : FarChartConstants)
    (f : FarFamily) (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+z+w=4-b) (guard : f.applies (4-b) x z w) :
    0 ≤ QuarticGap.shift0 (c1 f.singleFace x y z w b) (c2 f.singleFace x y z w b)
      (c3 f.singleFace x y z w b) (c4 f.singleFace x y z w b)
      (faceLevel (4-b) b (f.deficit (4-b) b z w)) := by
  have H : 0 ≤ farReal f.singleFace f.extraFactor x y z w 1 (f.radius (4-b) z w) := by
    by_cases ordinary : f = .cap
    · subst f
      exact ProductCap.cap_direct hb hB hy hz mass guard.1 guard.2.1 guard.2.2
    obtain ⟨i,l,hl,eq⟩ := f.represents_radius ordinary hx hy hz hw mass
      (by linarith) (by linarith) guard
    have cone := far_on_cone _ _ _ (checks f i) l hl
    rw [eq] at cone
    exact cone
  rw [farReal_normalized _ _ _ _ _ _ _ _ one_ne_zero] at H
  have hc : 4-b≠0 := by linarith
  have level : faceLevel (4-b) b (f.deficit (4-b) b z w) =
      4*(4-b) - (111/400)*b*(4-b)*(f.radius (4-b) z w)^2*(if f.extraFactor then (93+52*(b))/111 else 1) := by
    rw [faceLevel,FarFamily.deficit_eq]
    field_simp [hc]
    <;> ring
  rw [level]
  simp only [mass,mul_one,div_one,sub_sub_cancel,one_pow,ite_self] at H
  exact nonneg_of_mul_nonneg_right H (by positivity)

theorem bound_of_constant_charts {b : ℝ} (lb : 7/50 ≤ b) (ub : b ≤ 9/20)
    (checks : FarChartConstants) (f : FarFamily) {x y z w M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+z+w=M) (app : f.applies M x z w) :
    (spread (faceMatrix f.singleFace x y z w b))^2 ≤ faceLevel M b (f.deficit M b z w) := by
  have hM : 0 ≤ M := by linarith
  have hb : 0<b := by linarith
  rcases eq_or_lt_of_le hM with zero | pos
  · have ex : x=0 := by linarith
    have ey : y=0 := by linarith
    have ez : z=0 := by linarith
    have ew : w=0 := by linarith
    subst x; subst y; subst z; subst w; subst M
    have empty : faceMatrix f.singleFace 0 0 0 0 b = 0 := by
      cases f <;> ext i j <;> fin_cases i <;>
        simp [FarFamily.singleFace,faceMatrix,fiveQuotient,fiveMassVector,Matrix.zero_apply]
    rw [empty]
    cases f <;> simp [spread,faceLevel,FarFamily.deficit]
  · apply spread_sq_le_of_constant _ hx hy hz hw mass pos hb (by linarith)
      (face_level_quarter lb (by linarith) (deficit_le_short f hM (by linarith) hz hw))
    let q := (4-b)/M
    have qp : 0<q := div_pos (by linarith) pos
    have qm : q*M=4-b := div_mul_cancel₀ _ pos.ne'
    have hmass : q*x+q*y+q*z+q*w=4-b := by rw [←qm,←mass]; ring
    have H := normalized_constant lb ub checks f _ _ _ _ (mul_nonneg qp.le hx)
      (mul_nonneg qp.le hy) (mul_nonneg qp.le hz) (mul_nonneg qp.le hw)
      hmass (qm ▸ f.applies_scale qp.le app)
    rw [←qm, f.deficit_scale qp.le, faceLevel_scale,c1_mass_scale,c2_mass_scale,
      c3_mass_scale,c4_mass_scale] at H
    rw [QuarticGap.shift0_scale] at H
    exact nonneg_of_mul_nonneg_right H (pow_pos qp _)

end
end IntervalSpread.Certificate
end
