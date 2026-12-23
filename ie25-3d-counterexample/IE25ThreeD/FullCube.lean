import IE25ThreeD.FaceGeom
/-! # Unit weights away from the boundary -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open MeasureTheory
variable {h : ℝ}

/-- A face contained in the open ball has fraction one. -/
lemma face_full (hh : 0 < h) {x y z : ℝ}
    (hf : ∀ a ∈ seg x h, ∀ b ∈ seg z h, a^2+b^2+(y+h/2)^2 < 1) :
    frac h x z y = 1 := by
  have he : patch h x z y = seg x h ×ˢ seg z h :=
    Set.Subset.antisymm (fun _ hp => ⟨hp.1,hp.2.1⟩)
      (fun p hp => ⟨hp.1,hp.2,hf _ hp.1 _ hp.2⟩)
  rw [frac,he,seg,seg,rect_area (by linarith) (by linarith),div_eq_iff (by positivity)]
  ring

/-- Every face of a full cube has unit fraction. -/
lemma six_full (hh : 0 < h) (p : Pt h) (hp : full p) :
    frac h ((p.val.2.1:ℝ)*h) ((p.val.2.2:ℝ)*h) (((p.val.1:ℝ)*h)) = 1 ∧
    frac h ((p.val.1:ℝ)*h) ((p.val.2.2:ℝ)*h) (((p.val.2.1:ℝ)*h)) = 1 ∧
    frac h ((p.val.1:ℝ)*h) ((p.val.2.1:ℝ)*h) (((p.val.2.2:ℝ)*h)) = 1 ∧
    frac h ((p.val.2.1:ℝ)*h) ((p.val.2.2:ℝ)*h) (((p.val.1:ℝ)*h)-h) = 1 ∧
    frac h ((p.val.1:ℝ)*h) ((p.val.2.2:ℝ)*h) (((p.val.2.1:ℝ)*h)-h) = 1 ∧
    frac h ((p.val.1:ℝ)*h) ((p.val.2.1:ℝ)*h) (((p.val.2.2:ℝ)*h)-h) = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply face_full hh
    intro a ha b hb
    have he : (((p.val.1:ℝ)*h)+h/2,a,b) ∈ cell h p.val :=
      ⟨⟨by linarith,by linarith⟩,ha,hb⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith
  · apply face_full hh
    intro a ha b hb
    have he : (a,((p.val.2.1:ℝ)*h)+h/2,b) ∈ cell h p.val :=
      ⟨ha,⟨by linarith,by linarith⟩,hb⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith
  · apply face_full hh
    intro a ha b hb
    have he : (a,b,((p.val.2.2:ℝ)*h)+h/2) ∈ cell h p.val :=
      ⟨ha,hb,⟨by linarith,by linarith⟩⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith
  · apply face_full hh
    intro a ha b hb
    have he : (((p.val.1:ℝ)*h)-h+h/2,a,b) ∈ cell h p.val :=
      ⟨⟨by linarith,by linarith⟩,ha,hb⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith
  · apply face_full hh
    intro a ha b hb
    have he : (a,((p.val.2.1:ℝ)*h)-h+h/2,b) ∈ cell h p.val :=
      ⟨ha,⟨by linarith,by linarith⟩,hb⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith
  · apply face_full hh
    intro a ha b hb
    have he : (a,b,((p.val.2.2:ℝ)*h)-h+h/2) ∈ cell h p.val :=
      ⟨ha,hb,⟨by linarith,by linarith⟩⟩
    have hb' := hp he
    simp only [Ball,Set.mem_ofPred_eq] at hb'
    linarith

/-- The increase in a squared coordinate within a small cell is bounded in terms of the mesh. -/
lemma full_coord {a b : ℝ} (hh : 0 < h) (hs : h < 1/10000)
    (ha : a^2 ≤ 1) (hb : b ∈ seg a h) : b^2 ≤ a^2+3*h := by
  have h1 : |b-a| ≤ h/2 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h2 : |b+a| ≤ 6 := by
    have ha' : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2]
  have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hm
  linarith [(abs_le.mp hm).2]

/-- A radial margin of more than 9h suffices for a full cube. -/
lemma full_inside (hh : 0 < h) (hs : h < 1/10000) (p : Pt h)
    (hr : ((p.val.1:ℝ)*h)^2+((p.val.2.1:ℝ)*h)^2+((p.val.2.2:ℝ)*h)^2+9*h < 1) : full p := by
  have h1 := sq_nonneg ((p.val.1:ℝ)*h)
  have h2 := sq_nonneg ((p.val.2.1:ℝ)*h)
  have h3 := sq_nonneg ((p.val.2.2:ℝ)*h)
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc⟩
  have ax := full_coord hh hs (by linarith) ha
  have ay := full_coord hh hs (by linarith) hb
  have az := full_coord hh hs (by linarith) hc
  change a^2+b^2+c^2 < 1
  dsimp only at ax ay az
  linarith

end NLA.Statements.IE25ThreeD
end
