import IE25ThreeD.Edge
import IE25ThreeD.ResRow
import IE25ThreeD.DriftCost
/-! # Trigonometric carriers on the directed stencil -/

noncomputable section
namespace NLA.Statements.IE25ThreeD
open Filter Finset Real
open scoped Classical Topology

/-- Decomposition of carrier drift into symmetric cosine and antisymmetric sine terms. -/
def CarrierAt {h : ℝ} (p : Pt h) (g : Pt h → ℝ) :=
  ∃ r : ℝ, |r| ≤ 1 ∧ drift g p =
    (wY h p.val + wZ h p.val)*(1-cos (theta h/Real.sqrt 2))*g p +
    (wY h p.val - wZ h p.val)*sin (theta h/Real.sqrt 2)*r

/-- Carrier identities and transverse weight bounds on the ball. -/
def CarrierRows := ∀ {h : ℝ}, 0 < h → ∀ p : Pt h,
  CarrierAt p (fun q => cos (phase q)) ∧ CarrierAt p (fun q => sin (phase q)) ∧
  |wY h p.val + wZ h p.val| ≤ outMass p ∧
  (full p → outMass p = 3 ∧ wY h p.val = 1 ∧ wZ h p.val = 1)

variable {h K H : ℝ}

/-- A single modulated carrier has drift of order t¹⁸ times the envelope on full cells and λ times outgoing
mass on cut cells. -/
lemma component_drift (ht : 0 < root20 h) (ht1 : root20 h ≤ 1)
    (ht20 : root20 h^20 = h) (hK : 0 < K) (hH : 0 < H)
    (p : Pt h) (hn : ∀ q, 0 ≤ forward p q) (g : Pt h → ℝ)
    (hg : |g p| ≤ 1) (hl : ∀ q, 0 < forward p q → |g p-g q| ≤ theta h)
    (hg' : CarrierAt p g) (ha : |amp p| ≤ H*env p)
    (hd : ∀ q, 0 < forward p q → |amp p-amp q| ≤ H*lam h*env p)
    (hu : full p → |drift amp p + theta h ^ 2 / 2 * amp p| ≤ H*(h/δ h)*env p)
    (hvs : |wY h p.val+wZ h p.val| ≤ outMass p)
    (hf : full p → outMass p = 3 ∧ wY h p.val = 1 ∧ wZ h p.val = 1)
    (hv : |wY h p.val-wZ h p.val| ≤ K*outMass p*|v p|) (hw : |v p| ≤ 2*width h) :
    (full p → |drift (fun q => amp q * g q) p| ≤ (10+2*K)*H*root20 h^18*env p) ∧
    (¬full p → |drift (fun q => amp q * g q) p| ≤ (10+2*K)*H*lam h*outMass p) := by
  obtain ⟨r,hr,hg'⟩ := hg'
  have hp := drift_product hn g hl hd
  have he : 0 < env p := Real.exp_pos _
  have hs : 0 ≤ outMass p := sum_nonneg fun q _ => hn q
  have hl0 : 0 < lam h := by unfold lam; positivity
  have ht0 : 0 < theta h := by unfold theta; positivity
  have ht' : theta h ≤ 1 := pow_le_one₀ ht.le ht1
  have hex : h/δ h = root20 h^18 := by
    rw [div_eq_iff (by unfold δ; positivity),δ,← pow_add]
    exact ht20.symm
  constructor
  · intro hfull
    obtain ⟨hs3,hy,hz⟩ := hf hfull
    rw [hy,hz] at hg'
    have h1 : drift g p = 2*(1-cos (theta h/Real.sqrt 2))*g p := by rw [hg']; ring
    have h2 := hu hfull
    rw [hex] at h2
    rw [hs3] at hp
    have h3 := full_drift_est ht.le ht1 (by positivity) ha hg
      (h2.trans_eq (by ring)) h1 (hp.trans_eq (by unfold lam theta; ring))
    linarith only [h3,show 0 ≤ H*root20 h^18*env p by positivity,
      show 0 ≤ K*H*root20 h^18*env p by positivity]
  · intro _
    have h1 := cut_carrier ht0.le ht' hg hr hvs hv
    rw [← hg'] at h1
    have h2 : |drift amp p| ≤ outMass p*(H*lam h*env p) := by
      rw [drift_as_sum]
      exact drift_bound hn _ hd
    have h3 := h1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (mul_nonneg hK.le hs)) ht0.le))
    have h4 := cut_drift_est ht.le ht1 (by positivity) ha hg (h2.trans_eq (by unfold lam; ring))
      h3 hs (hp.trans_eq (by unfold lam theta; ring))
    have hev : env p ≤ 1 := by nlinarith [env_le p]
    apply h4.trans
    calc
      _ = (3+2*K)*H*lam h*outMass p*env p := by unfold lam; ring
      _ ≤ (3+2*K)*H*lam h*outMass p := mul_le_of_le_one_right (by positivity) hev
      _ ≤ _ := by gcongr; linarith

/-- The two carrier bounds and support give the paired local drift estimates. -/
theorem local_residual (base : TrialBasics) (geo : EdgeGeometry) (rows : CarrierRows)
    (hf : FacesPart) (ha : AmplitudePart) : LocalResidual := by
  obtain ⟨H,hH,hh'⟩ := ha
  obtain ⟨K,hK,hk⟩ := hf 20 (by norm_num)
  let D := (10+2*K)*H
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [basic_small,geo,hh',hk] with h hs hg hA hF
  obtain ⟨hh,hs⟩ := hs
  obtain ⟨ht,_,_,hn,_⟩ := base hh hs
  have ht0 : 0 < root20 h := Real.rpow_pos_of_pos hh _
  have ht1 : root20 h ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  intro p
  obtain ⟨hb,_,hd,hu,hz⟩ := hA p
  obtain ⟨hC,hS,hvs,hfull⟩ := rows hh p
  have hoff (hw : ¬window p) := (off_window hn (hz hw)).2
  refine ⟨hoff,?_⟩
  by_cases hw : window p
  · have hv := (hF p hw.1).2.2.2
    have hm := component_drift ht0 ht1 ht hK hH p (hn p)
    have h1 := hm (fun q => cos (phase q)) (abs_cos_le_one _)
      (fun q hq => (abs_cos_sub_cos_le _ _).trans (hg.1 p q hq)) hC hb hd hu hvs hfull hv hw.2.2.2
    have h2 := hm (fun q => sin (phase q)) (abs_sin_le_one _)
      (fun q hq => (abs_sin_sub_sin_le _ _).trans (hg.1 p q hq)) hS hb hd hu hvs hfull hv hw.2.2.2
    constructor
    · intro hpf
      refine ⟨?_,(hfull hpf).1⟩
      have a := pow_le_pow_left₀ (abs_nonneg _) (h1.1 hpf) 2
      have b := pow_le_pow_left₀ (abs_nonneg _) (h2.1 hpf) 2
      rw [sq_abs] at a b
      exact (add_le_add a b).trans_eq (by unfold D; ring)
    · intro hpf
      have a := pow_le_pow_left₀ (abs_nonneg _) (h1.2 hpf) 2
      have b := pow_le_pow_left₀ (abs_nonneg _) (h2.2 hpf) 2
      rw [sq_abs] at a b
      exact (add_le_add a b).trans_eq (by unfold D; ring)
  · rw [hoff hw]
    exact ⟨fun hpf => ⟨by positivity,(hfull hpf).1⟩,fun _ => by positivity⟩

end NLA.Statements.IE25ThreeD
end

