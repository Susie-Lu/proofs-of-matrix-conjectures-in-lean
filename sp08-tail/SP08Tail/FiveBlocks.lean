import SP08Tail.Certificates

/-!
The five-block reduction: the near-regime mask `nearMaskAt` and its soundness, the centered comparison,
the short chart data and the rounding loss, ending in the five-band bound.
-/

-- module NearMask
section
namespace IntervalSpread.Certificate
open Expression

def nearMaskAt (e : Expression) (h : ℕ) (W : Fin 4 → ℕ) : Bool :=
  let k := e.majorant.log2/2+2
  let n := weightedDeg W e/2+1
  decide (e.degree≤h ∧ 0<k ∧ e.majorant<2^(2*k-1) ∧ weightedDeg W e<2*n) &&
    twoScalarMask e W k n

theorem nearMaskAt_sound {e : Expression} {h : ℕ} {W : Fin 4 → ℕ} (sep : Separates W h)
    (ok : nearMaskAt e h W=true) (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ e.value v := by
  obtain ⟨bounds,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨deg,pos,size,len⟩ := of_decide_eq_true bounds
  exact twoScalar_sound sep deg pos size len pass v hv

def nearMask (e : Expression) : Bool := 
  if e.degree ≤ 9 then nearMaskAt e 9 ![1,45,306,323] else
  if e.degree ≤ 11 then nearMaskAt e 11 ![1,40,477,532] else
  if e.degree ≤ 13 then nearMaskAt e 13 ![1,78,795,840] else
  if e.degree ≤ 15 then nearMaskAt e 15 ![1,73,1164,1257] else
  nearMaskAt e 21 ![1,297,3054,3212]

theorem nearMask_sound {e : Expression} (ok : nearMask e=true) (v : Fin 4 → ℝ)
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ e.value v := by
  unfold nearMask at ok
  split at ok
  · exact nearMaskAt_sound four_sep_9 ok v hv
  split at ok
  · exact nearMaskAt_sound four_sep_11 ok v hv
  split at ok
  · exact nearMaskAt_sound four_sep_13 ok v hv
  split at ok
  · exact nearMaskAt_sound four_sep_15 ok v hv
  exact nearMaskAt_sound four_sep_21 ok v hv

def nearSigned (z : ℤ) : Expression :=
  if z<0 then -Expression.number z.natAbs else Expression.number z.natAbs

end IntervalSpread.Certificate
end

-- module CenteredMask
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix SP08
noncomputable section

private theorem edge_lower (p z w : ℝ) :
    -(|p|+|z|+|w|)^2 ≤ 3*((p+w)^2+2*z*w) := by
  have pw : -(|p| * |w|) ≤ p*w := by rw [←abs_mul]; exact neg_abs_le _
  have zw : -(|z| * |w|) ≤ z*w := by rw [←abs_mul]; exact neg_abs_le _
  nlinarith only [sq_nonneg (|p|+|z|-2*|w|), sq_abs p, sq_abs w, sq_nonneg p, pw, zw]

theorem fiveLow_lower {e : Fin 6 → ℝ} (he : ∀ i, 0≤e i) (hu : normSq e=1)
    (r : Fin 6 → ℝ) : -normSq r/3 ≤ quadratic (fiveLow e) r := by
  let a := fun i => |r i|
  have hcs : (e ⬝ᵥ a)^2 ≤ normSq r := by
    have ha : normSq a=normSq r := by simp [normSq_eq,a]
    simpa only [hu,ha,one_mul] using Five.dot_sq_le e a
  let f := fun i => e i * r i
  have h : |f 2|+|f 3|+|f 4| ≤ e ⬝ᵥ a := by
    norm_num [f,abs_mul,abs_of_nonneg (he _),dotProduct,Fin.sum_univ_succ,a]
    linarith [mul_nonneg (he 0) (abs_nonneg (r 0)),mul_nonneg (he 1) (abs_nonneg (r 1)),
      mul_nonneg (he 5) (abs_nonneg (r 5))]
  have hh := (pow_le_pow_left₀ (by positivity) h 2).trans hcs
  have eq : quadratic (fiveLow e) r = f 0^2+(f 2+f 4)^2+2*f 3*f 4 := by
    norm_num [quadratic,dotProduct,mulVec,Fin.sum_univ_succ,fiveLow,fiveMask,f]
    ring
  rw [eq]
  linarith only [hh,edge_lower (f 2) (f 3) (f 4),sq_nonneg (f 0)]

theorem fiveLow_centered {e : Fin 6 → ℝ} (he : ∀ i, 0≤e i) (hu : normSq e=1) :
    (∀ r, e ⬝ᵥ r=0 → quadratic (fiveLow e) r ≤ normSq r/2) ∧
    normSq (fiveLow e *ᵥ e-quadratic (fiveLow e) e • e) ≤ 1/4 := by
  let H := fiveLow e
  let K := vecMulVec e e - (2:ℝ) • H
  have dom : ∀ i j, |K i j| ≤ e i * e j := by
    intro i j
    change |e i*e j-2*(e i*fiveMask i j*e j)| ≤ e i*e j
    unfold fiveMask
    split <;> rw [abs_le] <;> constructor <;> nlinarith only [mul_nonneg (he i) (he j)]
  have con := Five.weighted_contraction he hu dom
  constructor
  · intro r hr
    have h := (abs_le.mp (Five.quadratic_abs_le con r)).1
    simp only [K,quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,hr] at h
    change quadratic H r ≤ _
    unfold quadratic
    linarith
  · have h := con e
    rw [hu] at h
    have id : normSq (K *ᵥ e) = 1 - 4*quadratic H e + 4*normSq (H *ᵥ e) := by
      simp only [K,quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
        op_smul_eq_smul,normSq,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,dotProduct_comm (H *ᵥ e) e,show e ⬝ᵥ e=1 from hu]
      ring
    rw [Five.variance_eq _ _ hu]
    change normSq (H *ᵥ e)-(quadratic H e)^2 ≤ _
    nlinarith only [h,id,sq_nonneg (quadratic H e-1/2)]

end
end IntervalSpread
end

-- module CenteredComparison
section
namespace IntervalSpread.Five
open Matrix SP08 NLA.Statements.SP08
noncomputable section
theorem top_centered {b m C s V D W γ c : ℝ} (hb : 0<b) (hsmall : 0<1-c*b)
    (hγ : 1/(1-c*b)  ≤  γ) (hs : 0 ≤ s) (hV : 0 ≤ V) (hD : D ≤ c-1/3)
    (hn : m^2+s=1) (hc : C^2  ≤  V*s) (hw : -s/3  ≤  W) :
    (1-b*D)*m^2-2*b*m*C-b*W  ≤  1-b*D+γ*b^2*V := by
  have h := top_young (b:=b) (m:=m) hsmall hs hV hc
  have hden : 0  ≤  1/(1-c*b) := by positivity
  have hf : b^2*m^2*V/(1-c*b)  ≤  γ*b^2*V := by
    calc b^2*m^2*V/(1-c*b) = (1/(1-c*b))*(b^2*V)*m^2 := by ring
         _  ≤  (1/(1-c*b))*(b^2*V)*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _  ≤  γ*b^2*V := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hγ (mul_nonneg (sq_nonneg b) hV)
  nlinarith only [h,hf,hn,mul_nonneg (mul_nonneg hb.le hs) (sub_nonneg.mpr hD),
    mul_le_mul_of_nonneg_left hw hb.le,congrArg (fun u : ℝ => b*D*u) hn]

theorem spread_of_centered_tests {n : ℕ} (hn : 0<n)
    {A H : Matrix (Fin n) (Fin n) ℝ} {e : Fin n → ℝ} (ha : A.IsSymm) (hh : H.IsSymm)
    (hu : normSq e=1) {b B γ d₀ d₁ c : ℝ} (hb : 0<b) (hB : b≤B)
    (hsmall : 0<1-c*b) (hγ : 1/(1-c*b) ≤ γ)
    (hform : ∀ u, quadratic A u = (e ⬝ᵥ u)^2-b*quadratic H u)
    (hD : quadratic H e ≤ c-1/3) (hT : quadratic H e ≤ d₀+b*d₁)
    (hlower : ∀ r, -normSq r/3 ≤ quadratic H r)
    (h₀ : ∀ r, e ⬝ᵥ r=0 → quadratic H r ≤ d₀*normSq r)
    (h₁ : ∀ r, e ⬝ᵥ r=0 → quadratic H r+B*(r ⬝ᵥ H *ᵥ e)^2 ≤ (d₀+B*d₁)*normSq r) :
    spread A ≤ 1-b*quadratic H e+γ*b^2*normSq (H *ᵥ e-quadratic H e • e)+b*(d₀+b*d₁) := by
  have bounds (u : Fin n → ℝ) (hnorm : normSq u=1) :
      -b*(d₀+b*d₁) ≤ quadratic A u ∧
      quadratic A u ≤ 1-b*quadratic H e+γ*b^2*normSq (H *ᵥ e-quadratic H e • e) := by
    let m := e ⬝ᵥ u
    let r := u-m • e
    have hr : e ⬝ᵥ r=0 := by
      change e ⬝ᵥ (u-m • e)=0
      rw [dotProduct_sub,dotProduct_smul,show e ⬝ᵥ e=1 from hu,smul_eq_mul,mul_one]
      exact sub_self _
    have hu' : u=m • e+r := (add_sub_cancel _ _).symm
    have hnorm' : m^2+normSq r=1 := by
      convert hnorm using 1
      conv_rhs => rw [hu']
      simp only [normSq,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,hr,dotProduct_comm r e,show e ⬝ᵥ e=1 from hu]
      ring
    have hquad : quadratic H u =
        m^2*quadratic H e+2*m*(r ⬝ᵥ H *ᵥ e)+quadratic H r := by
      conv_lhs => rw [hu']
      simp only [quadratic,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
        smul_dotProduct,dotProduct_smul,smul_eq_mul,
        hh.dotProduct_mulVec_comm (x:=e) (y:=r)]
      ring
    have eq : quadratic A u=(1-b*quadratic H e)*m^2-2*b*m*(r ⬝ᵥ H *ᵥ e)-b*quadratic H r := by
      rw [hform,hquad]
      change m^2-_=_
      ring
    rw [eq]
    exact ⟨bottom_rayleigh hb.le hT hnorm' (interpolate hb.le hB (h₀ r hr) (h₁ r hr)),
      top_centered hb hsmall hγ (normSq_nonneg r) (normSq_nonneg _) hD hnorm' (perp_cross hr) (hlower r)⟩
  obtain ⟨hlo,hhi⟩ := spectrum_extremes hn (show A.IsHermitian from ha)
  obtain ⟨u,hu',heu⟩ := unit_eigenvector (show A.IsHermitian from ha) hhi
  obtain ⟨v,hv,hev⟩ := unit_eigenvector (show A.IsHermitian from ha) hlo
  have hU := (bounds u hu').2
  have hL := (bounds v hv).1
  rw [quadratic_eigen heu,hu',mul_one] at hU
  rw [quadratic_eigen hev,hv,mul_one] at hL
  unfold spread
  linarith only [hU,hL]

end
end IntervalSpread.Five
end

-- module ShortData
section
namespace IntervalSpread
noncomputable def shortThreshold (x p z w d t : ℝ) :=
  fiveDensity x p z w+1/8-501/1000*d^2+t*(3/128-111732/100000*fiveVariance x p z w)

namespace Certificate.Short
set_option maxHeartbeats 2000000
open Expression Filter

def shortData {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] [HPow R ℕ R]
    (c : ℕ → R) (m : MassData R) (hi : Bool) : QuarticData R :=
  let x := m.x
  let y := m.y
  let p := m.p
  let z := m.z
  let w := m.w
  let n := x+y+p+z+w
  let gap2 := m.gap^(2:ℕ)
  let density := x^(2:ℕ)+(p+w)^(2:ℕ)+c 2*w*z
  let g1 := -c 2*p*x-p*y-p*z-c 2*w*x-w*y+w*z-x*y-x*z
  let g2 := -p*w*z+p*x*y+p*x*z+w*x*y-c 2*w*x*z-w*y*z
  let g3 := w*z*(c 2*p*x+p*y+x*y)
  let g4 := -p*w*x*y*z
  let T := c 400000*density+c 50000*n^(2:ℕ)-c 200400*gap2
  let den := c 400000*n
  if hi then
    let b := c 7
    let n2 := n^(2:ℕ)
    let n4 := c 50*n^(2:ℕ)
    let v := (x^(3:ℕ)+p*(p+w)^(2:ℕ)+z*w^(2:ℕ)+w*(p+z+w)^(2:ℕ))*n-density^(2:ℕ)
    ⟨c 50*n^(3:ℕ), n4*g1+b*(n2*(p*x+w*x-w*z)-n*g2+density*g1),
     n4*g2+b*(n2*w*z*(p+x)-n*g3+density*g2),n4*g3+b*(-n2*p*w*x*z-n*g4+density*g3),
     n4*g4+b*(density*g4),T*n4+b*(c 9375*n^(4:ℕ)-c 446928*v),den*n4⟩
  else ⟨n,g1,g2,g3,g4,T,den⟩

/-- Remove g0 from the shifted polynomial using den=400000*g0. -/
def reduced {R : Type*} [Add R] [Mul R] [HPow R ℕ R] (c : ℕ → R) (g : QuarticData R)
    (j : Fin 4) : R :=
  let T := g.top
  let D := g.den
  let q := c 400000
  match j.val with
  | 0 => (((T+g.g1*q)*T+g.g2*q*D)*T+g.g3*q*D^(2:ℕ))*T+g.g4*q*D^(3:ℕ)
  | 1 => ((c 4*T+c 3*g.g1*q)*T+c 2*g.g2*q*D)*T+g.g3*q*D^(2:ℕ)
  | 2 => (c 6*T+c 3*g.g1*q)*T+g.g2*q*D
  | _ => c 4*T+g.g1*q

theorem reduced_eq (g : QuarticData ℝ) (h : g.den=400000*g.g0) (j : Fin 4) :
    shifted Nat.cast g j=g.g0*reduced Nat.cast g j := by
  fin_cases j <;> norm_num [shifted,reduced,h] <;> ring

def shortExpr (rows : MassData ChartRow) (hi : Bool) (j : Fin 4) : Expression :=
  reduced Expression.number (shortData Expression.number (rows.map (ChartRow.affine .variableAt)) hi) j

noncomputable section
theorem shortExpr_real (rows : MassData ChartRow) (hi : Bool) (j : Fin 4) (v : Fin 4 → ℝ) :
    (shortExpr rows hi j).value v =
    reduced Nat.cast (shortData Nat.cast (rows.map (ChartRow.atPoint v)) hi) j := by
  cases hi <;> fin_cases j <;>
    simp only [shortExpr,reduced,shortData,MassData.map,value_add,value_sub,
      value_pow,row_value,Expression.value,Bool.false_eq_true,ite_false,ite_true]

def endpointValue (hi : Bool) (_d : ℝ) : ℝ := if hi then 7/50 else 0

theorem scaled_chart_algebra {x y p z w : ℝ} (h : x+y+p+z+w=1) (m d : ℝ) (hi : Bool) :
    let g := shortData Nat.cast (scaledData m x y p z w d) hi
    let t := endpointValue hi d
    g.g0 = (if hi then 50*m^3 else m) ∧
    g.den = (if hi then 20000000*m^3 else 400000*m) ∧
    g.top=g.den*(m*shortThreshold x p z w d t) ∧
    ∀ l, g.atRoot (m*l)=(if hi then 50*m^7 else m^5)*Five.endpointQuartic l x y p z w t := by
  have mass : m*x+m*y+m*p+m*z+m*w=m := by
    simp only [←mul_add,h,mul_one]
  have iso : y=1-x-p-z-w := by linarith only [h]
  cases hi <;>
    simp only [shortData,scaledData,endpointValue,QuarticData.atRoot,Bool.false_eq_true,
      ite_true,ite_false,mass] <;>
    refine ⟨by trivial,by first | trivial | (norm_num; ring),?_,?_⟩
  all_goals try intro l
  all_goals simp only [shortThreshold,Five.endpointQuartic,Five.baseG,Five.baseF,Five.baseCubic,
    fiveDensity,fiveVariance,iso]
  all_goals (push_cast; ring)

/-- The chart tests give positivity for every positive spectral increment. -/
theorem normalized_chart_positive {x y p z w d m : ℝ} (h : x+y+p+z+w=1)
    (hm : 0 < m) (hi : Bool) (u : ℝ) (hu : 0 < u)
    (test : ∀ j, 0 ≤ shifted Nat.cast (shortData Nat.cast (scaledData m x y p z w d) hi) j) :
    0 < Five.endpointQuartic (shortThreshold x p z w d (endpointValue hi d)+u) x y p z w
        (endpointValue hi d) := by
  obtain ⟨hg,hd,ht,hq⟩ := scaled_chart_algebra h m d hi
  have hg' : 0<(shortData Nat.cast (scaledData m x y p z w d) hi).g0 := by rw [hg]; split <;> positivity
  have hd' : 0<(shortData Nat.cast (scaledData m x y p z w d) hi).den := by rw [hd]; split <;> positivity
  have pos := shifted_positive ht hg' hd' (mul_pos hm hu) test
  rw [←mul_add,hq] at pos
  exact pos_of_mul_pos_right pos (by split <;> positivity)

end
noncomputable section
def nearScaledQuartic (c : ℝ) (hi : Bool) (g : QuarticData ℝ) : QuarticData ℝ :=
  let k : ℕ := if hi then 3 else 1
  ⟨c^k*g.g0,c^(k+1)*g.g1,c^(k+2)*g.g2,c^(k+3)*g.g3,c^(k+4)*g.g4,
   c^(k+1)*g.top,c^k*g.den⟩

theorem near_chart_scale_data (c : ℝ) (m : MassData ℝ) (hi : Bool) :
    shortData Nat.cast (m.map (c*·)) hi = nearScaledQuartic c hi (shortData Nat.cast m hi) := by
  cases hi <;> simp only [shortData,MassData.map,nearScaledQuartic,Bool.false_eq_true,ite_true,ite_false]
  all_goals congr 1 <;> ring

theorem near_chart_scale_shift (c : ℝ) (m : MassData ℝ) (hi : Bool) (j : Fin 4) :
    shifted Nat.cast (shortData Nat.cast (m.map (c*·)) hi) j =
      c^(if hi then 19-4*j.val else 9-2*j.val) * shifted Nat.cast (shortData Nat.cast m hi) j := by
  rw [near_chart_scale_data]
  generalize shortData Nat.cast m hi = g
  cases hi <;> fin_cases j <;> norm_num [nearScaledQuartic,shifted] <;> ring

private theorem nearDeform_affine (s : FiveTuple ℝ) (r : ChartRow) {t : ℝ} (h : 0 < s.a+t) :
    (1/(s.a+t))*r.nearDeform s t =
      r.atPoint ![s.b/(s.a+t),s.c/(s.a+t),s.d/(s.a+t),s.e/(s.a+t)] := by
  simp [ChartRow.nearDeform,ChartRow.hom,ChartRow.atPoint]
  field_simp
  ring

theorem near_chart_closed {rows : MassData ChartRow} {s : FiveTuple ℝ} (hw : ConeWeights s)
    (hi : Bool) (j : Fin 4)
    (hp : ∀ v : Fin 4 → ℝ, (∀ i, 0 ≤ v i) →
      0 ≤ shifted Nat.cast (shortData Nat.cast (rows.map (ChartRow.atPoint v)) hi) j) :
    0 ≤ shifted Nat.cast (shortData Nat.cast (rows.map (ChartRow.hom s)) hi) j := by
  let f (t : ℝ) := rows.map (fun r => r.nearDeform s t)
  let g (t : ℝ) := shifted Nat.cast (shortData Nat.cast (f t) hi) j
  have h0 : f 0=rows.map (ChartRow.hom s) := by simp [f,MassData.map,ChartRow.nearDeform]
  have hp' (t : ℝ) (h : 0<t) : 0 ≤ g t := by
    have q := add_pos_of_nonneg_of_pos hw.1 h
    let v : Fin 4 → ℝ := ![s.b/(s.a+t),s.c/(s.a+t),s.d/(s.a+t),s.e/(s.a+t)]
    have hv : ∀ i, 0 ≤ v i := by
      obtain ⟨ha,hb,hc,hd,he⟩ := hw
      intro i; fin_cases i <;> simp [v] <;> positivity
    have eq : (f t).map ((1/(s.a+t))*·)=rows.map (ChartRow.atPoint v) := by
      simp only [f,MassData.map,nearDeform_affine s _ q,v]
    have p := hp v hv
    rw [←eq,near_chart_scale_shift] at p
    exact (mul_nonneg_iff_of_pos_left (pow_pos (one_div_pos.mpr q) _)).mp p
  have hc (r : ChartRow) : Continuous (r.nearDeform s) := by unfold ChartRow.nearDeform; fun_prop
  have cont : Continuous g := by
    cases hi <;> fin_cases j <;> norm_num [g,f,shortData,shifted,MassData.map] <;>
      fun_prop (disch := assumption)
  rw [←h0]
  change 0 ≤ g 0
  apply ge_of_tendsto (cont.continuousAt.mono_left (nhdsWithin_le_nhds :
    nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0))
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hp' t ht)

end
theorem sep8 : Separates ![1,36,219,229] 8 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
theorem sep12 : Separates ![1,44,590,660] 12 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)
theorem sep16 : Separates ![1,69,1331,1483] 16 :=
  fourPair_sound (by decide) (by unfold FourPairOK; decide +kernel)

def smallMask (e : Expression) : Bool :=
  if e.degree ≤ 8 then nearMaskAt e 8 ![1,36,219,229] else
  if e.degree ≤ 12 then nearMaskAt e 12 ![1,44,590,660] else
  nearMaskAt e 16 ![1,69,1331,1483]

theorem smallMask_sound {e : Expression} (ok : smallMask e=true) (v : Fin 4 → ℝ)
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ e.value v := by
  unfold smallMask at ok
  split at ok
  · exact nearMaskAt_sound sep8 ok v hv
  split at ok
  · exact nearMaskAt_sound sep12 ok v hv
  exact nearMaskAt_sound sep16 ok v hv

def pass (hi : Bool) (m : MassData ChartRow) : Bool :=
  smallMask (shortExpr m hi 0) && smallMask (shortExpr m hi 1) &&
    smallMask (shortExpr m hi 2) && smallMask (shortExpr m hi 3)

theorem pass_sound (hi : Bool) (m : MassData ChartRow) (ok : pass hi m=true) (j : Fin 4)
    (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ shifted Nat.cast (shortData Nat.cast (m.map (ChartRow.atPoint v)) hi) j := by
  simp only [pass,Bool.and_eq_true] at ok
  let g := shortData Nat.cast (m.map (ChartRow.atPoint v)) hi
  have h : g.den=400000*g.g0 := by
    cases hi <;> norm_num [g,shortData] <;> ring
  have hn (a : ChartRow) : 0 ≤ a.atPoint v := by
    unfold ChartRow.atPoint
    have hvx := hv 0
    have hvy := hv 1
    have hvz := hv 2
    have hvw := hv 3
    positivity
  have hg : 0 ≤ g.g0 := by
    have hx := hn m.x
    have hy := hn m.y
    have hp := hn m.p
    have hz := hn m.z
    have hw := hn m.w
    cases hi <;> norm_num [g,shortData,MassData.map] <;> positivity
  rw [reduced_eq _ h]
  apply mul_nonneg hg
  rw [←shortExpr_real]
  fin_cases j
  · exact smallMask_sound ok.1.1.1 v hv
  · exact smallMask_sound ok.1.1.2 v hv
  · exact smallMask_sound ok.1.2 v hv
  · exact smallMask_sound ok.2 v hv

end Certificate.Short
open Matrix SP08 NLA.Statements.SP08

theorem five_complement {e : Fin 6 → ℝ} (he : ∀ i, 0≤e i) (hu : normSq e=1)
    (r : Fin 6 → ℝ) (hr : e ⬝ᵥ r=0) :
    quadratic (fiveLow e) r+(r ⬝ᵥ fiveLow e *ᵥ e)^2 ≤ normSq r/2 := by
  let H := fiveLow e
  let K := vecMulVec e e - (2:ℝ) • H
  have dom : ∀ i j, |K i j| ≤ e i*e j := by
    intro i j
    change |e i*e j-2*(e i*fiveMask i j*e j)| ≤ e i*e j
    unfold fiveMask
    split <;> rw [abs_le] <;> constructor <;> nlinarith only [mul_nonneg (he i) (he j)]
  have con := Five.weighted_contraction he hu dom r
  have cs := Five.dot_sq_le e (r+K *ᵥ r)
  rw [hu] at cs
  have id : normSq (r+K *ᵥ r) = normSq r+2*quadratic K r+normSq (K *ᵥ r) := by
    simp only [normSq,quadratic,add_dotProduct,dotProduct_add,dotProduct_comm (K *ᵥ r) r]
    ring
  have q : quadratic K r = -2*quadratic H r := by
    simp only [K,quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,hr]
    ring
  have hsym : e ⬝ᵥ H *ᵥ r = r ⬝ᵥ H *ᵥ e := (fiveLow_symm e).dotProduct_mulVec_comm
  have eq : e ⬝ᵥ (r+K *ᵥ r) = -2*(r ⬝ᵥ H *ᵥ e) := by
    simp only [K,Matrix.sub_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,hr,hsym]
    ring
  rw [eq,id,q] at cs
  change quadratic H r+(r ⬝ᵥ H *ᵥ e)^2 ≤ _
  nlinarith only [con,cs]

end IntervalSpread
end

-- module RoundingLoss
section
open NLA.Statements.SP08

theorem IntervalSpread.best_rounding_loss {n k : ℕ} {b : ℝ} (hn : 2 ≤ n)
    (hb : 0 < b) (hu : b < 1) (hk : IsBestSize n k (1-b)) :
    4*(n:ℝ)^2/(4-b) - b*(4-b)/4 ≤ candSq n k (1-b) := by
  have hc : 0 < 4-b := by linarith
  have near := (IntervalSpread.best_iff_nearest (show -1 < 1-b by linarith)
      (show 1-b < 1 by linarith) hn hk.1).mp hk
  rw [show (3:ℝ)+(1-b)=4-b by ring] at near
  have hsq := mul_self_le_mul_self (abs_nonneg _) near
  rw [←pow_two (abs _), sq_abs] at hsq
  have id : candSq n k (1-b) = 4*(n:ℝ)^2/(4-b)-b*(4-b)*((k:ℝ)-n/(4-b))^2 := by
    unfold candSq
    field_simp
    ring
  rw [id]
  nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_pos hb hc).le]

theorem IntervalSpread.best_taylor_loss {n k : ℕ} {b : ℝ} (hn : 2 ≤ n)
    (hb : 0 < b) (hu : b < 1) (hk : IsBestSize n k (1-b)) :
    2*(n:ℝ)*((n:ℝ)*(1+b/8+3*b^2/128)-Real.sqrt (candSq n k (1-b))) ≤ b := by
  let R := Real.sqrt (candSq n k (1-b))
  let U := (n:ℝ)*(1+b/8+3*b^2/128)
  have hc : 0 < 4-b := by linarith
  have npos : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have v := hk.2 0 (Nat.zero_le n)
  have hq : (n:ℝ)^2 ≤ candSq n k (1-b) := by simpa [candSq] using v
  have hr2 : R^2 = candSq n k (1-b) := Real.sq_sqrt ((sq_nonneg _).trans hq)
  have hr : (n:ℝ) ≤ R := by
    calc (n:ℝ) = Real.sqrt ((n:ℝ)^2) := (Real.sqrt_sq npos).symm
         _ ≤ R := Real.sqrt_le_sqrt hq
  have he : 4-(4-b)*(1+b/8+3*b^2/128)^2 = b^3*(9*b^2+60*b+640)/16384 := by ring
  have hp : (1+b/8+3*b^2/128)^2 ≤ 4/(4-b) := by
    apply (le_div_iff₀ hc).2
    have hh : 0 ≤ b^3*(9*b^2+60*b+640)/16384 := by positivity
    linarith only [he,hh,mul_comm (4-b) ((1+b/8+3*b^2/128)^2)]
  have hU : U^2 ≤ 4*(n:ℝ)^2/(4-b) := by
    dsimp [U]
    rw [mul_pow]
    calc (n:ℝ)^2*(1+b/8+3*b^2/128)^2 ≤ (n:ℝ)^2*(4/(4-b)) :=
           mul_le_mul_of_nonneg_left hp (sq_nonneg _)
         _ = _ := by ring
  have hround := IntervalSpread.best_rounding_loss hn hb hu hk
  have hUn : (n:ℝ) ≤ U := by
    dsimp [U]
    nlinarith only [mul_nonneg npos (show 0 ≤ b/8+3*b^2/128 by positivity)]
  change 2*(n:ℝ)*(U-R) ≤ b
  by_cases pos : 0 ≤ U-R
  · nlinarith only [mul_nonneg pos (show 0 ≤ U+R-2*(n:ℝ) by linarith),hU,hround,hr2,sq_nonneg b]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge pos)).trans hb.le

theorem IntervalSpread.five_rounding_strict {n k : ℕ} {b d s : ℝ} (hn : 2 ≤ n)
    (hb : 0 < b) (hu : b < 1) (hk : IsBestSize n k (1-b))
    (hd : 1 ≤ (n:ℝ)*d)
    (hs : s ≤ (n:ℝ)*(1+b/8+3*b^2/128 - 501/1000*b*d^2)) :
    s < Real.sqrt (candSq n k (1-b)) := by
  have h := IntervalSpread.best_taylor_loss hn hb hu hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hd
  have pos : 0 < 2*(n:ℝ) := by positivity
  by_contra! bad
  nlinarith only [h,mul_le_mul_of_nonneg_left (bad.trans hs) pos.le,
    mul_le_mul_of_nonneg_left hsq hb.le,hb]
end

-- module FiveBand
section
namespace IntervalSpread
open NLA.Statements.SP08 Matrix SP08
noncomputable section

set_option maxHeartbeats 1500000
theorem five_variance_eighth {x y p z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+p+z+w=1) : fiveVariance x p z w ≤ 1/8 := by
  have h : 0 ≤ (1:ℝ)/4-2*fiveVariance x p z w := by
    have hsum : (1:ℝ)/4-2*fiveVariance x p z w =
        (x*x*(3/2-x-x)^2) +
        (2*x*y*(1/2-x-0)^2) +
        (2*x*p*(1/2-x-(p+w))^2) +
        (2*x*z*(1/2-x-w)^2) +
        (2*x*w*(1/2-x-(p+w+z))^2) +
        (y*y*(1/2-0-0)^2) +
        (2*y*p*(1/2-0-(p+w))^2) +
        (2*y*z*(1/2-0-w)^2) +
        (2*y*w*(1/2-0-(p+w+z))^2) +
        (p*p*(3/2-(p+w)-(p+w))^2) +
        (2*p*z*(1/2-(p+w)-w)^2) +
        (2*p*w*(3/2-(p+w)-(p+w+z))^2) +
        (z*z*(1/2-w-w)^2) +
        (2*z*w*(3/2-w-(p+w+z))^2) +
        (w*w*(3/2-(p+w+z)-(p+w+z))^2) := by
      have yy : y=1-x-p-z-w := by linarith only [mass]
      rw [yy]
      simp only [fiveVariance,fiveDensity]
      ring
    rw [hsum]
    positivity
  linarith only [h]

/-- The two endpoint tests for the four-dimensional compression (with zero adjoined). -/
theorem compressed_endpoint_tests {x y p z w d γ B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+p+z+w=1) (hd0 : 0≤d) (hd1 : d≤1/14)
    (hγ : γ ≤ 5/4) (hB : 0≤B) (hB' : B ≤ 7/50)
    (positive : ∀ t : ℝ, (t=0 ∨ t=B) → ∀ u : ℝ, 0<u →
      0 < Five.endpointQuartic
        (fiveDensity x p z w+1/8-501/1000*d^2+t*(3/128-γ*fiveVariance x p z w)+u)
          x y p z w t) :
    let e := fiveMassVector x y p z w
    let H := fiveLow e
    let D := quadratic H e
    let V := normSq (H *ᵥ e-D • e)
    ∀ t : ℝ, (t=0 ∨ t=B) → ∀ r, e ⬝ᵥ r=0 →
      quadratic H r+t*(r ⬝ᵥ H *ᵥ e)^2 ≤
        (D+1/8-501/1000*d^2+t*(3/128-γ*V))*normSq r := by
  let e := fiveMassVector x y p z w
  let H := fiveLow e
  let F := activeColumns e
  let m := activeMass x p z w
  have he : normSq e=1 := by
    simpa [normSq_eq,e,fiveMassVector,Fin.sum_univ_succ,Real.sq_sqrt,hx,hy,hp,hz,hw,add_assoc] using mass
  obtain ⟨hm,hg⟩ := active_data (y:=y) hx hp hz hw
  obtain ⟨hD,hV⟩ := five_moments hx hy hp hz hw mass
  dsimp only
  intro t ht r hr
  let T := fiveDensity x p z w+1/8-501/1000*d^2+t*(3/128-γ*fiveVariance x p z w)
  have ds := pow_le_pow_left₀ hd0 hd1 2
  have ht0 : 0≤t := by rcases ht with rfl|rfl <;> linarith
  have ht1 : t ≤ 7/50 := by rcases ht with rfl|rfl <;> linarith
  have hT : 0≤T := by
    have hpos : 0≤fiveDensity x p z w := by unfold fiveDensity; positivity
    have hv : 0 ≤ fiveVariance x p z w := by rw [←hV]; exact Five.normSq_nonneg _
    have bound := mul_le_mul hγ (five_variance_eighth hx hy hp hz hw mass) hv (by norm_num)
    dsimp [T]
    nlinarith only [ds,hpos,ht0,ht1,mul_le_mul_of_nonneg_left bound ht0]
  have poly (l : ℝ) (hl : T<l) : 0<(Five.gramProduct x p z w t).charpoly.eval l := by
    rw [Five.gram_charpoly mass]
    have h := positive t ht (l-T) (sub_pos.mpr hl)
    change 0<Five.endpointQuartic (T+(l-T)) _ _ _ _ _ _ at h
    rwa [add_sub_cancel] at h
  have ans := Five.compressed_of_quartic F activeKernel e m activeKernel_symm he hm hg t T hT poly r hr
  change quadratic (fiveLow e) r+t*(r ⬝ᵥ fiveLow e *ᵥ e)^2 ≤
    (quadratic (fiveLow e) e+1/8-501/1000*d^2+
      t*(3/128-γ*normSq (fiveLow e *ᵥ e-quadratic (fiveLow e) e • e)))*normSq r
  change quadratic (fiveLow e) e=_ at hD
  change normSq (fiveLow e *ᵥ e-quadratic (fiveLow e) e • e)=_ at hV
  rw [hV,hD,fiveLow_factor]
  exact ans

/-- A single Rayleigh comparison. Only the interval and the quartic certificate
depend on which mass domain we use. -/
theorem spread_of_quartic_band {x y p z w b d γ B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (mass : x+y+p+z+w=1) (hd0 : 0≤d) (hds : d≤1/14)
    (hb : 0<b) (hbd : b≤B) (hB : B≤7/50)
    (glo : 111732/100000 ≤ γ) (ghi : γ ≤ 5/4)
    (positive : ∀ t : ℝ, (t=0 ∨ t=B) → ∀ u : ℝ, 0<u →
      0 < Five.endpointQuartic
        (fiveDensity x p z w+1/8-501/1000*d^2+t*(3/128-γ*fiveVariance x p z w)+u)
          x y p z w t) :
    spread (fiveQuotient x y p z w b) ≤ 1+b/8+3*b^2/128-501/1000*b*d^2 := by
  let e := fiveMassVector x y p z w
  let H := fiveLow e
  let D := quadratic H e
  let V := normSq (H *ᵥ e-D • e)
  have hen (i) : 0 ≤ e i := by
    fin_cases i <;> simp [e,fiveMassVector,Real.sqrt_nonneg]
  have he : normSq e=1 := by
    simpa [normSq_eq,e,fiveMassVector,Fin.sum_univ_succ,Real.sq_sqrt,hx,hy,hp,hz,hw,add_assoc] using mass
  have contract := Five.weighted_contraction hen he (fiveLow_dom hen)
  have hD : D ≤ 1 := (le_abs_self D).trans ((Five.quadratic_abs_le contract e).trans_eq he)
  obtain ⟨upper,hvar⟩ := fiveLow_centered hen he
  have hV : V ≤ 1/8 :=
    (five_moments hx hy hp hz hw mass).2.le.trans (five_variance_eighth hx hy hp hz hw mass)
  have ds := pow_le_pow_left₀ hd0 hds 2
  have bs : b ≤ 7/50 := hbd.trans hB
  by_cases sparse : D ≤ 5/12
  case neg =>
    have small : 0<1-4/3*b := by linarith only [bs]
    have hgam : 1/(1-4/3*b) ≤ 5/4 := by
      rw [div_le_iff₀ small]
      linarith only [bs]
    have hdense : 5/12 ≤ D := le_of_not_ge sparse
    have T : D ≤ D+1/8-501/1000*d^2+b*(3/128-5/4*V) := by
      nlinarith only [ds,bs,hb.le,mul_le_mul_of_nonneg_left hV hb.le]
    have T' : 1/2 ≤ D+1/8-501/1000*d^2+b*(3/128-5/4*V) := by
      nlinarith only [ds,bs,hb.le,hdense,mul_le_mul_of_nonneg_left hV hb.le]
    have ans := Five.spread_of_centered_tests (d₀:=D+1/8-501/1000*d^2) (by decide : 0<6) (fiveQuotient_symm x y p z w b)
      (fiveLow_symm e) he hb le_rfl small hgam (fiveQuadratic x y p z w b)
      (by change D ≤ _; linarith only [hD]) T (fiveLow_lower hen he)
      (fun r hr => by
        have hh : 1/2 ≤ D+1/8-501/1000*d^2 := by linarith only [ds,hdense]
        linarith only [upper r hr,mul_le_mul_of_nonneg_right hh (Five.normSq_nonneg r)])
      (fun r hr => by
        have u : quadratic H r+(r ⬝ᵥ H *ᵥ e)^2 ≤ normSq r/2 := five_complement hen he r hr
        change quadratic H r+b*(r ⬝ᵥ H *ᵥ e)^2 ≤
          (D+1/8-501/1000*d^2+b*(3/128-5/4*V))*normSq r
        linarith only [u,mul_le_mul_of_nonneg_right (show b≤1 by linarith only [bs])
          (sq_nonneg (r ⬝ᵥ H *ᵥ e)),mul_le_mul_of_nonneg_right T' (Five.normSq_nonneg r)])
    change spread _ ≤ 1-b*D+5/4*b^2*V+b*(D+1/8-501/1000*d^2+b*(3/128-5/4*V)) at ans
    linarith only [ans]
  have hsmall : 0<1-3/4*b := by linarith only [bs]
  have hγ : 1/(1-3/4*b)≤γ := by
    refine le_trans ?_ glo
    rw [div_le_iff₀ hsmall]
    linarith only [bs]
  have hT : D ≤ D+1/8-501/1000*d^2+b*(3/128-γ*V) := by
    have bound := mul_le_mul ghi hV (Five.normSq_nonneg _) (by norm_num)
    nlinarith only [ds,bs,hb.le,mul_le_mul_of_nonneg_left bound hb.le]
  have tests := compressed_endpoint_tests hx hy hp hz hw mass hd0 hds ghi (hb.le.trans hbd) hB positive
  have ans := Five.spread_of_centered_tests (d₀:=D+1/8-501/1000*d^2) (by decide : 0<6) (fiveQuotient_symm x y p z w b)
      (fiveLow_symm e) he hb hbd hsmall hγ (fiveQuadratic x y p z w b) (by change D ≤ _; linarith only [sparse]) hT
      (fiveLow_lower hen he)
      (fun r hr => by simpa only [zero_mul,add_zero] using tests 0 (Or.inl rfl) r hr)
      (fun r hr => tests _ (Or.inr rfl) r hr)
  change spread _ ≤ 1-b*D+γ*b^2*V+b*(D+1/8-501/1000*d^2+b*(3/128-γ*V)) at ans
  linarith only [ans]

end
end IntervalSpread
end
