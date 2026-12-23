import TailWordFlow

/-!
Reducing a mixed pattern. Pair and protected compression, run evaluation, the spectral window and the
exchange matrices, then the far-regime rounding, window and layout work that bounds the spread of a
mixed maximizer.
-/

-- module PairCompression
section
namespace RightSpread.WordFlow

/-- An uncrossed pair of real runs, in original bottom-clock units. -/
def UncrossedLayout (r x y u v : ℝ) : Prop :=
  (x<1 ∧ u=1/(1+r*x)-r*y ∧ v=1/(1-x)+y) ∨
  (r*y<1 ∧ x*(1+y)<1 ∧ u=xu r (1-r*y) x ∧ v=xv (1+y) x)

end RightSpread.WordFlow
end

-- module ProtectedCompression
section
namespace RightSpread.WordFlow

private theorem layout_unique {r t h t' h' : ℝ} (hr : 0<r)
    (ht : 0 ≤ t) (ht1 : t<1) (ht' : 0 ≤ t') (ht1' : t'<1)
    (eu : 1/(1+r*t)-r*h=1/(1+r*t')-r*h')
    (ev : 1/(1-t)+h=1/(1-t')+h') : t=t' ∧ h=h' := by
  have eq : switchM r t=switchM r t' := by
    unfold switchM
    simp only [div_eq_mul_one_div r] at *
    linarith only [eu,congrArg (fun z : ℝ => r*z) ev,mul_add r (1/(1-t)) h,mul_add r (1/(1-t')) h']
  have et : t=t' := by
    rcases lt_trichotomy t t' with lt|e|gt
    · exact False.elim ((switch_strict hr ht lt ht1').ne eq)
    · exact e
    · exact False.elim ((switch_strict hr ht' gt ht1).ne eq.symm)
  exact ⟨et,by simpa [et] using ev⟩

/-- At a terminal Y, the shortest canonical representation retains at least
the complete duration s in its Y run, on either side of the switching curve. -/
theorem compress_last_y {r T u v s : ℝ} (hr : 0<r) (Z : ZeroTrace r T u v)
    (hs : 0 ≤ s) (pos : 0<u-r*s) :
    (∃ t h : ℝ, 0 ≤ t ∧ t<1 ∧ s ≤ h ∧ t+h ≤ T+s ∧
      u-r*s=1/(1+r*t)-r*h ∧ v+s=1/(1-t)+h) ∨
    (∃ t h : ℝ, r*s ≤ t ∧ t<1 ∧ 0 ≤ h ∧ t+h ≤ r*(T+s) ∧
      1/(v+s)=1/(1+(1/r)*t)-(1/r)*h ∧ 1/(u-r*s)=1/(1-t)+h) := by
  obtain ⟨p,d⟩ := protected_y_layouts (zeroTrace_cost hr Z).1 hr hs pos
  rcases zeroTrace_compress hr (Z.y s hs pos) with ⟨t,h,ht,ht1,hh,cost,eu,ev⟩|⟨t,h,ht,ht1,hh,cost,eu,ev⟩
  · obtain ⟨t',h',ht',ht1',hb,eu',ev'⟩ := p
    obtain ⟨_,e⟩ := layout_unique hr ht ht1 ht' ht1' (eu.symm.trans eu') (ev.symm.trans ev')
    exact Or.inl ⟨t,h,ht,ht1,e ▸ hb,cost,eu,ev⟩
  · obtain ⟨t',h',hb,ht1',hh',eu',ev'⟩ := d
    obtain ⟨e,_⟩ := layout_unique (one_div_pos.mpr hr) ht ht1 ((mul_nonneg hr.le hs).trans hb) ht1'
      (eu.symm.trans eu') (ev.symm.trans ev')
    exact Or.inr ⟨t,h,e ▸ hb,ht1,hh,cost,eu,ev⟩

theorem compress_last_x {r T u v s : ℝ} (hr : 0<r) (Z : ZeroTrace r T u v)
    (hs : 0 ≤ s) (pole : s*v<1) :
    (∃ t h : ℝ, s ≤ t ∧ t<1 ∧ 0 ≤ h ∧ t+h ≤ T+s ∧
      xu r u s=1/(1+r*t)-r*h ∧ xv v s=1/(1-t)+h) ∨
    (∃ t h : ℝ, 0 ≤ t ∧ t<1 ∧ r*s ≤ h ∧ t+h ≤ r*(T+s) ∧
      1/(xv v s)=1/(1+(1/r)*t)-(1/r)*h ∧ 1/(xu r u s)=1/(1-t)+h) := by
  have S := (zeroTrace_cost hr Z).1
  obtain ⟨p,d⟩ := protected_x_layouts S hr hs pole
  rcases zeroTrace_compress hr (Z.x s hs pole) with ⟨t,h,ht,ht1,hh,cost,eu,ev⟩|⟨t,h,ht,ht1,hh,cost,eu,ev⟩
  · obtain ⟨t',h',hb,ht1',hh',eu',ev'⟩ := p
    obtain ⟨e,_⟩ := layout_unique hr ht ht1 (hs.trans hb) ht1' (eu.symm.trans eu') (ev.symm.trans ev')
    exact Or.inl ⟨t,h,e ▸ hb,ht1,hh,cost,eu,ev⟩
  · obtain ⟨t',h',ht',ht1',hb,eu',ev'⟩ := d
    have hv := lt_of_lt_of_le zero_lt_one S.large
    have vrec : 1/(xv v s)=1/v-s := by unfold xv; field_simp [hv.ne']
    have urec : 1/(xu r u s)=1/u+r*s := by unfold xu; field_simp [S.pos.ne']
    obtain ⟨_,e⟩ := layout_unique (one_div_pos.mpr hr) ht ht1 ht' ht1'
      (eu.symm.trans (vrec.trans eu')) (ev.symm.trans (urec.trans ev'))
    exact Or.inr ⟨t,h,ht,ht1,e ▸ hb,cost,eu,ev⟩

end RightSpread.WordFlow
end

-- module FiveWordMatrix
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

def xyLetters : Fin 2 → Bool := ![true,false]
def xyxyLetters : Fin 4 → Bool := ![true,false,true,false]
def xyWeights (x y : ℝ) : Fin 2 → ℝ := ![Real.sqrt x,Real.sqrt y]
def xyxyWeights (p z w : ℝ) : Fin 4 → ℝ := ![Real.sqrt p,Real.sqrt z,Real.sqrt w,0]

theorem five_paired (x y p z w b : ℝ) :
    (fiveQuotient x y p z w b).submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6) finSumFinEquiv =
      pairedMatrix xyLetters xyxyLetters (xyWeights x y) (xyxyWeights p z w) b := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => fin_cases i <;> fin_cases j <;> simp [fiveQuotient,fiveMask,fiveMassVector,
        pairedMatrix,massMask,xyWeights,xyxyWeights,xyLetters,xyxyLetters,vecMulVec_apply,fromBlocks,
        Matrix.submatrix_apply,finSumFinEquiv] <;> ring
    | inr j => fin_cases i <;> fin_cases j <;> simp [fiveQuotient,fiveMask,fiveMassVector,
        pairedMatrix,massMask,xyWeights,xyxyWeights,xyLetters,xyxyLetters,vecMulVec_apply,fromBlocks,
        Matrix.submatrix_apply,finSumFinEquiv]
  | inr i =>
    cases j with
    | inl j => fin_cases i <;> fin_cases j <;> simp [fiveQuotient,fiveMask,fiveMassVector,
        pairedMatrix,massMask,xyWeights,xyxyWeights,xyLetters,xyxyLetters,vecMulVec_apply,fromBlocks,
        Matrix.submatrix_apply,finSumFinEquiv]
    | inr j => fin_cases i <;> fin_cases j <;> simp [fiveQuotient,fiveMask,fiveMassVector,
        pairedMatrix,massMask,xyWeights,xyxyWeights,xyLetters,xyxyLetters,vecMulVec_apply,fromBlocks,
        Matrix.submatrix_apply,finSumFinEquiv] <;> ring

/-- Evaluated compressed words meeting both strict tests yield a genuine
spectral lower bound for the fixed six-coordinate quotient. -/
theorem five_realized_spread {x y p z w b α β u v U V : ℝ} {c j : ℕ}
    (hx : 0≤x) (hy : 0≤y) (hp : 0≤p) (hz : 0≤z) (hw : 0≤w) (hb : 0<b)
    (h₁ : b*(x+y)<α) (h₂ : b*(p+z+w)<α)
    (L : RealizedWord α β b xyLetters (xyWeights x y) c u v)
    (R : RealizedWord α β b xyxyLetters (xyxyWeights p z w) j U V)
    (top : u+U<2-b) (bot : 2≤c+j ∨ (c+j=1 ∧ 2-b<v+V)) :
    α+β < spread (fiveQuotient x y p z w b) := by
  let E : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  have sym : (fiveQuotient x y p z w b).IsHermitian := fiveQuotient_symm x y p z w b
  have hi := top_pair_test E xyLetters xyxyLetters (xyWeights x y) (xyxyWeights p z w)
    (by decide) sym hb (five_paired x y p z w b)
    (by simpa [xyWeights,Fin.sum_univ_succ,Real.sq_sqrt,hx,hy] using h₁)
    (by simpa [xyxyWeights,Fin.sum_univ_succ,Real.sq_sqrt,hp,hz,hw,add_assoc] using h₂)
  have lo := bottom_pair_test E xyLetters xyxyLetters (xyWeights x y) (xyxyWeights p z w)
    (by decide) sym hb (five_paired x y p z w b) L.bot R.bot
  dsimp only at lo
  rw [L.upper,R.upper] at hi
  rw [L.count,R.count,L.lower,R.lower] at lo
  unfold spread
  linarith only [hi.mpr top,lo.mpr bot]

end
end RightSpread.WordFlow
end

-- module FiveRunEvaluation
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

def afterXYTop (r x y : ℝ) := 1/(1+r*x)-r*y
def afterXYBottom (x y : ℝ) := 1/(1-x)+y

theorem xy_realized {α β b x y tx ty : ℝ} (ha : 0<α) (hp : 0<β) (hb : 0≤b)
    (hx : 0≤x) (hy : 0≤y) (ex : b/β*x=tx) (ey : b/β*y=ty) (reg : tx≠1) :
    RealizedWord α β b xyLetters (xyWeights x y) (if 1<tx then 1 else 0)
      (afterXYTop (β/α) tx ty) (afterXYBottom tx ty) := by
  let X : Fin 1 → Bool := xyLetters ∘ Fin.castSucc
  let e : Fin 1 → ℝ := xyWeights x y ∘ Fin.castSucc
  have one := realized_x (X:=X) (e:=e) ha hp hb zero_le_one (realized_empty _ _ _ _ _) rfl
    (show b/β*e (Fin.last 0)^2=tx by change b/β*(Real.sqrt x)^2=tx; rw [Real.sq_sqrt hx,ex])
    (show tx*1≠1 by simpa using reg)
  have two := realized_y (X:=xyLetters) (e:=xyWeights x y) ha hp one rfl
    (show b/β*(xyWeights x y (Fin.last 1))^2=ty by change b/β*(Real.sqrt y)^2=ty; rw [Real.sq_sqrt hy,ey])
  simpa [afterXYTop,afterXYBottom,xu,xv] using two

theorem xyxy_realized {α β b p z w t s h : ℝ} (ha : 0<α) (hβ : 0<β) (hb : 0≤b)
    (hp : 0≤p) (hz : 0≤z) (hw : 0≤w) (ep : b/β*p=t) (ez : b/β*z=s) (ew : b/β*w=h)
    (reg : t≠1) (pos : 0≤afterXYTop (β/α) t s) (regular : h*afterXYBottom t s≠1) :
    RealizedWord α β b xyxyLetters (xyxyWeights p z w)
      ((if 1<h*afterXYBottom t s then 1 else 0)+(if 1<t then 1 else 0))
      (xu (β/α) (afterXYTop (β/α) t s) h) (xv (afterXYBottom t s) h) := by
  let X : Fin 3 → Bool := xyxyLetters ∘ Fin.castSucc
  let e : Fin 3 → ℝ := xyxyWeights p z w ∘ Fin.castSucc
  have two := xy_realized ha hβ hb hp hz ep ez reg
  have eqX : X ∘ Fin.castSucc=xyLetters := by funext i; fin_cases i <;> rfl
  have eqe : e ∘ Fin.castSucc=xyWeights p z := by funext i; fin_cases i <;> rfl
  rw [←eqX,←eqe] at two
  have three := realized_x (X:=X) (e:=e) ha hβ hb pos two rfl
    (show b/β*e (Fin.last 2)^2=h by change b/β*(Real.sqrt w)^2=h; rw [Real.sq_sqrt hw,ew]) regular
  have four := realized_y (X:=xyxyLetters) (e:=xyxyWeights p z w) ha hβ three rfl
    (show b/β*(xyxyWeights p z w (Fin.last 3))^2=0 by change b/β*(0:ℝ)^2=0; ring)
  simpa using four

end
end RightSpread.WordFlow
end

-- module ProtectedThreeRuns
section
namespace RightSpread.WordFlow

/-- Algebraic conversion of a reciprocal XY layout into the original YX
coordinates. Durations t,h are measured on the dual clock. -/
private theorem dual_layout {r u v t h : ℝ} (hr : 0<r) (hu : 0<u) (hv : 0<v)
    (ht : 0≤t) (ht1 : t<1) (hh : 0≤h)
    (ev : 1/v=1/(1+(1/r)*t)-(1/r)*h) (eu : 1/u=1/(1-t)+h) :
    (h/r)*(1+t/r)<1 ∧ u=xu r (1-r*(t/r)) (h/r) ∧ v=xv (1+t/r) (h/r) := by
  let x := h/r
  let y := t/r
  have hx : 0≤x := div_nonneg hh hr.le
  have hy : 0≤y := div_nonneg ht hr.le
  have rt : r*y=t := by dsimp [y]; field_simp
  have rh : r*x=h := by dsimp [x]; field_simp
  have vs : 1/v=1/(1+y)-x := by simpa [y,x,div_eq_mul_inv,mul_comm] using ev
  have us : 1/u=1/(1-r*y)+r*x := by rw [rt,rh]; exact eu
  have yd : 0<1+y := by linarith
  have td : 0<1-r*y := by linarith
  have small : x<1/(1+y) := by linarith only [vs,one_div_pos.mpr hv]
  have pole : x*(1+y)<1 := (lt_div_iff₀ yd).mp small
  refine ⟨pole,?_,?_⟩
  · change u=(1-r*y)/(1+r*x*(1-r*y))
    apply (eq_div_iff (by positivity)).2
    field_simp [hu.ne',td.ne'] at us
    nlinarith only [us]
  · change v=(1+y)/(1-x*(1+y))
    apply (eq_div_iff (sub_pos.mpr pole).ne').2
    field_simp [hv.ne',yd.ne'] at vs
    nlinarith only [vs]

/-- A positive-sheet prefix ending in Y of duration s has a representation
X^p Y^z X^h, with z≥s, exact endpoint, and no increase in total time. -/
theorem protected_prefix {r T u v s : ℝ} (hr : 0<r) (Z : ZeroTrace r T u v)
    (hs : 0 ≤ s) (pos : 0<u-r*s) :
    ∃ p z h : ℝ, 0≤p ∧ p<1 ∧ s≤z ∧ 0≤h ∧ p+z+h≤T+s ∧
      0<afterXYTop r p z ∧ h*afterXYBottom p z<1 ∧
      u-r*s=xu r (afterXYTop r p z) h ∧ v+s=xv (afterXYBottom p z) h := by
  rcases compress_last_y hr Z hs pos with ⟨t,k,ht,ht1,hk,cost,eu,ev⟩|⟨t,k,rs,ht1,hk,cost,ev,eu⟩
  · exact ⟨t,k,0,ht,ht1,hk,le_rfl,by simpa using cost,by change 0<1/(1+r*t)-r*k; rw [←eu]; exact pos,by simp,
      by simpa [xu,afterXYTop] using eu,by simpa [xv,afterXYBottom] using ev⟩
  · have ht := (mul_nonneg hr.le hs).trans rs
    have E := (zeroTrace_cost hr (Z.y s hs pos)).1
    obtain ⟨reg,ue,ve⟩ := dual_layout hr pos (lt_of_lt_of_le zero_lt_one E.large) ht ht1 hk ev eu
    have eq : r*(t/r)=t := by field_simp
    have time : t/r+k/r≤T+s := by rw [←add_div]; exact (div_le_iff₀ hr).2 (by linarith only [cost,mul_comm r (T+s)])
    refine ⟨0,t/r,k/r,le_rfl,zero_lt_one,(le_div_iff₀ hr).2 (by linarith only [rs,mul_comm r s]),
      div_nonneg hk hr.le,by simpa using time,?_,?_,?_,?_⟩
    · simp only [afterXYTop,mul_zero,add_zero,div_one,eq]; linarith
    · simpa [afterXYBottom] using reg
    · simpa [afterXYTop] using ue
    · simpa [afterXYBottom] using ve

theorem xv_append {v h w : ℝ} (old : h*v≠1) (reg : w*xv v h≠1) :
    xv (xv v h) w=xv v (h+w) := by
  have d := sub_ne_zero.mpr old.symm
  have e := sub_ne_zero.mpr reg.symm
  have eq : (1-w*xv v h)*(1-h*v)=1-(h+w)*v := by
    unfold xv; rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ d]; ring
  unfold xv at *
  rw [div_div,mul_comm (1-h*v),eq]

/-- Retain a complete X-run of length w following the protected prefix.
The final X-run has length H≥w and the new pole test has the original sign. -/
theorem protected_yx_runs {r T u v s w : ℝ} (hr : 0<r) (Z : ZeroTrace r T u v)
    (hs : 0 ≤ s) (pos : 0<u-r*s) (hw : 0≤w) (regular : w*(v+s)≠1) :
    ∃ p z H : ℝ, 0≤p ∧ p<1 ∧ s≤z ∧ w≤H ∧ p+z+H≤T+s+w ∧
      0<afterXYTop r p z ∧ H*afterXYBottom p z≠1 ∧
      (1<H*afterXYBottom p z ↔ 1<w*(v+s)) ∧
      xu r (u-r*s) w=xu r (afterXYTop r p z) H ∧
      xv (v+s) w=xv (afterXYBottom p z) H := by
  obtain ⟨p,z,h,hp,hp1,hz,hh,time,ut,reg,eu,ev⟩ := protected_prefix hr Z hs pos
  let V := afterXYBottom p z
  have d := sub_pos.mpr reg
  have e : w*(V/(1-h*V))=w*V/(1-h*V) := by ring
  have eq : w*(v+s)=w*V/(1-h*V) := by rw [ev]; exact e
  have same : 1<(h+w)*V ↔ 1<w*(v+s) := by rw [eq,lt_div_iff₀ d]; constructor <;> intro a <;> nlinarith only [a]
  have nz : (h+w)*V≠1 := by
    intro bad; apply regular; rw [eq,div_eq_iff d.ne']; nlinarith only [bad]
  refine ⟨p,z,h+w,hp,hp1,hz,by linarith,by linarith,ut,nz,same,?_,?_⟩
  · rw [eu]; exact (xAdvance_add hr.le hh hw ut.le).symm
  · rw [ev]; exact xv_append reg.ne (ev ▸ regular)

end RightSpread.WordFlow
end

-- module FiveRunTest
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

/-- Real-run tests for X^x Y^y | X^p Y^z X^w. The initial X of the
second word is uncrossed and the two protected durations are at least δ. -/
def FiveRunTest (r b D δ : ℝ) : Prop :=
  ∃ x y p z w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p ∧ δ ≤ z ∧ δ ≤ w ∧ x+y+p+z+w=D ∧
    x≠1 ∧ p<1 ∧ 0 ≤ afterXYTop r p z ∧ w*afterXYBottom p z≠1 ∧
    afterXYTop r x y + xu r (afterXYTop r p z) w < 2-b ∧
    let c : ℕ := (if 1<x then 1 else 0)+(if 1<w*afterXYBottom p z then 1 else 0)
    2 ≤ c ∨ (c=1 ∧ 2-b<afterXYBottom x y+xv (afterXYBottom p z) w)

theorem five_run_quotient {α β b M δ : ℝ} (ha : 0<α) (hβ : 0<β) (hb : 0<b)
    (hd : 0 ≤ δ) (mass : b*M<α) (test : FiveRunTest (β/α) b (b/β*M) δ) :
    ∃ x y p z w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p ∧ δ/(b/β) ≤ z ∧ δ/(b/β) ≤ w ∧ x+y+p+z+w=M ∧
      α+β < spread (fiveQuotient x y p z w b) := by
  obtain ⟨x,y,p,z,w,hx,hy,hp,hz,hw,total,reg,pre,pos,regular,top,bot⟩ := test
  let η := b/β
  have hη : 0<η := div_pos hb hβ
  let m (a : ℝ) := a/η
  have non {a : ℝ} (h : 0 ≤ a) : 0 ≤ m a := div_nonneg h hη.le
  have scale (a : ℝ) : b/β*m a=a := by change η*(a/η)=a; field_simp
  have sum : m x+m y+m p+m z+m w=M := by
    dsimp only [m]; rw [←add_div,←add_div,←add_div,←add_div]
    exact (div_eq_iff hη.ne').2 (by simpa [η,mul_comm] using total)
  refine ⟨m x,m y,m p,m z,m w,non hx,non hy,non hp,div_le_div_of_nonneg_right hz hη.le,
    div_le_div_of_nonneg_right hw hη.le,sum,?_⟩
  have L := xy_realized ha hβ hb.le (non hx) (non hy) (scale x) (scale y) reg
  have R := xyxy_realized ha hβ hb.le (non hp) (non (hd.trans hz)) (non (hd.trans hw))
    (scale p) (scale z) (scale w) pre.ne pos regular
  apply five_realized_spread (non hx) (non hy) (non hp) (non (hd.trans hz)) (non (hd.trans hw)) hb
    ((mul_le_mul_of_nonneg_left (by linarith only [sum,non hp,non (hd.trans hz),non (hd.trans hw)]) hb.le).trans_lt mass)
    ((mul_le_mul_of_nonneg_left (by linarith only [sum,non hx,non hy]) hb.le).trans_lt mass) L R top
  simpa only [ite_eq_right pre.not_gt,add_zero] using bot

/-- In original n-vertex units, δ=b/β is one integer vertex; normalized
protected masses therefore satisfy nz,nw≥1. -/
theorem normalized_five_run_upper {n : ℕ} {α β b U : ℝ} (hn : 0<n)
    (ha : 0<α) (hβ : 0<β) (hb : 0<b) (mass : b*n<α)
    (test : FiveRunTest (β/α) b (b/β*n) (b/β))
    (bound : ∀ x y p z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ p → 1 ≤ (n:ℝ)*z → 1 ≤ (n:ℝ)*w →
      x+y+p+z+w=1 → (n:ℝ)*spread (fiveQuotient x y p z w b) ≤ U) : α+β<U := by
  have N : 0<(n:ℝ) := by exact_mod_cast hn
  have hr : (β/n)/(α/n)=β/α := by field_simp
  have hη : b/(β/n)=b/β*n := by field_simp
  have norm : (b/β)/(b/(β/n))=1/(n:ℝ) := by field_simp
  have small : b*1<α/n := (lt_div_iff₀ N).2 (by simpa using mass)
  have H : FiveRunTest ((β/n)/(α/n)) b (b/(β/n)*1) (b/β) := by simpa [hr,hη] using test
  obtain ⟨x,y,p,z,w,hx,hy,hp,hz,hw,total,loss⟩ :=
    five_run_quotient (div_pos ha N) (div_pos hβ N) hb (div_pos hb hβ).le small H
  rw [norm] at hz hw
  have out := bound x y p z w hx hy hp (by linarith only [(div_le_iff₀ N).mp hz,mul_comm z (n:ℝ)])
    (by linarith only [(div_le_iff₀ N).mp hw,mul_comm w (n:ℝ)]) total
  rw [←add_div,div_lt_iff₀ N,mul_comm] at loss
  exact loss.trans_le out

end
end RightSpread.WordFlow
end

-- module UncrossedMixed
section
namespace RightSpread.WordFlow

/-- The uncrossed word has a Y-run of duration s, a final X-run of duration
w, and t trailing Y units. Both protected runs survive the pair reduction. -/
theorem uncrossed_mixed_five_test {r b T S a d u v s w t δ : ℝ} {c : ℕ}
    (hr : 0<r) (hb : 0<b) (hd : 0 ≤ δ) (one : TwoStateTrace r T c u v)
    (budget : r*T<1) (hit : 0<c) (Z : ZeroTrace r S a d)
    (sy : δ ≤ s) (wx : δ ≤ w) (ht : 0 ≤ t) (pos : 0<a-r*s) (pole : w*(d+s)<1)
    (hi : u+(xu r (a-r*s) w-r*t)<2-b) (lo : 1<c ∨ 2-b<v+(xv (d+s) w+t)) :
    FiveRunTest r b (T+(S+s+w+t)) δ := by
  have hs := hd.trans sy
  have hw := hd.trans wx
  have path := (Z.y s hs pos).x w hw pole
  have large := (zeroTrace_cost hr path).1.large
  let G := if 1<c then 1 else min 1 v
  have cap : G ≤ 1 := by dsimp [G]; split <;> simp
  have reach : 1<c ∨ G ≤ v := by by_cases h : 1<c <;> simp [G,h]
  have strict : 2-b<G+(xv (d+s) w+t) := by
    dsimp [G]; split_ifs with h
    · linarith
    · have P := lo.resolve_left h
      rcases le_total 1 v with H|H
      · rw [min_eq_left H]; linarith
      · rw [min_eq_right H]; exact P
  obtain ⟨Q,K,hQ,hK,cost,top,bot⟩ := crossed_word_compress hr one budget hit cap reach
  obtain ⟨p,z,H,hp,hp1,hz,hH,dur,ut,reg,sign,eu,ev⟩ :=
    protected_yx_runs hr Z hs pos hw pole.ne
  have pre : ¬1<H*afterXYBottom p z := fun h => pole.not_gt (sign.mp h)
  let K' := T+(S+s+w+t)-(1+Q+p+z+H)
  have free : K+t ≤ K' := by dsimp [K']; linarith only [cost,dur]
  refine ⟨1+Q,K',p,z,H,by linarith,le_trans (add_nonneg hK ht) free,hp,sy.trans hz,wx.trans hH,
    by dsimp [K']; ring,by linarith,hp1,ut.le,reg,?_,?_⟩
  · 
    rw [eu] at hi
    change 1/(1+r*(1+Q))-r*K'+xu r (afterXYTop r p z) H<2-b
    linarith only [hi,top,mul_le_mul_of_nonneg_left free hr.le,mul_add r K t]
  · right; refine ⟨by simp [pre,show 1<1+Q by linarith],?_⟩
    rw [ev] at strict
    change 2-b<1/(1-(1+Q))+K'+xv (afterXYBottom p z) H
    rw [show 1-(1+Q)= -Q by ring,div_neg]
    linarith only [strict,bot,free]

end RightSpread.WordFlow
end

-- module IntegerRuns
section
namespace RightSpread.WordFlow

theorem mixed_false_mem {xs : List Bool} (m : MixedLetters xs) : false ∈ xs := by
  induction xs with
  | nil => exact False.elim m
  | cons x xs ih =>
    rcases m with m|⟨_,mem⟩
    · exact List.mem_cons_of_mem _ (ih m)
    · exact List.mem_cons_of_mem _ mem

theorem up_to_false {xs : List Bool} (mem : false∈xs) :
    ∃ k ys, xs=List.replicate k true ++ false::ys := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    cases a
    · exact ⟨0,xs,rfl⟩
    · obtain ⟨k,ys,eq⟩ := ih (by simpa using mem)
      exact ⟨k+1,ys,by simp [List.replicate_succ,eq]⟩

theorem mixed_integer_runs {xs : List Bool} (m : MixedLetters xs) :
    ∃ t w ys, xs=List.replicate t false ++ List.replicate (w+1) true ++ false::ys := by
  induction xs with
  | nil => exact False.elim m
  | cons a xs ih =>
    cases a
    · obtain ⟨t,w,ys,eq⟩ := ih (by simpa [MixedLetters] using m)
      exact ⟨t+1,w,ys,by simp [List.replicate_succ,eq]⟩
    · have mem : false∈xs := by rcases m with m|⟨_,mem⟩; exact mixed_false_mem m; exact mem
      obtain ⟨w,ys,eq⟩ := up_to_false mem
      exact ⟨0,w,ys,by simp [List.replicate_succ,eq]⟩

theorem integer_y_inv {r η u v : ℝ} {xs : List Bool} {c : ℕ}
    (tr : IntegerTrace r η (false::xs) c u v) :
    ∃ a b, IntegerTrace r η xs c a b ∧ u=a-r*η ∧ v=b+η := by
  cases tr with | y old => exact ⟨_,_,old,rfl,rfl⟩

theorem integer_x_inv {r η u v : ℝ} {xs : List Bool} {c : ℕ}
    (tr : IntegerTrace r η (true::xs) c u v) :
    ∃ j a b, IntegerTrace r η xs j a b ∧ η*b≠1 ∧ c=(if 1<η*b then 1 else 0)+j ∧
      u=xu r a η ∧ v=xv b η := by
  cases tr with | x old reg => exact ⟨_,_,_,old,reg,rfl,rfl,rfl⟩

theorem strip_integer_y {r η u v : ℝ} {xs : List Bool} {c k : ℕ}
    (tr : IntegerTrace r η (List.replicate k false ++ xs) c u v) :
    ∃ a b, IntegerTrace r η xs c a b ∧ u=a-r*(η*k) ∧ v=b+η*k := by
  induction k generalizing u v with
  | zero => exact ⟨u,v,by simpa using tr,by simp,by simp⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at tr
    obtain ⟨a,b,path,eu,ev⟩ := integer_y_inv tr
    obtain ⟨A,B,Z,U,V⟩ := ih path
    exact ⟨A,B,Z,by rw [eu,U,Nat.cast_succ]; ring,by rw [ev,V,Nat.cast_succ]; ring⟩

theorem strip_integer_x_zero {r η u v : ℝ} {xs : List Bool} {k : ℕ}
    (hr : 0<r) (he : 0≤η) (tr : IntegerTrace r η (List.replicate k true ++ xs) 0 u v)
    (budget : r*(η*(List.replicate k true ++ xs).length)<1) :
    ∃ a b, IntegerTrace r η xs 0 a b ∧ (η*k)*b<1 ∧ u=xu r a (η*k) ∧ v=xv b (η*k) := by
  induction k generalizing u v with
  | zero => exact ⟨u,v,by simpa using tr,by simp,by simp [xu],by simp [xv]⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at tr budget
    obtain ⟨j,a,b,old,reg,count,eu,ev⟩ := integer_x_inv tr
    have pole : η*b<1 := by by_contra! bad; have hit := lt_of_le_of_ne bad reg.symm; simp [hit] at count; omega
    simp only [ite_eq_right pole.not_gt,zero_add] at count
    subst j
    have oldcost : r*(η*(List.replicate k true ++ xs).length)<1 := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at budget
      nlinarith only [budget,mul_nonneg hr.le he]
    obtain ⟨A,B,P,pre,hu,hv⟩ := ih old oldcost
    have lim : r*(η*xs.length)<1 := by
      simp only [List.length_append,List.length_replicate,Nat.cast_add] at oldcost
      nlinarith only [oldcost,mul_nonneg hr.le (mul_nonneg he (Nat.cast_nonneg k))]
    have Apos := (twoState_top hr (P.forget he) lim).2.1
    have dh := sub_pos.mpr pre
    have small : (η*k+η)*B<1 := by
      rw [hv] at pole; unfold xv at pole
      rw [←mul_div_assoc,div_lt_one dh] at pole
      nlinarith only [pole]
    have time : η*(↑(k+1):ℝ)=η*k+η := by push_cast; ring
    refine ⟨A,B,P,time ▸ small,?_,?_⟩
    · rw [time,eu,hu]; exact (xAdvance_add hr.le (mul_nonneg he (Nat.cast_nonneg _)) he Apos.le).symm
    · rw [time,ev,hv]; exact xv_append pre.ne (hv ▸ reg)

end RightSpread.WordFlow
end

-- module ProtectedCrossed
section
namespace RightSpread.WordFlow

/-- The mixed crossing word is realized by X,Y,X,Y. The middle Y and X
each retain at least δ time and the middle X still crosses a pole. -/
def ProtectedCrossed (r D δ u G : ℝ) : Prop :=
  ∃ p z H k : ℝ, 0 ≤ p ∧ p<1 ∧ δ ≤ z ∧ δ ≤ H ∧ 0 ≤ k ∧ p+z+H+k ≤ D ∧
    0<afterXYTop r p z ∧ 1<H*afterXYBottom p z ∧
    xu r (afterXYTop r p z) H-r*k ≤ u ∧ G ≤ xv (afterXYBottom p z) H+k

theorem preserve_crossing {r S a d s w V U G F δ : ℝ} {j : ℕ}
    (hr : 0<r) (hd : 0 ≤ δ) (Z : ZeroTrace r S a d) (sy : δ ≤ s) (wx : δ ≤ w)
    (pos : 0<a-r*s) (cross : 1<w*(d+s))
    (tail : RunTail r (xu r (a-r*s) w) (xv (d+s) w) F j U V)
    (cap : G ≤ 1) (reach : 0<j ∨ G ≤ V) : ProtectedCrossed r (S+s+w+F) δ U G := by
  have hs := hd.trans sy
  have hw := hd.trans wx
  obtain ⟨p,z,H,hp,hp1,hz,hH,dur,ut,reg,sign,eu,ev⟩ :=
    protected_yx_runs hr Z hs pos hw cross.ne'
  have sh := (zeroTrace_cost hr (Z.y s hs pos)).1
  have hv := lt_of_lt_of_le zero_lt_one sh.large
  have du : 0<1+r*w*(a-r*s) := by positivity
  have htop : 0 ≤ xu r (a-r*s) w := div_nonneg pos.le du.le
  have hu1 : xu r (a-r*s) w ≤ 1 := (div_le_one du).2 (by linarith only [sh.small,mul_nonneg (mul_nonneg hr.le hw) pos.le])
  have vneg : xv (d+s) w ≤ 0 := div_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr cross.le)
  obtain ⟨h,k,hh,hk,hkF,top,bot⟩ := tail_sort hr htop hu1 vneg tail cap reach
  let B := afterXYBottom p z
  have bb : 0<B := by
    dsimp [B,afterXYBottom]
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (sub_pos.mpr hp1)) (hs.trans hz)
  have hit := sign.mpr cross
  have hit' : 1<(H+h)*B := by nlinarith only [hit,mul_nonneg hh bb.le]
  refine ⟨p,z,H+h,k,hp,hp1,sy.trans hz,by linarith,hk,by linarith only [dur,hkF],ut,hit',?_,?_⟩
  · change xu r (xu r (a-r*s) w) h-r*k ≤ U at top
    rw [eu] at top
    change xAdvance r (H+h) (afterXYTop r p z)-r*k ≤ U
    rw [xAdvance_add hr.le (hw.trans hH) hh ut.le]; exact top
  · have cmp : -(xAdvance 1 h (-xv (d+s) w))=xv (xv (d+s) w) h := by
      simp [xAdvance,xv,div_eq_mul_inv,sub_eq_add_neg]
    rw [cmp,ev] at bot
    have neg := ev ▸ vneg
    have safe : h*xv (afterXYBottom p z) H≠1 := by linarith only [mul_nonpos_of_nonneg_of_nonpos hh neg]
    rw [xv_append reg safe] at bot
    exact bot

end RightSpread.WordFlow
end

-- module IntegerFirstPole
section
namespace RightSpread.WordFlow

inductive IntegerTail (r η a b : ℝ) : List Bool → ℕ → ℝ → ℝ → Prop where
  | start : IntegerTail r η a b [] 0 a b
  | x {xs c u v} (old : IntegerTail r η a b xs c u v) (reg : η*v≠1) :
      IntegerTail r η a b (true::xs) ((if 1<η*v then 1 else 0)+c) (xu r u η) (xv v η)
  | y {xs c u v} (old : IntegerTail r η a b xs c u v) (pos : 0≤u-r*η) :
      IntegerTail r η a b (false::xs) c (u-r*η) (v+η)

theorem IntegerTail.forget {r η a b u v : ℝ} {xs : List Bool} {c : ℕ}
    (he : 0≤η) (tr : IntegerTail r η a b xs c u v) :
    RunTail r a b (η*xs.length) c u v := by
  induction tr with
  | start => simpa using (RunTail.start (r:=r) (U:=a) (V:=b))
  | x old reg ih => simpa [mul_add] using ih.x η he reg
  | y old pos ih => simpa [mul_add] using ih.y η he pos

/-- Decomposition of an actual integral word at the first crossing vertex.
The labels on both sides are retained for the integer exchange. -/
theorem integer_first_crossing {r η u v : ℝ} {xs : List Bool} {c : ℕ}
    (hr : 0<r) (he : 0<η) (tr : IntegerTrace r η xs c u v)
    (budget : r*(η*xs.length)<1) (positive : 0<c) :
    ∃ pre suf a b j, xs=suf ++ true::pre ∧ IntegerTrace r η pre 0 a b ∧ 1<η*b ∧
      IntegerTail r η (xu r a η) (xv b η) suf j u v ∧ c=j+1 := by
  induction tr with
  | start => omega
  | @y xs c u v old ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at budget
    have bound : r*(η*xs.length)<1 := by nlinarith only [budget,mul_pos hr he]
    obtain ⟨pre,suf,a,b,j,eq,P,cross,F,hit⟩ := ih bound positive
    have low := (twoState_top hr (old.forget he.le) bound).2.2.2
    exact ⟨pre,false::suf,a,b,j,by rw [eq]; rfl,P,cross,F.y (by nlinarith only [budget,low]),hit⟩
  | @x xs c u v old reg ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at budget
    have bound : r*(η*xs.length)<1 := by nlinarith only [budget,mul_pos hr he]
    by_cases z : c=0
    · subst c; have cross : 1<η*v := by by_contra h; simp [h] at positive
      exact ⟨xs,[],u,v,0,rfl,old,cross,.start,by simp [cross]⟩
    · obtain ⟨pre,suf,a,b,j,eq,P,cross,F,hit⟩ := ih bound (Nat.zero_lt_of_ne_zero z)
      exact ⟨pre,true::suf,a,b,_,by rw [eq]; rfl,P,cross,F.x reg,by omega⟩

theorem integer_crossed_protected {r η u v a b G : ℝ} {pre suf : List Bool} {j : ℕ}
    (hr : 0<r) (he : 0<η) (P : IntegerTrace r η pre 0 a b)
    (budget : r*(η*pre.length)<1) (mixed : false∈pre) (cross : 1<η*b)
    (F : IntegerTail r η (xu r a η) (xv b η) suf j u v)
    (cap : G≤1) (reach : 0<j ∨ G≤v) :
    ProtectedCrossed r (η*(suf ++ true::pre).length) η u G := by
  obtain ⟨w,ys,eq⟩ := up_to_false mixed
  subst pre
  obtain ⟨A,B,Q,pole,eu,ev⟩ := strip_integer_x_zero hr he.le P budget
  obtain ⟨a₀,b₀,R,ey,fy⟩ := integer_y_inv Q
  have cost : r*(η*(false::ys).length)<1 := by
    simp only [List.length_append,List.length_replicate,Nat.cast_add] at budget
    nlinarith only [budget,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg w))]
  have prefixCost : r*(η*ys.length)<1 := by
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at cost
    nlinarith only [cost,mul_pos hr he]
  have pos := (twoState_top hr (Q.forget he.le) cost).2.1
  have Z := ((twoState_split hr (R.forget he.le) prefixCost).resolve_right (by omega)).2
  rw [ey] at pos eu
  rw [fy] at ev pole
  have h := sub_pos.mpr pole
  have combined : 1<(η*w+η)*(b₀+η) := by
    rw [ev] at cross
    change 1<η*((b₀+η)/(1-η*w*(b₀+η))) at cross
    rw [←mul_div_assoc,lt_div_iff₀ h] at cross
    nlinarith only [cross]
  have vx : xv b η=xv (b₀+η) (η*w+η) := by
    rw [ev]; exact xv_append pole.ne (ev ▸ cross.ne')
  have ux : xu r a η=xu r (a₀-r*η) (η*w+η) := by
    rw [eu]; exact (xAdvance_add hr.le (mul_nonneg he.le (Nat.cast_nonneg w)) he.le pos.le).symm
  rw [ux,vx] at F
  have H := preserve_crossing hr he.le Z le_rfl (show η≤η*w+η by nlinarith only [mul_nonneg he.le (Nat.cast_nonneg w)])
    pos combined (F.forget he.le) cap reach
  convert H using 2; simp only [List.length_append,List.length_cons,List.length_replicate,Nat.cast_add,Nat.cast_one]; ring

end RightSpread.WordFlow
end

-- module CrossedMixedPair
section
namespace RightSpread.WordFlow

theorem protected_with_xy {r b D T δ u G x y : ℝ}
    (hr : 0<r) (_hd : 0 ≤ δ) (P : ProtectedCrossed r D δ u G)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (time : x+y ≤ T) (reg : x≠1)
    (top : afterXYTop r x y+u<2-b) (bot : 1<x ∨ 2-b<afterXYBottom x y+G) :
    FiveRunTest r b (T+D) δ := by
  obtain ⟨p,z,H,k,hp,hp1,hz,hH,hk,dur,pos,hit,upper,lower⟩ := P
  let Y := T+D-(x+p+z+H)
  have free : y+k ≤ Y := by dsimp [Y]; linarith only [time,dur]
  refine ⟨x,Y,p,z,H,hx,(add_nonneg hy hk).trans free,hp,hz,hH,by dsimp [Y]; ring,reg,hp1,
    pos.le,hit.ne',?_,?_⟩
  · unfold afterXYTop at top ⊢
    change xu r (1/(1+r*p)-r*z) H-r*k ≤ u at upper
    linarith only [top,upper,mul_le_mul_of_nonneg_left free hr.le,mul_add r y k]
  · by_cases cross : 1<x
    · left; simp [cross,hit]
    · right; refine ⟨by simp [cross,hit],?_⟩
      have ok := bot.resolve_left cross
      change 2-b<1/(1-x)+Y+xv (afterXYBottom p z) H
      change 2-b<1/(1-x)+y+G at ok
      linarith only [ok,free,lower]

/-- A crossed protected word together with a second crossed trace needs only
the top-coordinate comparison; the two retained poles give the lower test. -/
theorem both_crossed_five_test {r b D T δ u v V G : ℝ} {c : ℕ}
    (hr : 0<r) (hd : 0 ≤ δ) (P : ProtectedCrossed r D δ u G)
    (other : TwoStateTrace r T c v V) (budget : r*T<1) (hit : 0<c)
    (top : v+u<2-b) :
    FiveRunTest r b (T+D) δ := by
  obtain ⟨Q,K,hQ,hK,cost,upper,_⟩ := crossed_word_compress hr other budget hit
    (min_le_left 1 V) (Or.inr (min_le_right 1 V))
  apply protected_with_xy hr hd P (x:=1+Q) (by linarith) hK cost (by linarith)
  · unfold afterXYTop; linarith only [top,upper]
  · exact Or.inl (by linarith)

theorem pure_integer_runs {xs : List Bool} (pure : ¬MixedLetters xs) :
    ∃ y x : ℕ, xs=List.replicate y false ++ List.replicate x true := by
  induction xs with
  | nil => exact ⟨0,0,rfl⟩
  | cons a xs ih =>
    have no : ¬MixedLetters xs := fun bad => pure (Or.inl bad)
    obtain ⟨y,x,eq⟩ := ih no
    cases a
    · exact ⟨y+1,x,by simp [List.replicate_succ,eq]⟩
    · cases y with
      | zero => exact ⟨0,x+1,by simpa [List.replicate_succ] using congrArg (true :: ·) eq⟩
      | succ y => exact (pure (Or.inr ⟨rfl,by simp [eq,List.replicate_succ]⟩)).elim

theorem pure_integer_xy {r η u v : ℝ} {xs : List Bool} (hr : 0<r) (he : 0<η)
    (tr : IntegerTrace r η xs 0 u v) (cost : r*(η*xs.length)<1) (pure : ¬MixedLetters xs) :
    ∃ x y : ℝ, 0 ≤ x ∧ x<1 ∧ 0 ≤ y ∧ x+y=η*xs.length ∧
      u=afterXYTop r x y ∧ v=afterXYBottom x y := by
  obtain ⟨t,w,eq⟩ := pure_integer_runs pure
  subst xs
  obtain ⟨a,b,P,eu,ev⟩ := strip_integer_y tr
  have pw : r*(η*(List.replicate w true ++ []).length)<1 := by
    simp only [List.append_nil,List.length_append,List.length_replicate,Nat.cast_add] at cost ⊢
    nlinarith only [cost,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg t))]
  have P' : IntegerTrace r η (List.replicate w true ++ []) 0 a b := by simpa using P
  obtain ⟨A,B,E,lt,hu,hv⟩ := strip_integer_x_zero hr he.le P' pw
  cases E
  refine ⟨η*w,η*t,mul_nonneg he.le (Nat.cast_nonneg _),by simpa using lt,
    mul_nonneg he.le (Nat.cast_nonneg _),by simp [mul_add,add_comm],?_,?_⟩
  · simpa [hu,xu,afterXYTop] using eu
  · simpa [hv,xv,afterXYBottom] using ev

end RightSpread.WordFlow
end

-- module IntegerMixedPair
section
namespace RightSpread.WordFlow

theorem integer_mixed_five_test {r η b T u v U V : ℝ} {c : ℕ} {xs : List Bool}
    (hr : 0<r) (he : 0<η) (hb : 0<b) (one : TwoStateTrace r T c u v)
    (budget : r*T<1) (hit : 0<c) (two : IntegerTrace r η xs 0 U V)
    (cost : r*(η*xs.length)<1) (mixed : MixedLetters xs)
    (top : u+U<2-b) (bot : 1<c ∨ 2-b<v+V) :
    FiveRunTest r b (T+η*xs.length) η := by
  obtain ⟨t,w,ys,eq⟩ := mixed_integer_runs mixed
  subst xs
  rw [List.append_assoc] at two
  obtain ⟨a,b₀,P,ht,hv⟩ := strip_integer_y two
  simp only [List.length_append,List.length_replicate,List.length_cons,Nat.cast_add,Nat.cast_one] at cost ⊢
  have pcost : r*(η*(List.replicate (w+1) true ++ false::ys).length)<1 := by
    simp only [List.length_append,List.length_replicate,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [cost,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg t))]
  obtain ⟨A,B,Q,pole,eqU,eqV⟩ := strip_integer_x_zero hr he.le P pcost
  obtain ⟨a₀,b₁,R,ey,fy⟩ := integer_y_inv Q
  have cQ : r*(η*(false::ys).length)<1 := by
    simp only [List.length_append,List.length_replicate,Nat.cast_add,Nat.cast_one] at pcost
    nlinarith only [pcost,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg w)),mul_nonneg hr.le he.le]
  have cR : r*(η*ys.length)<1 := by
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at cQ
    nlinarith only [cQ,mul_nonneg hr.le he.le]
  have pos := (twoState_top hr (Q.forget he.le) cQ).2.1
  obtain ⟨_,Z⟩|⟨bad,_⟩ := twoState_split hr (R.forget he.le) cR
  · rw [ey] at pos eqU
    rw [fy] at pole eqV
    rw [ht,eqU] at top
    rw [hv,eqV] at bot
    have bound : η≤η*(w+1:ℕ) := by
      exact le_mul_of_one_le_right he.le (by exact_mod_cast Nat.succ_pos w)
    have H := uncrossed_mixed_five_test hr hb he.le one budget hit Z le_rfl bound
      (mul_nonneg he.le (Nat.cast_nonneg t)) pos pole top bot
    convert H using 2; push_cast; ring
  · omega

end RightSpread.WordFlow
end

-- module IntegerAlternative
section
namespace RightSpread.WordFlow

/-- An actual mixed word whose first crossing occurs before its first Y. -/
def InitialPole (r η : ℝ) (xs : List Bool) (c : ℕ) (u v : ℝ) : Prop :=
  MixedLetters xs ∧ ∃ pre suf a b j, xs=suf ++ true::pre ∧ false∉pre ∧
    IntegerTrace r η pre 0 a b ∧ 1<η*b ∧ IntegerTail r η (xu r a η) (xv b η) suf j u v ∧ c=j+1

theorem integer_pair_alternative {r η b u v U V : ℝ} {xs ys : List Bool} {c j : ℕ}
    (hr : 0<r) (he : 0<η) (hb : 0<b) (X : IntegerTrace r η xs c u v) (Y : IntegerTrace r η ys j U V)
    (bX : r*(η*xs.length)<1) (bY : r*(η*ys.length)<1)
    (mix : MixedLetters xs) (top : u+U<2-b) (bot : 2 ≤ c+j ∨ (c+j=1 ∧ 2-b<v+V)) :
    FiveRunTest r b (η*xs.length+η*ys.length) η ∨ InitialPole r η xs c u v := by
  by_cases hz : c=0
  · subst c
    have hj : 0<j := by omega
    left; rw [add_comm]
    apply integer_mixed_five_test hr he hb (Y.forget he.le) bY hj X bX mix (by linarith)
    rcases bot with H|H
    · exact Or.inl (by omega)
    · exact Or.inr (by linarith only [H.2])
  have hit := Nat.zero_lt_of_ne_zero hz
  obtain ⟨pre,suf,a,d,k,eq,P,cross,F,idx⟩ := integer_first_crossing hr he X bX hit
  by_cases py : false∈pre
  · have small : r*(η*pre.length)<1 := by
      rw [eq] at bX; simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at bX
      nlinarith only [bX,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg suf.length)),mul_pos hr he]
    have protected' {G : ℝ} (cap : G ≤ 1) (reach : 0<k ∨ G ≤ v) :
        ProtectedCrossed r (η*xs.length) η u G := by
      rw [eq]; exact integer_crossed_protected hr he P small py cross F cap reach
    left
    by_cases zero : j=0
    · subst j
      by_cases mixY : MixedLetters ys
      · apply integer_mixed_five_test hr he hb (X.forget he.le) bX hit Y bY mixY top
        rcases bot with H|H
        · exact Or.inl (by omega)
        · exact Or.inr H.2
      · obtain ⟨x,y,hx,hx1,hy,tm,eu,ev⟩ := pure_integer_xy hr he Y bY mixY
        have L := (twoState_split hr (Y.forget he.le) bY).resolve_right (by omega)
        have large := (zeroTrace_cost hr L.2).1.large
        let G := if 0<k then 1 else min 1 v
        have cap : G ≤ 1 := by dsimp [G]; split <;> simp
        have reach : 0<k ∨ G ≤ v := by by_cases h : 0<k <;> simp [G,h]
        have goal : 2-b<V+G := by
          dsimp [G]; split_ifs with h
          · linarith
          · have low : 2-b<v+V := by rcases bot with g|g; omega; exact g.2
            rcases le_total 1 v with H|H
            · rw [min_eq_left H]; linarith
            · rw [min_eq_right H]; linarith
        rw [add_comm]
        exact protected_with_xy hr he.le (protected' cap reach) hx hy tm.le hx1.ne
          (by rw [←eu]; linarith) (Or.inr (ev ▸ goal))
    · rw [add_comm]
      exact both_crossed_five_test hr he.le (protected' (min_le_left 1 v) (Or.inr (min_le_right 1 v)))
        (Y.forget he.le) bY (Nat.zero_lt_of_ne_zero zero) (by linarith)
  · exact Or.inr ⟨mix,pre,suf,a,d,k,eq,py,P,cross,F,idx⟩

end RightSpread.WordFlow
end

-- module MatrixIntegerAlternative
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

@[simp] theorem reverseLetters_length {n : ℕ} (X : Fin n → Bool) : (reverseLetters X).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reverseLetters,ih]

noncomputable def wordInitialPole {n : ℕ} (α β b : ℝ) (X : Fin n → Bool) : Prop :=
  let e : Fin n → ℝ := fun _ => 1
  InitialPole (β/α) (b/β) (reverseLetters X) (negIndex (massPencil β (-b) X e))
    (omega b (massPencil α b X e) e) (omega b (massPencil (-β) b X e) e)

theorem matrix_integer_alternative {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α β b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hn : 0<n) (sym : A.IsHermitian) (ha : 0<α) (hp : 0<β) (hb : 0<b)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (large : b*n<α)
    (RX : RegularPrefix (-β) b X (fun _ => 1)) (RY : RegularPrefix (-β) b Y (fun _ => 1))
    (hi : α<sSup (spectrum ℝ A)) (lo : sInf (spectrum ℝ A)< -β)
    (mix : HasYX X ∨ HasYX Y) :
    FiveRunTest (β/α) b (b/β*n) (b/β) ∨ wordInitialPole α β b X ∨ wordInitialPole α β b Y := by
  have len : l+m=n := by simpa using Fintype.card_congr E
  have lr : (l:ℝ)+(m:ℝ)=n := by exact_mod_cast len
  have big {k : ℕ} (h : k ≤ n) : b*(∑ _ : Fin k, (1:ℝ)^2)<α := by
    simpa using (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hb.le).trans_lt large
  have hX := big (k:=l) (by omega)
  have hY := big (k:=m) (by omega)
  have top := (top_pair_test E X Y _ _ hn sym hb enc hX hY).1 hi
  have bot := (bottom_pair_test E X Y _ _ hn sym hb enc RX RY).1 lo
  have tx := integer_matrix_trace ha hp X (top_regular_of_mass X _ hb.le hX) RX
  have ty := integer_matrix_trace ha hp Y (top_regular_of_mass Y _ hb.le hY) RY
  have B {k : ℕ} (W : Fin k → Bool) (hk : k ≤ n) : β/α*(b/β*(reverseLetters W).length)<1 := by
    rw [reverseLetters_length,←mul_assoc,show β/α*(b/β)=b/α by field_simp,div_mul_eq_mul_div,div_lt_one ha]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb.le).trans_lt large
  have bx := B X (by omega)
  have by' := B Y (by omega)
  rcases mix with H|H
  · rcases integer_pair_alternative (div_pos hp ha) (div_pos hb hp) hb tx ty bx by'
      (mixedLetters_of_hasYX X H) top bot with ok|ex
    · exact Or.inl (by simpa only [reverseLetters_length,←mul_add,lr] using ok)
    · exact Or.inr (Or.inl ex)
  · rw [add_comm] at top
    let c := negIndex (massPencil β (-b) X (fun _ => 1))
    let j := negIndex (massPencil β (-b) Y (fun _ => 1))
    have flip : 2 ≤ j+c ∨ (j+c=1 ∧ 2-b<omega b (massPencil (-β) b Y (fun _ => 1)) (fun _ => 1)+
        omega b (massPencil (-β) b X (fun _ => 1)) (fun _ => 1)) := by
      dsimp [c,j]; simpa only [add_comm] using bot
    rcases integer_pair_alternative (div_pos hp ha) (div_pos hb hp) hb ty tx by' bx
      (mixedLetters_of_hasYX Y H) top flip with ok|ex
    · exact Or.inl (by simpa only [reverseLetters_length,←mul_add,add_comm (m:ℝ),lr] using ok)
    · exact Or.inr (Or.inr ex)

end RightSpread.WordFlow
end

-- module SpectralWindow
section
namespace RightSpread.WordFlow
open Matrix RightCore NLA.Statements.SP08 Set Filter
open scoped Topology
noncomputable section

theorem interval_top_window {n : ℕ} {b : ℝ} (hn : 0<n) (hb : b<1)
    {A : Matrix (Fin n) (Fin n) ℝ} (mem : EntryInterval (1-b) A) :
    (1-b)*n ≤ sSup (spectrum ℝ A) ∧ sSup (spectrum ℝ A) ≤ n := by
  have sym : A.IsHermitian := mem.1
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have row (i : Fin n) : (1-b)*n  ≤  ∑ j, A i j := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (mem.2 i j).1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith only [h,mul_comm (n:ℝ) (1-b)]
  have low := (rayleigh_bounds sym (fun _ => 1)).2
  have norm : normSq (fun _ : Fin n => (1:ℝ))=n := by simp [normSq_eq]
  rw [norm] at low
  have form : quadratic A (fun _ => 1)=∑ i, ∑ j, A i j := by simp [quadratic,dotProduct,mulVec]
  rw [form] at low
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have lower : (1-b)*n ≤ sSup (spectrum ℝ A) := (mul_le_mul_iff_left₀ hn').mp
    (by linarith only [sum,low,mul_comm (n:ℝ) ((1-b)*n)])
  have nz (i j) : 0 ≤ A i j := (sub_pos.mpr hb).le.trans (mem.2 i j).1
  obtain ⟨f,hf,nf,ef⟩ := positive_top hn sym nz
  have ub := quadratic_eigen ef
  rw [nf,mul_one] at ub
  have H (i j) : f i*(A i j*f j) ≤ f i*f j :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf j) (mem.2 i j).2) (hf i)
  have lim : quadratic A f ≤ (∑ i,f i)^2 := by
    unfold quadratic dotProduct mulVec
    simp only [dotProduct,Finset.mul_sum,pow_two,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by simpa only [mul_comm (f j) (f i)] using H i j))
  have C := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at C
  rw [←normSq_eq,nf,mul_one] at C
  exact ⟨lower,ub ▸ lim.trans C⟩

theorem maximizer_bottom_negative {n : ℕ} {b : ℝ} (hn : 2 ≤ n) (hb : 0<b) (hB : b<1)
    {A : Matrix (Fin n) (Fin n) ℝ} (mem : EntryInterval (1-b) A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A) :
    sInf (spectrum ℝ A)<0 := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have C := hm _ (RightSpread.cand_mem (show 1-b ≤ 1 by linarith) n 1)
  rw [RightSpread.candidate_value (show 1-b<1 by linarith) Nat.zero_lt_one (by omega : 1<n)] at C
  have better : (n:ℝ)^2<candSq n 1 (1-b) := by
    unfold candSq; push_cast
    nlinarith only [mul_pos hb (by linarith : 0<2*(n:ℝ)-(4-b))]
  have val : (n:ℝ)<Real.sqrt (candSq n 1 (1-b)) := (Real.lt_sqrt (Nat.cast_nonneg n)).2 better
  have hi := (interval_top_window (by omega) hB mem).2
  unfold spread at C
  linarith

/-- Every upward improvement of the top eigenvalue among the finitely many
endpoint matrices has a positive bottom-eigenvalue separation at a maximizer. -/
theorem strict_pair_window {n : ℕ} {b U : ℝ} (hn : 2 ≤ n) (hb : 0<b) (hB : b<1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (mem : EntryInterval (1-b) A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (gap : U<spread A) :
    ∃ α β : ℝ, 0<β ∧ b*n<α ∧ U<α+β ∧ α<sSup (spectrum ℝ A) ∧ sInf (spectrum ℝ A)< -β ∧
      (∀ k (_hk : k ≤ n) (X : Fin k → Bool), RegularPrefix (-β) b X (fun _ => 1)) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → (∀ i j, B i j=1-b ∨ B i j=1) →
        sSup (spectrum ℝ A)<sSup (spectrum ℝ B) → -β<sInf (spectrum ℝ B) := by
  classical
  have N : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let a := sSup (spectrum ℝ A)
  let d := sInf (spectrum ℝ A)
  have bot : d<0 := maximizer_bottom_negative hn hb (by linarith) mem hm
  have bn : b*n<a := (mul_lt_mul_of_pos_right (by linarith : b<1-b) N).trans_le
    (interval_top_window (by omega) (by linarith) mem).1
  have close : U+d<a := by change U<a-d at gap; linarith
  obtain ⟨α,low,hi⟩ := exists_between (max_lt bn close)
  have both := max_lt_iff.mp low
  let build (P : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if P i j then 1-b else 1
  have lim (P : Fin n → Fin n → Bool) : ∀ᶠ l in 𝓝[>] d,
      EntryInterval (1-b) (build P) → a<sSup (spectrum ℝ (build P)) → l<sInf (spectrum ℝ (build P)) := by
    by_cases h : EntryInterval (1-b) (build P) ∧ a<sSup (spectrum ℝ (build P))
    · have H := hm _ h.1
      change sSup (spectrum ℝ (build P))-sInf (spectrum ℝ (build P)) ≤ a-d at H
      have strict : d<sInf (spectrum ℝ (build P)) := by linarith only [H,h.2]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds strict)] with l hl using fun _ _ => hl
    · exact Eventually.of_forall (fun _ m x => (h ⟨m,x⟩).elim)
  have cof : 𝓝[>] d  ≤  cofinite := le_cofinite_iff_eventually_ne.mpr (by
    intro q; by_cases eq : q=d
    · subst q; filter_upwards [self_mem_nhdsWithin] with t ht using ne_of_gt ht
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show d ∈ ({q}ᶜ : Set ℝ) from Ne.symm eq)))
  have reg := (cofinite_all_integer_words n b).filter_mono cof
  have get : ∃ l : ℝ, d<l ∧ l<0 ∧ l<α-U ∧
      (∀ j : Fin (n+1), ∀ X : Fin j.val → Bool, RegularPrefix l b X (fun _ => 1)) ∧
      ∀ P, EntryInterval (1-b) (build P) → a<sSup (spectrum ℝ (build P)) → l<sInf (spectrum ℝ (build P)) := by
    apply Eventually.exists (f:=𝓝[>] d)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds bot),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith only [both.2] : d<α-U)),reg,eventually_all.mpr lim]
      with t ht ht0 close' good bounds using ⟨ht,ht0,close',good,bounds⟩
  obtain ⟨l,hd,h0,sl,R,H⟩ := get
  refine ⟨α,-l,neg_pos.mpr h0,both.1,by linarith,hi,by simpa,?_,?_⟩
  · intro k hk X; simpa using R ⟨k,Nat.lt_succ_of_le hk⟩ X
  · intro B m ep rise
    let P := fun i j => decide (B i j=1-b)
    have eq : build P=B := by
      ext i j; by_cases h : B i j=1-b
      · simp [build,P,h]
      · simpa only [build,P,decide_eq_true_eq,ite_eq_right h] using ((ep i j).resolve_left h).symm
    have Bnd := H P; rw [eq] at Bnd
    simpa using Bnd m rise

end
end RightSpread.WordFlow
end

-- module ExchangeMatrix
section
namespace RightSpread.WordFlow
open Matrix RightCore NLA.Statements.SP08
noncomputable section

/-- Reconstruct any pair of edited words on the original index set. -/
def editedPair {n l m : ℕ} (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool) (b : ℝ) :=
  (pairedMatrix X Y (fun _ => 1) (fun _ => 1) b).submatrix E.symm E.symm

theorem edited_encoding {n l m : ℕ} (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool) (b : ℝ) :
    (editedPair E X Y b).submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b := by
  ext i j; simp [editedPair,submatrix_apply]

theorem edited_endpoints {n l m : ℕ} (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    {b : ℝ} (hb : 0 ≤ b) : EntryInterval (1-b) (editedPair E X Y b) ∧
      ∀ i j, editedPair E X Y b i j=1-b ∨ editedPair E X Y b i j=1 := by
  let A := editedPair E X Y b
  have ep (i j) : A i j=1-b ∨ A i j=1 := by
    obtain ⟨i,rfl⟩ := E.surjective i; obtain ⟨j,rfl⟩ := E.surjective j
    change (A.submatrix E E) i j=_ ∨ (A.submatrix E E) i j=_
    rw [show A.submatrix E E=_ from edited_encoding E X Y b]
    cases i <;> cases j <;> simp [pairedMatrix,vecMulVec_apply,fromBlocks,massMask] <;> rename_i i j <;> first | cases h : X (max i j) <;> simp [h] | cases h : Y (max i j) <;> simp [h]
  refine ⟨⟨?_,fun i j => ?_⟩,ep⟩
  · ext i j
    obtain ⟨i,rfl⟩ := E.surjective i; obtain ⟨j,rfl⟩ := E.surjective j
    change (A.submatrix E E) j i=(A.submatrix E E) i j
    rw [show A.submatrix E E=_ from edited_encoding E X Y b]
    cases i <;> cases j <;> simp [pairedMatrix,vecMulVec_apply,fromBlocks,massMask,max_comm]
  · rcases ep i j with h|h <;> change A i j ∈ Set.Icc _ _ <;> rw [h] <;> constructor <;> linarith

theorem top_pair_equality {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hb : 0<b) (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (hX : b*(l:ℝ)<α) (hY : b*(m:ℝ)<α) (spec : α ∈ spectrum ℝ A) :
    omega b (massPencil α b X (fun _ => 1)) (fun _ => 1)+omega b (massPencil α b Y (fun _ => 1)) (fun _ => 1)=2-b := by
  let e : Fin l → ℝ := fun _ => 1
  let f : Fin m → ℝ := fun _ => 1
  have P := (top_regular_of_mass X e hb.le (by simpa [e] using hX)).full
  have Q := (top_regular_of_mass Y f hb.le (by simpa [f] using hY)).full
  have con := two_word_determinant P Q e f b
  have eq : (algebraMap ℝ _ α-A).submatrix E E=
      fromBlocks (massPencil α b X e) 0 0 (massPencil α b Y f)-vecMulVec (Sum.elim e f) (Sum.elim e f) := by
    change (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) α).submatrix E E - A.submatrix E E = _
    rw [enc,Algebra.algebraMap_eq_smul_one]
    ext i j; cases i <;> cases j <;> simp [e,f,massPencil,pairedMatrix,Matrix.submatrix_apply,Matrix.one_apply,fromBlocks] <;> ring
  have det : (algebraMap ℝ _ α-A).det=0 := by
    by_contra bad; exact (spectrum.notMem_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr bad))) spec
  rw [←eq,det_submatrix_equiv_self,det,mul_zero] at con
  have z := (mul_eq_zero.mp con.symm).resolve_left (mul_ne_zero (isUnit_iff_ne_zero.mp P) (isUnit_iff_ne_zero.mp Q))
  change omega b (massPencil α b X e) e+omega b (massPencil α b Y f) f=2-b
  linarith only [z]

end
end RightSpread.WordFlow
end

-- module IntegerExchange
section
namespace RightSpread.WordFlow

/-- Ordering of bottom states, first by number of poles and then by coordinate. -/
def BottomLE (c : ℕ) (v : ℝ) (j : ℕ) (V : ℝ) := c<j ∨ (c=j ∧ v ≤ V)

theorem bottomLE_y {c j : ℕ} {v V t : ℝ} (old : BottomLE c v j V) :
    BottomLE c (v+t) j (V+t) :=
  old.imp_right (fun h => ⟨h.1,by linarith only [h.2]⟩)

theorem bottomLE_x {c j : ℕ} {v V t : ℝ} (ht : 0<t)
    (reg : t*v≠1) (reg' : t*V≠1) (old : BottomLE c v j V) :
    BottomLE ((if 1<t*v then 1 else 0)+c) (xv v t)
      ((if 1<t*V then 1 else 0)+j) (xv V t) := by
  have diff : xv V t-xv v t=(V-v)/((1-t*V)*(1-t*v)) := by
    unfold xv; rw [div_sub_div _ _ (sub_ne_zero.mpr reg'.symm) (sub_ne_zero.mpr reg.symm)]; congr 1; ring
  have mono (le : v ≤ V) (den : 0<(1-t*V)*(1-t*v)) : xv v t ≤ xv V t :=
    sub_nonneg.mp (diff ▸ div_nonneg (sub_nonneg.mpr le) den.le)
  have split (a : ℝ) (h : t*a≠1) : xv a t+1/t=1/(t*(1-t*a)) := by
    unfold xv; rw [div_add_div _ _ (sub_ne_zero.mpr h.symm) ht.ne']; congr 1 <;> ring
  unfold BottomLE at *
  by_cases first : 1<t*v <;> by_cases second : 1<t*V <;> simp only [first,second,ite_true,ite_false,zero_add] <;>
    rcases old with lt|⟨rfl,le⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨rfl,mono le (mul_pos_of_neg_of_neg (sub_neg.mpr second) (sub_neg.mpr first))⟩
  · by_cases gap : 1+c<j
    · exact Or.inl gap
    · have d := lt_of_le_of_ne (le_of_not_gt second) reg'
      have below := one_div_neg.mpr (mul_neg_of_pos_of_neg ht (sub_neg.mpr first))
      have above := one_div_pos.mpr (mul_pos ht (sub_pos.mpr d))
      exact Or.inr ⟨by omega,by linarith only [below,above,split v reg,split V reg']⟩
  · exact (second (first.trans_le (mul_le_mul_of_nonneg_left le ht.le))).elim
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl lt
  · exact Or.inr ⟨rfl,mono le (mul_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt second) reg'))
      (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt first) reg)))⟩

theorem xu_strict {r t u U : ℝ} (hr : 0<r) (ht : 0 ≤ t) (hu : 0 ≤ u) (lt : u<U) :
    xu r u t<xu r U t := by
  change xAdvance r t u<xAdvance r t U
  have hU := hu.trans lt.le
  apply sub_pos.mp
  rw [xAdvance_difference hr.le ht hU hu]
  exact div_pos (sub_pos.mpr lt) (by positivity)

/-- Replacing a single X by Y strictly decreases the top coordinate. -/
theorem y_better_top {r t u : ℝ} (hr : 0<r) (ht : 0<t) (hu : 0<u) (hu1 : u ≤ 1) :
    u-r*t<xu r u t := by
  unfold xu; rw [lt_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hu1),hu1] : u^2 ≤ 1)
    (mul_pos hr ht).le
  nlinarith only [H,mul_pos (sq_pos_of_pos (mul_pos hr ht)) hu]

/-- Moving X left across a nonempty Y run strictly improves the top.
On the negative bottom sheet the reordered endpoint is at least the old one. -/
theorem xy_exchange {r η y a b : ℝ} (hr : 0<r) (he : 0<η) (hy : 0<y)
    (after : 0<a-r*y) (negative : b+y ≤ 0) :
    xu r a η-r*y<xu r (a-r*y) η ∧ xv (b+y) η ≤ xv b η+y := by
  have d := mul_pos hr hy
  have ha : 0<a := by linarith
  have top := xAdvance_difference hr.le he.le ha.le after.le
  change xu r a η-xu r (a-r*y) η=_ at top
  have den : 1<(1+r*η*a)*(1+r*η*(a-r*y)) :=
    one_lt_mul_of_lt_of_le (by linarith only [mul_pos (mul_pos hr he) ha])
      (by linarith only [mul_pos (mul_pos hr he) after])
  have less := (div_lt_iff₀ (zero_lt_one.trans den)).2
    (by nlinarith only [mul_lt_mul_of_pos_left den d] : a-(a-r*y)<r*y*((1+r*η*a)*(1+r*η*(a-r*y))))
  have hb : b ≤ 0 := by linarith
  have db : 1 ≤ 1-η*b := by linarith only [mul_nonpos_of_nonneg_of_nonpos he.le hb]
  have dc : 1 ≤ 1-η*(b+y) := by linarith only [mul_nonpos_of_nonneg_of_nonpos he.le negative]
  have den' := one_le_mul_of_one_le_of_one_le db dc
  have eq : xv (b+y) η-xv b η=y/((1-η*b)*(1-η*(b+y))) := by
    unfold xv; rw [div_sub_div _ _ (zero_lt_one.trans_le dc).ne' (zero_lt_one.trans_le db).ne']; congr 1 <;> ring
  have le := (div_le_iff₀ (zero_lt_one.trans_le den')).2 (le_mul_of_one_le_right hy.le den')
  exact ⟨by linarith only [top,less],by linarith only [eq,le]⟩

theorem replace_x_bottom {η v : ℝ} (he : 0<η) (hv : 0 ≤ v) (small : v+η ≤ 1) :
    η*v<1 ∧ xv v η ≤ v+η := by
  have v1 : v<1 := by linarith
  have he1 : η ≤ 1 := by linarith
  have pole : η*v<1 := (mul_le_of_le_one_left hv he1).trans_lt v1
  refine ⟨pole,?_⟩
  unfold xv; rw [div_le_iff₀ (sub_pos.mpr pole)]
  have H := mul_le_mul v1.le small (add_nonneg hv he.le) zero_le_one
  nlinarith only [mul_le_mul_of_nonneg_left H he.le]

end RightSpread.WordFlow
end

-- module WordEvaluation
section
namespace RightSpread.WordFlow

noncomputable def runUpper (r η a : ℝ) : List Bool → ℝ
  | [] => a
  | x::xs => if x then xu r (runUpper r η a xs) η else runUpper r η a xs-r*η

noncomputable def lowerStep (η : ℝ) (x : Bool) (s : ℕ × ℝ) : ℕ × ℝ :=
  if x then ((if 1<η*s.2 then 1 else 0)+s.1,xv s.2 η) else (s.1,s.2+η)

noncomputable def runLower (η : ℝ) (s : ℕ × ℝ) : List Bool → ℕ × ℝ
  | [] => s
  | x::xs => lowerStep η x (runLower η s xs)

def lowerRegular (η : ℝ) (s : ℕ × ℝ) : List Bool → Prop
  | [] => True
  | x::xs => lowerRegular η s xs ∧ (x=true → η*(runLower η s xs).2≠1)

theorem IntegerTrace.values {r η u v : ℝ} {xs : List Bool} {c : ℕ} (tr : IntegerTrace r η xs c u v) :
    runUpper r η 1 xs=u ∧ runLower η (0,1) xs=(c,v) ∧ lowerRegular η (0,1) xs := by
  induction tr with
  | start => exact ⟨rfl,rfl,trivial⟩
  | x _ reg ih => simp [runUpper,runLower,lowerStep,lowerRegular,ih.1,ih.2.1,ih.2.2,reg]
  | y _ ih => simp [runUpper,runLower,lowerStep,lowerRegular,ih.1,ih.2.1,ih.2.2]

theorem eval_append (r η a : ℝ) (s : ℕ × ℝ) (tail pre : List Bool) :
    runUpper r η a (tail++pre)=runUpper r η (runUpper r η a pre) tail ∧
    runLower η s (tail++pre)=runLower η (runLower η s pre) tail := by
  induction tail with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [runUpper,runLower,ih.1,ih.2]

theorem lowerRegular_append (η : ℝ) (s : ℕ × ℝ) (tail pre : List Bool) :
    lowerRegular η s (tail++pre) ↔ lowerRegular η s pre ∧ lowerRegular η (runLower η s pre) tail := by
  induction tail with
  | nil => simp [lowerRegular]
  | cons x xs ih => simp only [List.cons_append,lowerRegular,ih,(eval_append 0 η 0 s xs pre).2,
      and_assoc]

theorem bottomLE_run {η : ℝ} {a b : ℕ × ℝ} {xs : List Bool} (he : 0<η)
    (old : BottomLE a.1 a.2 b.1 b.2) (ra : lowerRegular η a xs) (rb : lowerRegular η b xs) :
    BottomLE (runLower η a xs).1 (runLower η a xs).2 (runLower η b xs).1 (runLower η b xs).2 := by
  induction xs with
  | nil => exact old
  | cons x xs ih =>
    have H := ih ra.1 rb.1
    cases x
    · exact bottomLE_y H
    · exact bottomLE_x he (ra.2 rfl) (rb.2 rfl) H

theorem upper_run_bounds {r η a : ℝ} (hr : 0<r) (he : 0<η) (h1 : a ≤ 1) (xs : List Bool)
    (cost : r*(η*xs.length)<a) : 0<runUpper r η a xs ∧ runUpper r η a xs ≤ 1 ∧
      a-r*(η*xs.length) ≤ runUpper r η a xs := by
  induction xs with
  | nil => simpa [runUpper,h1] using (show 0<a by simpa using cost)
  | cons x xs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at cost ⊢
    have c : r*(η*xs.length)<a := by nlinarith only [cost,mul_pos hr he]
    obtain ⟨lo,hi,H⟩ := ih c
    cases x
    · simp only [runUpper,ite_false,Bool.false_eq_true]
      exact ⟨by nlinarith only [cost,H],by linarith only [hi,mul_pos hr he],by nlinarith only [H]⟩
    · simp only [runUpper,ite_true]
      have delta := y_better_top hr he lo hi
      have den : 0<1+r*η*runUpper r η a xs := by positivity
      exact ⟨div_pos lo den,(div_le_one den).2 (by linarith only [hi,mul_pos (mul_pos hr he) lo]),
        by nlinarith only [delta,H]⟩

theorem upper_run_strict {r η a b : ℝ} (hr : 0<r) (he : 0<η) (ab : a<b) (hb : b ≤ 1)
    (xs : List Bool) (cost : r*(η*xs.length)<a) : runUpper r η a xs<runUpper r η b xs := by
  induction xs with
  | nil => exact ab
  | cons x xs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at cost
    have c : r*(η*xs.length)<a := by nlinarith only [cost,mul_pos hr he]
    cases x
    · exact sub_lt_sub_right (ih c) _
    · exact xu_strict hr he.le (upper_run_bounds hr he (ab.le.trans hb) xs c).1.le (ih c)

/-- Y is at least as fast as every letter in decreasing the top coordinate. -/
theorem upper_all_y {r η a : ℝ} (hr : 0<r) (he : 0<η) (h1 : a ≤ 1) (xs : List Bool)
    (cost : r*(η*xs.length)<a) : a-r*(η*xs.length) ≤ runUpper r η a xs :=
  (upper_run_bounds hr he h1 xs cost).2.2

theorem run_y_pow (r η a : ℝ) (s : ℕ × ℝ) (k : ℕ) :
    runUpper r η a (List.replicate k false)=a-r*(η*k) ∧
    runLower η s (List.replicate k false)=(s.1,s.2+η*k) := by
  induction k with
  | zero => simp [runUpper,runLower]
  | succ k ih =>
    simp only [List.replicate_succ,runUpper,runLower,lowerStep,ih.1,ih.2,Nat.cast_succ,Bool.false_eq_true,ite_false]
    constructor
    · ring
    · congr 1; ring

theorem run_negative_x {η a : ℝ} {c : ℕ} (he : 0<η) (ha : a<0) (k : ℕ) :
    (runLower η (c,a) (List.replicate k true)).1=c ∧ (runLower η (c,a) (List.replicate k true)).2<0 := by
  induction k with
  | zero => exact ⟨rfl,ha⟩
  | succ k ih =>
    have lt := mul_neg_of_pos_of_neg he ih.2
    have pre : ¬1<η*(runLower η (c,a) (List.replicate k true)).2 := by linarith
    simp only [List.replicate_succ,runLower,lowerStep,ite_true,ite_eq_right pre,zero_add]
    exact ⟨ih.1,div_neg_of_neg_of_pos ih.2 (by linarith only [lt])⟩

end RightSpread.WordFlow
end

-- module InitialMixedRun
section
namespace RightSpread.WordFlow

theorem mixed_append_no_y (tail pre : List Bool) (none : false∉pre) :
    MixedLetters (tail++pre) ↔ MixedLetters tail := by
  induction tail with
  | nil =>
    simp only [List.nil_append,MixedLetters,iff_false]
    intro h; exact none (mixed_false_mem h)
  | cons x xs ih =>
    simp only [List.cons_append,MixedLetters,ih,List.mem_append,or_iff_left none]

theorem first_mixed_x {xs : List Bool} (mixed : MixedLetters xs) :
    ∃ tail : List Bool, ∃ d k : ℕ, xs=tail ++ true::(List.replicate (d+1) false ++ List.replicate k true) := by
  induction xs with
  | nil => exact mixed.elim
  | cons a xs ih =>
    by_cases more : MixedLetters xs
    · obtain ⟨tail,d,k,eq⟩ := ih more
      exact ⟨a::tail,d,k,by rw [eq]; rfl⟩
    · obtain ⟨rfl,mem⟩ := mixed.resolve_left more
      obtain ⟨y,k,eq⟩ := pure_integer_runs more
      cases y with
      | zero => simp [eq] at mem
      | succ d => exact ⟨[],d,k,by simp [eq]⟩

/-- After a pure initial crossing there is a first X following Y. Its
predecessors consist of a negative sheet-one state and a positive Y-run. -/
theorem initial_mixed_run {r η u v : ℝ} {xs : List Bool} {c : ℕ} (he : 0<η)
    (H : InitialPole r η xs c u v) :
    ∃ tail base : List Bool, ∃ d : ℕ, xs=tail ++ true::(List.replicate (d+1) false ++ base) ∧
      (runLower η (0,1) base).1=1 ∧ (runLower η (0,1) base).2<0 := by
  obtain ⟨mix,pre,suf,a,b,j,eq,none,P,cross,F,idx⟩ := H
  have clean : false∉true::pre := by simp [none]
  rw [eq,mixed_append_no_y _ _ clean] at mix
  obtain ⟨tail,d,k,es⟩ := first_mixed_x mix
  let base := List.replicate k true ++ (true::pre)
  have B := P.values.2.1
  have neg : xv b η<0 := by
    have pos : 0<b := by by_contra! bad; linarith only [cross,mul_nonpos_of_nonneg_of_nonpos he.le bad]
    exact div_neg_of_pos_of_neg pos (sub_neg.mpr cross)
  have eval : runLower η (0,1) (true::pre)=(1,xv b η) := by simp [runLower,lowerStep,B,cross]
  have after := run_negative_x (c:=1) he neg k
  refine ⟨tail,base,d,?_,?_⟩
  · rw [eq,es]; simp [base,List.append_assoc]
  · dsimp only [base]; rw [(eval_append 0 η 0 (0,1) _ _).2,eval]; exact after

end RightSpread.WordFlow
end

-- module ExchangeSuffix
section
namespace RightSpread.WordFlow

noncomputable abbrev bottomOf (η : ℝ) (xs : List Bool) := runLower η (0,1) xs
noncomputable abbrev topOf (r η : ℝ) (xs : List Bool) := runUpper r η 1 xs

theorem upper_budget_split {r η : ℝ} (hr : 0<r) (he : 0<η) (post pre : List Bool)
    (budget : r*(η*(post++pre).length)<1) :
    r*(η*pre.length)<1 ∧ r*(η*post.length)<topOf r η pre := by
  simp only [List.length_append,Nat.cast_add] at budget
  have first : r*(η*pre.length)<1 := by
    nlinarith only [budget,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg post.length))]
  exact ⟨first,by nlinarith only [budget,(upper_run_bounds hr he le_rfl pre first).2.2]⟩

theorem exchange_common_suffix {r η : ℝ} (hr : 0<r) (he : 0<η) (post old new : List Bool)
    (len : new.length=old.length) (budget : r*(η*(post++old).length)<1)
    (top : topOf r η new<topOf r η old)
    (bottom : BottomLE (bottomOf η old).1 (bottomOf η old).2 (bottomOf η new).1 (bottomOf η new).2)
    (rOld : lowerRegular η (0,1) (post++old)) (rNew : lowerRegular η (0,1) (post++new)) :
    topOf r η (post++new)<topOf r η (post++old) ∧
    BottomLE (bottomOf η (post++old)).1 (bottomOf η (post++old)).2
      (bottomOf η (post++new)).1 (bottomOf η (post++new)).2 := by
  have nc : r*(η*(post++new).length)<1 := by simpa only [List.length_append,len] using budget
  have orig := (upper_budget_split hr he post old budget).1
  obtain ⟨U,B⟩ := eval_append r η 1 (0,1) post old
  obtain ⟨U',B'⟩ := eval_append r η 1 (0,1) post new
  unfold topOf bottomOf
  rw [U,U',B,B']
  exact ⟨upper_run_strict hr he top (upper_run_bounds hr he le_rfl old orig).2.1 post (upper_budget_split hr he post new nc).2,
    bottomLE_run he bottom ((lowerRegular_append ..).mp rOld).2 ((lowerRegular_append ..).mp rNew).2⟩

theorem reverseLetters_onto (xs : List Bool) {n : ℕ} (len : xs.length=n) :
    ∃ X : Fin n → Bool, reverseLetters X=xs := by
  subst n
  induction xs with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons x xs ih =>
    obtain ⟨X,h⟩ := ih
    let Y : Fin (xs.length+1) → Bool := Fin.lastCases x X
    have eq : Y ∘ Fin.castSucc=X := by funext i; simp [Y]
    exact ⟨Y,by change Y (Fin.last _) :: reverseLetters (Y ∘ Fin.castSucc)=_; rw [eq,h]; simp [Y]⟩

theorem y_run_append (r η : ℝ) (base : List Bool) (k : ℕ) :
    topOf r η (List.replicate k false ++ base)=topOf r η base-r*(η*k) ∧
    bottomOf η (List.replicate k false ++ base)=((bottomOf η base).1,(bottomOf η base).2+η*k) := by
  obtain ⟨h,j⟩ := eval_append r η 1 (0,1) (List.replicate k false) base
  exact ⟨h.trans (run_y_pow r η (topOf r η base) (bottomOf η base) k).1,j.trans (run_y_pow r η (topOf r η base) (bottomOf η base) k).2⟩

end RightSpread.WordFlow
end

-- module IntegerEdit
section
namespace RightSpread.WordFlow

/-- At any regular bottom test an initial-pole mixed word has a same-length
integer edit with a strictly smaller top coordinate at any admissible top clock.
The lower alternative is exactly the one needed with an uncrossed opposite word. -/
theorem integer_edit {r r₀ η u v : ℝ} {xs : List Bool} {c : ℕ}
    (hr : 0<r) (he : 0<η) (cost : r*(η*xs.length)<1)
    (initial : InitialPole r₀ η xs c u v)
    (allReg : ∀ ys : List Bool, ys.length=xs.length → lowerRegular η (0,1) ys) :
    ∃ ys : List Bool, ys.length=xs.length ∧ topOf r η ys<topOf r η xs ∧
      (BottomLE (bottomOf η xs).1 (bottomOf η xs).2 (bottomOf η ys).1 (bottomOf η ys).2 ∨
        (1 ≤ (bottomOf η ys).1 ∧ 1 ≤ (bottomOf η ys).2)) := by
  obtain ⟨post,base,d,eq,idx,neg⟩ := initial_mixed_run he initial
  let k := d+1
  let Y := List.replicate k false ++ base
  let old := true::Y
  change xs=post++old at eq
  subst xs
  let y : ℝ := η*k
  have hy : 0<y := by dsimp [y,k]; positivity
  let a := topOf r η base
  let b := (bottomOf η base).2
  have lo : bottomOf η base=(1,b) := Prod.ext idx rfl
  have yu : topOf r η Y=a-r*y := (y_run_append r η base k).1
  have yv : bottomOf η Y=(1,b+y) := by
    rw [show bottomOf η Y=_ from (y_run_append r η base k).2,idx]
  have oldcost := (upper_budget_split hr he post old cost).1
  have yc : r*(η*Y.length)<1 := by
    change r*(η*(true::Y).length)<1 at oldcost
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at oldcost
    nlinarith only [oldcost,mul_pos hr he]
  have ybounds := upper_run_bounds hr he le_rfl Y yc
  change 0<topOf r η Y ∧ topOf r η Y ≤ 1 ∧ _ at ybounds
  have pos : 0<a-r*y := yu ▸ ybounds.1
  have oldval : topOf r η old=xu r (a-r*y) η := by change xu r (topOf r η Y) η=_; rw [yu]
  have oldbot : bottomOf η old=((if 1<η*(b+y) then 1 else 0)+1,xv (b+y) η) := by
    change lowerStep η true (bottomOf η Y)=_; rw [yv]; rfl
  have common (new : List Bool) (len : new.length=old.length)
      (top : topOf r η new<topOf r η old)
      (lower : BottomLE (bottomOf η old).1 (bottomOf η old).2 (bottomOf η new).1 (bottomOf η new).2) :
      ∃ ys : List Bool, ys.length=(post++old).length ∧ topOf r η ys<topOf r η (post++old) ∧
        (BottomLE (bottomOf η (post++old)).1 (bottomOf η (post++old)).2 (bottomOf η ys).1 (bottomOf η ys).2 ∨
          (1 ≤ (bottomOf η ys).1 ∧ 1 ≤ (bottomOf η ys).2)) := by
    have total : (post++new).length=(post++old).length := by simp [len]
    have H := exchange_common_suffix hr he post old new len cost top lower (allReg _ rfl) (allReg _ total)
    exact ⟨post++new,total,H.1,Or.inl H.2⟩
  by_cases negative : b+y<0
  · let new := List.replicate k false ++ (true::base)
    have len : new.length=old.length := by simp [new,old,Y,k,Nat.add_assoc]
    have h := xy_exchange hr he hy pos negative.le
    have ou : topOf r η (true::base)=xu r a η := rfl
    have nu : topOf r η new=xu r a η-r*y := by
      change topOf r η (List.replicate k false ++ (true::base))=_
      rw [(y_run_append r η (true::base) k).1,ou]
    apply common new len (by rw [nu,oldval]; exact h.1)
    have bn : ¬1<η*b := by linarith only [mul_neg_of_pos_of_neg he neg]
    have yn : ¬1<η*(b+y) := by linarith only [mul_neg_of_pos_of_neg he negative]
    have val : bottomOf η (true::base)=(1,xv b η) := by
      change lowerStep η true (bottomOf η base)=_; rw [lo]; simp [lowerStep,bn]
    have nv : bottomOf η new=(1,xv b η+y) := by rw [(y_run_append r η (true::base) k).2,val]
    rw [oldbot,nv,ite_eq_right yn]; exact Or.inr ⟨rfl,h.2⟩
  have current := le_of_not_gt negative
  let new := false::Y
  have len : new.length=old.length := rfl
  have nu : topOf r η new=topOf r η Y-r*η := rfl
  have better : topOf r η new<topOf r η old := by
    change topOf r η Y-r*η<xu r (topOf r η Y) η
    exact y_better_top hr he ybounds.1 ybounds.2.1
  have nv : bottomOf η new=(1,b+y+η) := by change lowerStep η false (bottomOf η Y)=_; rw [yv]; rfl
  by_cases small : b+y+η ≤ 1
  · have h := replace_x_bottom he current small
    apply common new len better
    rw [oldbot,nv,ite_eq_right h.1.not_gt]; exact Or.inr ⟨rfl,h.2⟩
  let ys := List.replicate post.length false ++ new
  have full : ys.length=(post++old).length := by simp [ys,len]
  refine ⟨ys,full,?_,Or.inr ?_⟩
  · have up := upper_budget_split hr he post old cost
    have h1 := (upper_run_bounds hr he le_rfl old up.1).2.1
    have savings := upper_all_y hr he h1 post up.2
    change topOf r η ys < runUpper r η 1 (post++old)
    rw [(eval_append r η 1 (0,1) post old).1]
    change topOf r η (List.replicate post.length false ++ new)<_
    rw [(y_run_append r η new post.length).1]
    linarith only [better,savings]
  · change 1 ≤ (bottomOf η (List.replicate post.length false ++ new)).1 ∧
      1 ≤ (bottomOf η (List.replicate post.length false ++ new)).2
    rw [(y_run_append r η new post.length).2,nv]
    exact ⟨le_rfl,by dsimp; linarith only [lt_of_not_ge small,mul_nonneg he.le (Nat.cast_nonneg post.length)]⟩

end RightSpread.WordFlow
end

-- module InitialPoleContradiction
section
namespace RightSpread.WordFlow
open Matrix RightCore NLA.Statements.SP08
noncomputable section

private theorem bottom_edit_test {b v V w : ℝ} {c C j : ℕ} (hb : 0<b)
    (orig : 2 ≤ c+j ∨ (c+j=1 ∧ 2-b<v+w))
    (opposite : j=0 → 1 ≤ w)
    (edit : BottomLE c v C V ∨ (1 ≤ C ∧ 1 ≤ V)) :
    2 ≤ C+j ∨ (C+j=1 ∧ 2-b<V+w) := by
  rcases edit with (lt|⟨eq,le⟩)|⟨hit,large⟩
  · left; omega
  · subst C; rcases orig with H|⟨H,bot⟩
    · exact Or.inl H
    · exact Or.inr ⟨H,by linarith⟩
  · by_cases two : 2 ≤ C+j
    · exact Or.inl two
    · have zero : j=0 := by omega
      exact Or.inr ⟨by omega,by linarith only [hb,large,opposite zero]⟩

theorem initial_left_contradiction {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α β b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hn : 2 ≤ n) (hb : 0<b) (hB : b<1/2) (hp : 0<β)
    (mem : EntryInterval (1-b) A)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (regs : ∀ k (_hk : k ≤ n) (W : Fin k → Bool), RegularPrefix (-β) b W (fun _ => 1))
    (lo : sInf (spectrum ℝ A)< -β)
    (separate : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → (∀ i j, B i j=1-b ∨ B i j=1) →
      sSup (spectrum ℝ A)<sSup (spectrum ℝ B) → -β<sInf (spectrum ℝ B))
    (initial : wordInitialPole α β b X) : False := by
  have len : l+m=n := by simpa using Fintype.card_congr E
  have ll : l ≤ n := by omega
  have ml : m ≤ n := by omega
  have hn' : 0<n := by omega
  have N : 0<(n:ℝ) := by exact_mod_cast hn'
  let a := sSup (spectrum ℝ A)
  let η := b/β
  let r := β/a
  have large : b*n<a := (mul_lt_mul_of_pos_right (by linarith : b<1-b) N).trans_le
    (interval_top_window hn' (by linarith) mem).1
  have ha : 0<a := (mul_pos hb N).trans large
  have hr : 0<r := div_pos hp ha
  have he : 0<η := div_pos hb hp
  have bm {k : ℕ} (h : k ≤ n) : b*(k:ℝ)<a := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hb.le).trans_lt large
  have big {k : ℕ} (h : k ≤ n) : b*(∑ _ : Fin k,(1:ℝ)^2)<a := by simpa using bm h
  let e {k : ℕ} : Fin k → ℝ := fun _ => 1
  let cnt {k : ℕ} (W : Fin k → Bool) := negIndex (massPencil β (-b) W e)
  let U {k : ℕ} (W : Fin k → Bool) := omega b (massPencil a b W e) e
  let V {k : ℕ} (W : Fin k → Bool) := omega b (massPencil (-β) b W e) e
  have trace {k : ℕ} (W : Fin k → Bool) (hk : k ≤ n) :
      IntegerTrace r η (reverseLetters W) (cnt W) (U W) (V W) :=
    integer_matrix_trace ha hp W (top_regular_of_mass W _ hb.le (big hk)) (regs _ hk _)
  have clock {k : ℕ} (W : Fin k → Bool) (hk : k ≤ n) : r*(η*(reverseLetters W).length)<1 := by
    dsimp only [r,η]; rw [reverseLetters_length,←mul_assoc,show β/a*(b/β)=b/a by field_simp,
      div_mul_eq_mul_div,div_lt_one ha]; exact bm hk
  have allReg (ys : List Bool) (eq : ys.length=(reverseLetters X).length) : lowerRegular η (0,1) ys := by
    rw [reverseLetters_length] at eq
    obtain ⟨W,hW⟩ := reverseLetters_onto ys eq
    exact hW ▸ (trace W ll).values.2.2
  obtain ⟨ys,sz,rise,bottom⟩ := integer_edit hr he (clock X ll) initial allReg
  rw [reverseLetters_length] at sz
  obtain ⟨W,hW⟩ := reverseLetters_onto ys sz
  subst ys
  have old := (trace X ll).values
  have new := (trace W ll).values
  change runUpper r η 1 (reverseLetters W)<runUpper r η 1 (reverseLetters X) at rise
  rw [old.1,new.1] at rise
  unfold bottomOf at bottom
  rw [old.2.1,new.2.1] at bottom
  let B := editedPair E W Y b
  have adm := edited_endpoints E W Y hb.le
  have eqB := edited_encoding E W Y b
  have top : U X+U Y=2-b := top_pair_equality E X Y hb enc (bm ll) (bm ml) (spectrum_extremes hn' mem.1).2
  have imp : a<sSup (spectrum ℝ B) :=
    (top_pair_test E W Y e e hn' adm.1.1 hb eqB (big ll) (big ml)).2 (show U W+U Y<2-b by linarith only [top,rise])
  have bot : 2 ≤ cnt X+cnt Y ∨ (cnt X+cnt Y=1 ∧ 2-b<V X+V Y) :=
    (bottom_pair_test E X Y e e hn' mem.1 hb enc (regs _ ll _) (regs _ ml _)).1 lo
  have opp (hz : cnt Y=0) : 1 ≤ V Y := by
    rcases twoState_split hr ((trace Y ml).forget he.le) (clock Y ml) with ⟨_,Z⟩|⟨hit,_⟩
    · exact (zeroTrace_cost hr Z).1.large
    · omega
  have low := (bottom_pair_test E W Y e e hn' adm.1.1 hb eqB (regs _ ll _) (regs _ ml _)).2
    (bottom_edit_test hb bot opp bottom)
  exact (not_lt_of_ge low.le) (separate B adm.1 adm.2 imp)

theorem flip_paired {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b) :
    let F := (Equiv.sumComm (Fin m) (Fin l)).trans E
    A.submatrix F F=pairedMatrix Y X (fun _ => 1) (fun _ => 1) b := by
  ext i j
  have e := congrFun (congrFun enc ((Equiv.sumComm _ _) i)) ((Equiv.sumComm _ _) j)
  cases i <;> cases j <;> exact e

end
end RightSpread.WordFlow
end

-- module InitialPoleExclusion
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

/-- Integer exchange at an exceptional first pole. Every endpoint competitor
with a strictly better top eigenvalue is separated from this bottom test. -/
theorem exclude_initial_word {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α β b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hn : 2 ≤ n) (hb : 0<b) (hB : b<1/2) (hp : 0<β) (_large : b*n<α)
    (mem : EntryInterval (1-b) A)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (regs : ∀ k (_hk : k ≤ n) (W : Fin k → Bool), RegularPrefix (-β) b W (fun _ => 1))
    (lo : sInf (spectrum ℝ A)< -β)
    (separate : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → (∀ i j, B i j=1-b ∨ B i j=1) →
      sSup (spectrum ℝ A)<sSup (spectrum ℝ B) → -β<sInf (spectrum ℝ B))
    (initial : wordInitialPole α β b X ∨ wordInitialPole α β b Y) : False := by
  rcases initial with left|right
  · exact initial_left_contradiction E X Y hn hb hB hp mem enc regs lo separate left
  · exact initial_left_contradiction ((Equiv.sumComm (Fin m) (Fin l)).trans E) Y X hn hb hB hp mem
      (flip_paired E X Y enc) regs lo separate right

theorem mixed_five_upper_of_exchange {n : ℕ} {b U : ℝ} (hn : 2 ≤ n) (hb : 0<b) (hB : b<1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : EntryInterval (1-b) A)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (mixed : ¬ NoMixed (1-b) A)
    (bound : ∀ x y p z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ p → 1 ≤ (n:ℝ)*z → 1 ≤ (n:ℝ)*w →
      x+y+p+z+w=1 → (n:ℝ)*spread (fiveQuotient x y p z w b) ≤ U) : spread A ≤ U := by
  by_contra! gap
  obtain ⟨l,m,E,X,Y,eq⟩ := ordered_word_encoding ha.1 ends word
  have enc := encoded_paired E X Y eq
  have mix := encoded_hasYX hb.ne' E X Y eq mixed
  have size : l+m=n := by simpa using Fintype.card_congr E
  obtain ⟨α,β,hβ,large,ex,hi,lo,regs,sep⟩ := strict_pair_window hn hb hB ha hm gap
  have hn' : 0<n := by omega
  have hα := lt_of_le_of_lt (mul_nonneg hb.le (Nat.cast_nonneg n)) large
  rcases matrix_integer_alternative E X Y hn' ha.1 hα hβ hb enc large
    (regs l (by omega) X) (regs m (by omega) Y) hi lo mix with test|exception
  · exact (not_lt_of_ge ex.le) (normalized_five_run_upper hn' hα hβ hb large test bound)
  · exact exclude_initial_word E X Y hn hb hB hβ large ha enc regs lo sep exception

end
end RightSpread.WordFlow
end

-- module FarRounding
section
namespace RightSpread
open NLA.Statements.SP08

/-- A chart deficit with effective squared mass at least one exceeds integer rounding loss. -/
theorem four_margin_below_best {n k : ℕ} {b M D : ℝ}
    (hn : 2 ≤ n) (hb : 0 < b) (hB : b < 1) (best : IsBestSize n k (1-b))
    (hm : 0 ≤ M) (hmn : M ≤ n) (hd : 1 ≤ D) :
    4*M^2/(4-b)-(101/400)*b*(4-b)*D < candSq n k (1-b) := by
  have hc : 0 < 4-b := by linarith
  have H := best_rounding_loss hn hb hB best
  have hM : 4*M^2/(4-b) ≤ 4*(n:ℝ)^2/(4-b) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmn 2) (by norm_num)) hc.le
  have hp := mul_pos hb hc
  have he := mul_le_mul_of_nonneg_left hd hp.le
  nlinarith only [hM,H,hp,he]

/-- Both kinds of edge deficit apply when the branch conditions for that chart hold. -/
theorem four_edge_effective_mass {n : ℕ} {w b : ℝ} (hn : 21 ≤ n)
    (hw : 1 ≤ w) (far : 441 ≤ (n:ℝ)^2*b) :
    1 ≤ (min w ((n:ℝ)/21))^2 ∧ 1 ≤ b*((n:ℝ)/21)^2 := by
  have hnreal : (21:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (1:ℝ) ≤ min w ((n:ℝ)/21) :=
    le_min hw (by linarith only [hnreal])
  constructor
  · simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hm 2
  · nlinarith only [far]

/-- A competitive pair can keep its bottom threshold strictly above bn/10
when its top eigenvalue is at most n. -/
theorem best_sqrt_gt_tenth {n k : ℕ} {b : ℝ} (hn : 5 ≤ n)
    (hb : 0 < b) (hB : b < 1) (hk : IsBestSize n k (1-b)) :
    (n:ℝ)+b*n/10 < Real.sqrt (candSq n k (1-b)) := by
  have H := best_taylor_loss (by omega) hb hB hk
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (25:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-5),hn']
  have hp : 0 ≤ (n:ℝ)^2*b^2 := by positivity
  by_contra! bad
  have diff := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2*(n:ℝ) by positivity)
  nlinarith only [diff,H,mul_le_mul_of_nonneg_right hn2 hb.le,hp,hb]

end RightSpread
end

-- module FarWindow
section
namespace RightSpread.WordFlow
open NLA.Statements.SP08

/-- The far comparison level with penalty `P`: `4n²/(4−b) − (P/400)·b(4−b)`. The tail table uses `P = 101`;
the middle table (`MidTable`) uses `P = penalty n b`. -/
noncomputable def farLevelP (P n b : ℝ) : ℝ :=
  4*n^2/(4-b) - (P/400)*b*(4-b)

theorem farLevel_lt_best {n k : ℕ} {b : ℝ} (hn : 2 ≤ n) (hb : 0 < b)
    (hB : b < 1) (hk : IsBestSize n k (1-b)) : farLevelP 101 n b < candSq n k (1-b) := by
  simpa [farLevelP] using four_margin_below_best (M:=(n:ℝ)) (D:=1) hn hb hB hk
    (Nat.cast_nonneg _) le_rfl le_rfl

/-- Condition (X): when both words cross, the pair `α + β` is held below the far level as soon as
`1600·M²·b > P·((4−b)(8−b))²`. -/
theorem double_cost_below_farLevel {α β b M P : ℝ} (ha : 0 < α) (hβ : 0 < β)
    (hb : 0 < b) (hB : b < 1) (far : 1600*M^2*b > P*((4-b)*(8-b))^2)
    (cost : 2*β/b+(2/(1+β/α)-(2-b))/(b/α) ≤ M) :
    (α+β)^2 < farLevelP P M b := by
  rw [double_cost_identity ha hβ hb] at cost
  have hsum : α+β ≤ 8*M/(8-b) := by
    apply (le_div_iff₀ (by linarith : 0 < 8-b)).2
    nlinarith only [cost,show 0 ≤ 2*(α-(4-b)*(α+β)/4)^2/(b*(α+β)) by positivity]
  have h4 : 0 < 4-b := by linarith
  have h8 : 0 < 8-b := by linarith
  have hnum : 0 < b*(1600*M^2*b - P*((4-b)*(8-b))^2) :=
    mul_pos hb (sub_pos.mpr far)
  have hid : (400*(4-b)*(8-b)^2)*(farLevelP P M b - (8*M/(8-b))^2) =
      b*(1600*M^2*b - P*((4-b)*(8-b))^2) := by
    unfold farLevelP
    field_simp
    ring
  have hgap := pos_of_mul_pos_right (hnum.trans_eq hid.symm)
    (show 0 ≤ 400*(4-b)*(8-b)^2 by positivity)
  exact (pow_le_pow_left₀ (add_pos ha hβ).le hsum 2).trans_lt (sub_pos.mp hgap)

end RightSpread.WordFlow
end

-- module FarSpectralWindow
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

theorem far_strict_window {n k : ℕ} {b P : ℝ} (hn2 : 2 ≤ n) (hb : 0 < b)
    (hB : b < 1/2) (g : farLevelP P n b < candSq n k (1-b))
    (low : (n:ℝ)+b*n/10 < Real.sqrt (candSq n k (1-b)))
    {A : Matrix (Fin n) (Fin n) ℝ} (mem : EntryInterval (1-b) A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (competitive : Real.sqrt (candSq n k (1-b)) ≤ spread A) :
    ∃ α β : ℝ, b*n/10 < β ∧ 0 < β ∧ b*n < α ∧ farLevelP P n b < (α+β)^2 ∧
      α < sSup (spectrum ℝ A) ∧ sInf (spectrum ℝ A) < -β ∧
      (∀ k (_ : k ≤ n) (X : Fin k → Bool), RegularPrefix (-β) b X (fun _ => 1)) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → (∀ i j, B i j=1-b ∨ B i j=1) →
        sSup (spectrum ℝ A)<sSup (spectrum ℝ B) → -β<sInf (spectrum ℝ B) := by
  have hsmall : b < 1 := by linarith
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : 0 < Real.sqrt (candSq n k (1-b)) := (by positivity : 0 ≤ (n:ℝ)+b*n/10).trans_lt low
  have sq : Real.sqrt (farLevelP P n b) < Real.sqrt (candSq n k (1-b)) := by
    by_cases h : 0 ≤ farLevelP P n b
    · exact Real.sqrt_lt_sqrt h g
    · simpa [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)] using hp
  obtain ⟨α,β,hβ,large,ex,hi,lo,reg,sep⟩ :=
    strict_pair_window hn2 hb hB mem hm ((max_lt sq low).trans_le competitive)
  have htop := (interval_top_window (by omega) hsmall mem).2
  obtain ⟨hab,ht⟩ := max_lt_iff.mp ex
  have lower : b*n/10 < β := by linarith only [ht,hi,htop]
  have sqbound := mul_self_lt_mul_self (Real.sqrt_nonneg _) hab
  refine ⟨α,β,lower,hβ,large,?_,hi,lo,reg,sep⟩
  by_cases h : 0 ≤ farLevelP P n b
  · nlinarith only [sqbound,Real.sq_sqrt h]
  · exact (lt_of_not_ge h).trans_le (sq_nonneg _)

end RightSpread.WordFlow
end

-- module ProtectedFourQuotient
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08
noncomputable section

/-- The lower bound m on the uncrossed X duration is measured on the bottom clock. -/
def FourRunTestFrom (r b D m : ℝ) : Prop :=
  ∃ Q K x y U V : ℝ, 0<Q ∧ 0≤K ∧ 0≤x ∧ 0≤y ∧ m≤x ∧
    1+Q+K+x+y=D ∧ UncrossedLayout r x y U V ∧
    1/(1+r*(1+Q))-r*K+U<2-b ∧ 2-b< -(1/Q)+K+V

/-- Bottom-clock units for the four-block order X,Y | Y,X.
All terminal Y duration has been placed in the first word. -/
theorem four_run_reorder_from {r b D m : ℝ} (_hr : 0<r) (H : FourRunTestFrom r b D m) :
    ∃ Q K z w : ℝ, 0<Q ∧ 0≤K ∧ 0≤z ∧ 0≤w ∧ m≤w ∧ 1+Q+K+z+w=D ∧
      r*z<1 ∧ w*(1+z)<1 ∧
      afterXYTop r (1+Q) K + xu r (1-r*z) w < 2-b ∧
      2-b < afterXYBottom (1+Q) K + xv (1+z) w := by
  obtain ⟨Q,K,x,y,U,V,hQ,hK,hx,hy,hmin,tot,layout,top,bot⟩ := H
  have eq : 1/(1-(1+Q))= -(1/Q) := by rw [show 1-(1+Q)= -Q by ring]; simp
  rcases layout with ⟨lt,hu,hv⟩|⟨rt,pole,hu,hv⟩
  · refine ⟨Q,K+y,0,x,hQ,add_nonneg hK hy,le_rfl,hx,hmin,by linarith,by simp,by simpa,?_,?_⟩
    · rw [hu] at top
      simp only [afterXYTop,mul_zero,sub_zero,xu,mul_one,mul_add r K y]
      linarith only [top,mul_add r K y,mul_add r 1 Q,mul_one r]
    · rw [hv] at bot
      simp only [afterXYBottom,eq,add_zero,xv,mul_one]
      linarith only [bot]
  · refine ⟨Q,K,y,x,hQ,hK,hy,hx,hmin,by linarith,rt,pole,?_,?_⟩
    · simpa only [afterXYTop,hu] using top
    · simpa only [afterXYBottom,eq,hv] using bot

theorem four_run_quotient_from {α β b M minX : ℝ} (ha : 0<α) (hβ : 0<β) (hb : 0<b)
    (mass : b*M<α) (test : FourRunTestFrom (β/α) b (b/β*M) (b/β*minX)) :
    ∃ x y z w : ℝ, β/b<x ∧ 0≤y ∧ 0≤z ∧ 0≤w ∧ minX≤w ∧ x+y+z+w=M ∧
      α+β < spread (fiveQuotient x y 0 z w b) := by
  let r := β/α
  let η := b/β
  have hr : 0<r := div_pos hβ ha
  have hη : 0<η := div_pos hb hβ
  obtain ⟨Q,K,z,w,hQ,hK,hz,hw,hmin,total,zt,wt,upper,lower⟩ := four_run_reorder_from hr test
  let x := (1+Q)/η
  let y := K/η
  let Z := z/η
  let W := w/η
  have scale (a : ℝ) : b/β*(a/η)=a := by change η*(a/η)=a; field_simp
  have sum : x+y+Z+W=M := by
    dsimp only [x,y,Z,W]; rw [←add_div,←add_div,←add_div]
    exact (div_eq_iff hη.ne').2 (by simpa [η,mul_comm] using total)
  have hx : 0≤x := div_nonneg (by linarith) hη.le
  have hy : 0≤y := div_nonneg hK hη.le
  have hZ : 0≤Z := div_nonneg hz hη.le
  have hW : 0≤W := div_nonneg hw hη.le
  have hlarge : β/b<x := by
    have e : β/b=1/η := by dsimp [η]; simp
    rw [e]; exact (div_lt_div_iff_of_pos_right hη).2 (by linarith)
  have hWmin : minX ≤ W := (le_div_iff₀ hη).2 (by simpa [mul_comm,η] using hmin)
  refine ⟨x,y,Z,W,hlarge,hy,hZ,hW,hWmin,sum,?_⟩
  have L := xy_realized ha hβ hb.le hx hy (scale (1+Q)) (scale K) (by linarith : 1+Q≠1)
  have val : afterXYTop r 0 z=1-r*z := by simp [afterXYTop]
  have vval : afterXYBottom 0 z=1+z := by simp [afterXYBottom]
  have R := xyxy_realized ha hβ hb.le (p:=0) le_rfl hZ hW (mul_zero η) (scale z) (scale w) (by norm_num)
    (show 0≤afterXYTop r 0 z by rw [val]; linarith)
    (show w*afterXYBottom 0 z≠1 by rw [vval]; exact wt.ne)
  change RealizedWord α β b _ _ _ (xu r (afterXYTop r 0 z) w) _ at R
  rw [val,vval] at R
  have a : b*(x+y)<α := (mul_le_mul_of_nonneg_left (by linarith only [sum,hZ,hW]) hb.le).trans_lt mass
  have d : b*(0+Z+W)<α := (mul_le_mul_of_nonneg_left (by linarith only [sum,hx,hy]) hb.le).trans_lt mass
  apply five_realized_spread hx hy le_rfl hZ hW hb a d L R upper
  right
  exact ⟨by simp [show 1<1+Q by linarith,wt.not_gt],lower⟩

end
end RightSpread.WordFlow
end

-- module FarLastLayout
section
namespace RightSpread.WordFlow

theorem uncrossed_last_layout {r T u v s : ℝ} (hr : 0<r) (Z : ZeroTrace r T u v)
    (hs : 0≤ s) (pole : s*v<1) :
    ∃ x y : ℝ, s≤x ∧ 0≤y ∧ x+y≤T+s ∧ UncrossedLayout r x y (xu r u s) (xv v s) := by
  let U := xu r u s
  let V := xv v s
  have Z' : ZeroTrace r (T+s) U V := Z.x s hs pole
  obtain ⟨S,_⟩ := zeroTrace_cost hr Z'
  have hv := lt_of_lt_of_le zero_lt_one S.large
  rcases compress_last_x hr Z hs pole with ⟨t,h,ht,ht1,hh,cost,hu,hv'⟩ | ⟨t,h,ht,ht1,hh,cost,ev,eu⟩
  · exact ⟨t,h,ht,hh,cost,Or.inl ⟨ht1,hu,hv'⟩⟩
  let x := h/r
  let y := t/r
  have hx : s≤x := (le_div_iff₀ hr).2 (by simpa [mul_comm] using hh)
  have hxpos : 0 ≤ x := hs.trans hx
  have hy : 0≤y := div_nonneg ht hr.le
  have rt : r*y=t := by dsimp [y]; field_simp
  have rh : r*x=h := by dsimp [x]; field_simp
  have time : x+y≤T+s := (mul_le_mul_iff_right₀ hr).mp (by rw [mul_add,rt,rh]; linarith)
  have vs : 1/V=1/(1+y)-x := by simpa [y,x,div_eq_mul_inv,mul_comm] using ev
  have us : 1/U=1/(1-r*y)+r*x := by rw [rt,rh]; exact eu
  have yden : 0<1+y := by linarith
  have tden : 0<1-r*y := by linarith
  have small : x<1/(1+y) := by linarith only [vs,one_div_pos.mpr hv]
  have pole : x*(1+y)<1 := (lt_div_iff₀ yden).mp small
  refine ⟨x,y,hx,hy,time,Or.inr ⟨by linarith,pole,?_,?_⟩⟩
  · change U = xu r (1-r*y) x
    unfold xu
    have d : 0<1+r*x*(1-r*y) := by positivity
    apply (eq_div_iff d.ne').2
    field_simp [S.pos.ne',tden.ne'] at us
    nlinarith only [us]
  · change V = xv (1+y) x
    unfold xv
    apply (eq_div_iff (sub_pos.mpr pole).ne').2
    field_simp [hv.ne',yden.ne'] at vs
    nlinarith only [vs]

theorem four_from_layout {r b T S u v U V m x y tail : ℝ} {c : ℕ}
    (hr : 0<r) (hb : 0<b) (one : TwoStateTrace r T c u v) (budget : r*T<1)
    (hit : 0<c) (large : 1≤V) (htail : 0≤tail)
    (hm : 0≤ m) (hx : m≤x) (hy : 0≤y) (hxy : x+y≤S) (lay : UncrossedLayout r x y U V)
    (top : u+(U-r*tail)<2-b) (bot : 1<c ∨ 2-b<v+(V+tail)) :
    FourRunTestFrom r b (T+(S+tail)) m := by
  let goal := if 1<c then 1 else min 1 v
  have cap : goal≤1 := by dsimp [goal]; split <;> simp
  have reach : 1<c ∨ goal≤v := by
    by_cases h : 1<c
    · exact Or.inl h
    · exact Or.inr (by simpa [goal,h] using min_le_right 1 v)
  have bot' : 2-b-V-tail<goal := by
    dsimp [goal]; split_ifs with h
    · linarith
    · exact lt_min (by linarith) (by linarith only [bot.resolve_left h])
  obtain ⟨Q,K,hQ,hK,cost,hu,hv⟩ := crossed_word_compress hr one budget hit cap reach
  let K' := T+(S+tail)-(1+Q+x+y)
  have le : K+tail≤K' := by dsimp [K']; linarith only [hxy,cost]
  refine ⟨Q,K',x,y,U,V,hQ,(add_nonneg hK htail).trans le,hm.trans hx,hy,hx,by dsimp [K']; ring,lay,?_,?_⟩
  · linarith only [hu,top,mul_le_mul_of_nonneg_left le hr.le,mul_add r K tail]
  · linarith only [le,bot',hv]

end RightSpread.WordFlow
end

-- module FarIntegerWord
section
namespace RightSpread.WordFlow

private theorem last_integer_x {xs : List Bool} (hit : true ∈ xs) :
    ∃ k ys, xs = List.replicate k false ++ true::ys := by
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    cases a
    · obtain ⟨k,ys,h⟩ := ih (by simpa using hit)
      exact ⟨k+1,ys,by simp [List.replicate_succ,h]⟩
    · exact ⟨0,xs,by simp⟩

theorem crossed_with_integer_x {r η b T u v U V : ℝ} {c : ℕ} {ys : List Bool}
    (hr : 0<r) (he : 0<η) (hb : 0<b) (one : TwoStateTrace r T c u v)
    (budget : r*T<1) (hit : 0<c) (two : IntegerTrace r η ys 0 U V)
    (cost : r*(η*ys.length)<1) (hasX : true ∈ ys)
    (top : u+U<2-b) (bot : 1<c ∨ 2-b<v+V) :
    FourRunTestFrom r b (T+η*ys.length) η := by
  obtain ⟨k,rest,eq⟩ := last_integer_x hasX
  subst ys
  obtain ⟨a,d,P,eu,ev⟩ := strip_integer_y two
  have pcost : r*(η*(List.replicate 1 true ++ rest).length)<1 := by
    simp only [List.length_append,List.length_replicate,List.length_cons,Nat.cast_add,Nat.cast_one] at cost ⊢
    nlinarith only [cost, mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg k))]
  have P' : IntegerTrace r η (List.replicate 1 true ++ rest) 0 a d := P
  obtain ⟨a₀,d₀,Q,pole,ux,vx⟩ := strip_integer_x_zero hr he.le P' pcost
  simp only [Nat.cast_one,mul_one] at pole ux vx
  have cQ : r*(η*rest.length)<1 := by
    simp only [List.length_append,List.length_replicate,Nat.cast_add,Nat.cast_one] at pcost
    nlinarith only [pcost,mul_pos hr he]
  have Z := ((twoState_split hr (Q.forget he.le) cQ).resolve_right (by omega)).2
  obtain ⟨x,y,hx,hy,hxy,lay⟩ := uncrossed_last_layout hr Z he.le pole
  have high := (zeroTrace_cost hr (Z.x η he.le pole)).1.large
  rw [eu,ux] at top
  rw [ev,vx] at bot
  have H := four_from_layout hr hb one budget hit high (mul_nonneg he.le (Nat.cast_nonneg k))
    he.le hx hy hxy lay top bot
  convert H using 2; simp [List.length_append,List.length_replicate,List.length_cons]; ring

end RightSpread.WordFlow
end

-- module FarSingleTest
section
namespace RightSpread.WordFlow

def FiveRunTestLeft (r b D δ : ℝ) (left : ℝ) : Prop :=
  ∃ y p z w : ℝ, 0 ≤ left ∧ 0 ≤ y ∧ 0 ≤ p ∧ δ ≤ z ∧ δ ≤ w ∧ left+y+p+z+w=D ∧
    left≠1 ∧ p<1 ∧ 0 ≤ afterXYTop r p z ∧ w*afterXYBottom p z≠1 ∧
    afterXYTop r left y + xu r (afterXYTop r p z) w < 2-b ∧
    let c : ℕ := (if 1<left then 1 else 0)+(if 1<w*afterXYBottom p z then 1 else 0)
    2 ≤ c ∨ (c=1 ∧ 2-b<afterXYBottom left y+xv (afterXYBottom p z) w)

theorem protected_with_fixed_xy {r b D T δ u G x y : ℝ}
    (hr : 0<r) (_hd : 0 ≤ δ) (P : ProtectedCrossed r D δ u G)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (time : x+y ≤ T) (reg : x≠1)
    (top : afterXYTop r x y+u<2-b) (bot : 1<x ∨ 2-b<afterXYBottom x y+G) :
    FiveRunTestLeft r b (T+D) δ x := by
  obtain ⟨p,z,H,k,hp,hp1,hz,hH,hk,dur,pos,hit,upper,lower⟩ := P
  let Y := T+D-(x+p+z+H)
  have free : y+k ≤ Y := by dsimp [Y]; linarith only [time,dur]
  refine ⟨Y,p,z,H,hx,(add_nonneg hy hk).trans free,hp,hz,hH,by dsimp [Y]; ring,reg,hp1,
    pos.le,hit.ne',?_,?_⟩
  · unfold afterXYTop at top ⊢
    change xu r (1/(1+r*p)-r*z) H-r*k ≤ u at upper
    linarith only [top,upper,mul_le_mul_of_nonneg_left free hr.le,mul_add r y k]
  · by_cases cross : 1<x
    · left; simp [cross,hit]
    · right; refine ⟨by simp [cross,hit],?_⟩
      have ok := bot.resolve_left cross
      change 2-b<1/(1-x)+Y+xv (afterXYBottom p z) H
      change 2-b<1/(1-x)+y+G at ok
      linarith only [ok,free,lower]

end RightSpread.WordFlow
end

-- module FarTraceAlternative
section
namespace RightSpread.WordFlow

def FarTraceOutcome (r b D η : ℝ) : Prop :=
  2*r+2/(1+r)-(2-b) ≤ r*D ∨ FourRunTestFrom r b D η ∨ FiveRunTestLeft r b D η 0

private theorem mixed_has_x {xs : List Bool} (h : MixedLetters xs) : true ∈ xs := by
  induction xs with
  | nil => exact h.elim
  | cons a xs ih =>
    rcases h with h|⟨ha,_⟩
    · exact List.mem_cons_of_mem _ (ih h)
    · simp [ha]

private theorem all_y_state {r η U V : ℝ} {xs : List Bool}
    (tr : IntegerTrace r η xs 0 U V) (pure : true ∉ xs) :
    U = 1-r*(η*xs.length) ∧ V = 1+η*xs.length := by
  have rep (zs : List Bool) (pure : true ∉ zs) : zs = List.replicate zs.length false := by
    induction zs with
    | nil => rfl
    | cons a xs ih =>
      cases a with
      | true => simp at pure
      | false =>
        have q := ih (by simpa using pure)
        simpa [List.replicate_succ] using congrArg (false :: ·) q
  have eq := rep xs pure
  have t : IntegerTrace r η (List.replicate xs.length false ++ []) 0 U V := by
    simpa only [List.append_nil,←eq] using tr
  obtain ⟨a,d,P,eu,ev⟩ := strip_integer_y t
  cases P
  exact ⟨eu,ev⟩

theorem far_integer_alternative {r η b u v U V : ℝ} {xs ys : List Bool} {c j : ℕ}
    (hr : 0<r) (he : 0<η) (hb : 0<b) (X : IntegerTrace r η xs c u v) (Y : IntegerTrace r η ys j U V)
    (bX : r*(η*xs.length)<1) (bY : r*(η*ys.length)<1)
    (mix : MixedLetters xs) (top : u+U<2-b) (bot : 2≤c+j ∨ (c+j=1 ∧ 2-b<v+V)) :
    FarTraceOutcome r b (η*xs.length+η*ys.length) η ∨ InitialPole r η xs c u v := by
  by_cases hz : c=0
  · subst c
    have hj : 0<j := by omega
    left; right; left; rw [add_comm]
    apply crossed_with_integer_x hr he hb (Y.forget he.le) bY hj X bX (mixed_has_x mix) (by linarith)
    rcases bot with H|H
    · exact Or.inl (by omega)
    · exact Or.inr (by linarith only [H.2])
  have hit := Nat.zero_lt_of_ne_zero hz
  by_cases other : j=0
  · subst j
    by_cases hasX : true∈ys
    · left; right; left
      apply crossed_with_integer_x hr he hb (X.forget he.le) bX hit Y bY hasX top
      rcases bot with H|H
      · exact Or.inl (by omega)
      · exact Or.inr H.2
    obtain ⟨EU,EV⟩ := all_y_state Y hasX
    obtain ⟨pre,suf,a,d,k,eq,P,cross,F,idx⟩ := integer_first_crossing hr he X bX hit
    by_cases py : false∈pre
    · have small : r*(η*pre.length)<1 := by
        rw [eq] at bX
        simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at bX
        nlinarith only [bX,mul_nonneg hr.le (mul_nonneg he.le (Nat.cast_nonneg suf.length)),mul_pos hr he]
      let G := if 0<k then 1 else min 1 v
      have cap : G≤1 := by dsimp [G]; split <;> simp
      have reach : 0<k ∨ G≤v := by by_cases h : 0<k <;> simp [G,h]
      have protected' : ProtectedCrossed r (η*xs.length) η u G := by
        rw [eq]; exact integer_crossed_protected hr he P small py cross F cap reach
      have hy : 0 ≤ η*ys.length := mul_nonneg he.le (Nat.cast_nonneg _)
      have goal : 2-b<V+G := by
        dsimp [G]; split_ifs with h
        · linarith
        · have lo : 2-b<v+V := by rcases bot with H|H; omega; exact H.2
          rcases le_total 1 v with H|H
          · rw [min_eq_left H]; linarith
          · rw [min_eq_right H]; linarith
      left; right; right; rw [add_comm]
      apply protected_with_fixed_xy hr he.le protected' (x:=0) le_rfl hy (by simp) (by norm_num)
      · simpa [afterXYTop,EU,add_comm] using top
      · right; simpa [afterXYBottom,EV] using goal
    · exact Or.inr ⟨mix,pre,suf,a,d,k,eq,py,P,cross,F,idx⟩
  · left; left
    have xx := ((twoState_split hr (X.forget he.le) bX).resolve_left (by omega)).2
    have yy := ((twoState_split hr (Y.forget he.le) bY).resolve_left (by omega)).2
    have p := crossed_cost hr xx
    have q := crossed_cost hr yy
    rw [mul_add]
    linarith only [p,q,top,show 2/(1+r)=1/(1+r)+1/(1+r) by ring]

end RightSpread.WordFlow
end

-- module FarMatrixAlternative
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

theorem matrix_far_alternative {n l m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α β b : ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hn : 0<n) (sym : A.IsHermitian) (ha : 0<α) (hp : 0<β) (hb : 0<b)
    (enc : A.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) b)
    (large : b*n<α)
    (RX : RegularPrefix (-β) b X (fun _ => 1)) (RY : RegularPrefix (-β) b Y (fun _ => 1))
    (hi : α<sSup (spectrum ℝ A)) (lo : sInf (spectrum ℝ A)< -β)
    (mix : HasYX X ∨ HasYX Y) :
    FarTraceOutcome (β/α) b (b/β*n) (b/β) ∨ wordInitialPole α β b X ∨ wordInitialPole α β b Y := by
  have len : l+m=n := by simpa using Fintype.card_congr E
  have lr : (l:ℝ)+(m:ℝ)=n := by exact_mod_cast len
  have big {k : ℕ} (h : k ≤ n) : b*(∑ _ : Fin k, (1:ℝ)^2)<α := by
    simpa using (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hb.le).trans_lt large
  have hX := big (k:=l) (by omega)
  have hY := big (k:=m) (by omega)
  have top := (top_pair_test E X Y _ _ hn sym hb enc hX hY).1 hi
  have bot := (bottom_pair_test E X Y _ _ hn sym hb enc RX RY).1 lo
  have tx := integer_matrix_trace ha hp X (top_regular_of_mass X _ hb.le hX) RX
  have ty := integer_matrix_trace ha hp Y (top_regular_of_mass Y _ hb.le hY) RY
  have B {k : ℕ} (W : Fin k → Bool) (hk : k ≤ n) : β/α*(b/β*(reverseLetters W).length)<1 := by
    rw [reverseLetters_length,←mul_assoc,show β/α*(b/β)=b/α by field_simp,div_mul_eq_mul_div,div_lt_one ha]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb.le).trans_lt large
  have bx := B X (by omega)
  have by' := B Y (by omega)
  rcases mix with H|H
  · rcases far_integer_alternative (div_pos hp ha) (div_pos hb hp) hb tx ty bx by'
      (mixedLetters_of_hasYX X H) top bot with ok|ex
    · exact Or.inl (by simpa only [reverseLetters_length,←mul_add,lr] using ok)
    · exact Or.inr (Or.inl ex)
  · rw [add_comm] at top
    let c := negIndex (massPencil β (-b) X (fun _ => 1))
    let j := negIndex (massPencil β (-b) Y (fun _ => 1))
    have flip : 2 ≤ j+c ∨ (j+c=1 ∧ 2-b<omega b (massPencil (-β) b Y (fun _ => 1)) (fun _ => 1)+
        omega b (massPencil (-β) b X (fun _ => 1)) (fun _ => 1)) := by
      dsimp [c,j]; simpa only [add_comm] using bot
    rcases far_integer_alternative (div_pos hp ha) (div_pos hb hp) hb ty tx by' bx
      (mixedLetters_of_hasYX Y H) top flip with ok|ex
    · exact Or.inl (by simpa only [reverseLetters_length,←mul_add,add_comm (m:ℝ),lr] using ok)
    · exact Or.inr (Or.inr ex)

end RightSpread.WordFlow
end

-- module FarFaceBounds
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

/-- Bound checked by the chart for a given total mass and effective squared deficit. -/
noncomputable def faceLevel (M b D : ℝ) : ℝ := 4*M^2/(4-b)-(101/400)*b*(4-b)*D

def FarFaceBounds (b : ℝ) : Prop :=
  ∀ x y z w M : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → x+y+z+w=M →
    (spread (fiveQuotient 0 y x z w b))^2 ≤ faceLevel M b ((min z (min w (M/57)))^2) ∧
    (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b ((min z (min w (M/21)))^2) ∧
    (M/10≤x → z≤M/21 → w≤M/10 →
      (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b ((min w (M/21))^2)) ∧
    (M/10≤x → z≤M/21 → M/10≤w →
      (spread (fiveQuotient x y 0 z w b))^2 ≤ faceLevel M b (b*(M/21)^2))

theorem faceLevel_le {M b D : ℝ} (hb : 0<b) (hB : b<1) (hD : 1≤D) :
    faceLevel M b D ≤ farLevelP 101 M b := by
  unfold faceLevel farLevelP
  have hc : 0<4-b := by linarith
  have pos : 0 ≤ (101/400:ℝ)*b*(4-b) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hD pos]

theorem far_single_upper {n : ℕ} {b x y z w : ℝ} (hn : 57≤n)
    (hb : 0<b) (hB : b<1) (B : FarFaceBounds b)
    (hx : 0≤x) (hy : 0≤y) (hz : 1≤z) (hw : 1≤w) (tot : x+y+z+w=n) :
    (spread (fiveQuotient 0 y x z w b))^2 ≤ farLevelP 101 n b := by
  have hN : (57:ℝ) ≤ n := by exact_mod_cast hn
  have H := (B _ _ _ _ _ hx hy (by linarith) (by linarith) tot).1
  have hδ : (1:ℝ) ≤ min z (min w ((n:ℝ)/57)) := le_min hz (le_min hw (by linarith))
  exact H.trans (faceLevel_le hb hB (by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hδ 2))

theorem far_pair_upper {n : ℕ} {b x y z w : ℝ} (hn : 57≤n)
    (hb : 0<b) (hB : b<1) (far : 441≤(n:ℝ)^2*b) (B : FarFaceBounds b)
    (hx : (n:ℝ)/10≤x) (hy : 0≤y) (hz : 0≤z) (hw : 1≤w) (tot : x+y+z+w=n) :
    (spread (fiveQuotient x y 0 z w b))^2 ≤ farLevelP 101 n b := by
  have hN : (57:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_,margin,edge,large⟩ := B x y z w n (by linarith) hy hz (by linarith) tot
  obtain ⟨emin,big⟩ := four_edge_effective_mass (by omega : 21≤n) hw far
  rcases le_total ((n:ℝ)/21) z with zlarge | zsmall
  · have hδ : (1:ℝ) ≤ min z (min w ((n:ℝ)/21)) := le_min (by linarith) (le_min hw (by linarith))
    exact margin.trans (faceLevel_le hb hB (by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hδ 2))
  rcases le_total w ((n:ℝ)/10) with wsmall | wlarge
  · exact (edge hx zsmall wsmall).trans (faceLevel_le hb hB emin)
  · exact (large hx zsmall wlarge).trans (faceLevel_le hb hB big)

end RightSpread.WordFlow
end

-- module FarPairLoss
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

theorem scaled_double_below {α β b M P : ℝ} (ha : 0<α) (hp : 0<β)
    (hb : 0<b) (hB : b<1) (far : 1600*M^2*b > P*((4-b)*(8-b))^2)
    (cost : 2*(β/α)+2/(1+β/α)-(2-b) ≤ (β/α)*(b/β*M)) :
    (α+β)^2 < farLevelP P M b := by
  apply double_cost_below_farLevel ha hp hb hB far
  apply (mul_le_mul_iff_right₀ (div_pos hb ha)).mp
  have left : b/α*(2*β/b+(2/(1+β/α)-(2-b))/(b/α)) =
      2*(β/α)+2/(1+β/α)-(2-b) := by field_simp; ring
  have right : b/α*M=β/α*(b/β*M) := by field_simp
  rw [left,right]
  exact cost

theorem protected_pair_below {n : ℕ} {α β b P : ℝ}
    (hb : 0<b) (hp : 0<β) (large : b*n<α) (bottom : b*n/10<β)
    (pair : ∀ x y z w : ℝ, (n:ℝ)/10 ≤ x → 0 ≤ y → 0 ≤ z → 1 ≤ w → x+y+z+w = n →
      (spread (fiveQuotient x y 0 z w b))^2 ≤ farLevelP P n b)
    (test : FourRunTestFrom (β/α) b (b/β*n) (b/β)) :
    (α+β)^2 < farLevelP P n b := by
  have ha := (mul_nonneg hb.le (Nat.cast_nonneg n)).trans_lt large
  obtain ⟨x,y,z,w,hx,hy,hz,hw,wbig,total,strict⟩ :=
    four_run_quotient_from (minX:=1) ha hp hb large (by simpa using test)
  have hx' : (n:ℝ)/10 ≤ x := (show (n:ℝ)/10<β/b from
    (lt_div_iff₀ hb).2 (by linarith only [bottom,mul_comm b (n:ℝ)] )).le.trans hx.le
  have upper := pair x y z w hx' hy hz wbig total
  nlinarith only [mul_self_lt_mul_self (add_pos ha hp).le strict, upper]

end RightSpread.WordFlow
end

-- module FarSingleQuotient
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

theorem five_run_quotient_left {α β b M δ fixed : ℝ} (ha : 0<α) (hβ : 0<β) (hb : 0<b)
    (hd : 0 ≤ δ) (mass : b*M<α) (test : FiveRunTestLeft (β/α) b (b/β*M) δ fixed) :
    ∃ x y p z w : ℝ, x=fixed/(b/β) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p ∧ δ/(b/β) ≤ z ∧ δ/(b/β) ≤ w ∧ x+y+p+z+w=M ∧
      α+β < spread (fiveQuotient x y p z w b) := by
  let x := fixed
  obtain ⟨y,p,z,w,hx,hy,hp,hz,hw,total,reg,pre,pos,regular,top,bot⟩ := test
  let η := b/β
  have hη : 0<η := div_pos hb hβ
  let m (a : ℝ) := a/η
  have non {a : ℝ} (h : 0 ≤ a) : 0 ≤ m a := div_nonneg h hη.le
  have scale (a : ℝ) : b/β*m a=a := by change η*(a/η)=a; field_simp
  have sum : m x+m y+m p+m z+m w=M := by
    dsimp only [m]; rw [←add_div,←add_div,←add_div,←add_div]
    exact (div_eq_iff hη.ne').2 (by simpa [η,mul_comm] using total)
  refine ⟨m x,m y,m p,m z,m w,rfl,non hx,non hy,non hp,div_le_div_of_nonneg_right hz hη.le,
    div_le_div_of_nonneg_right hw hη.le,sum,?_⟩
  have L := xy_realized ha hβ hb.le (non hx) (non hy) (scale x) (scale y) reg
  have R := xyxy_realized ha hβ hb.le (non hp) (non (hd.trans hz)) (non (hd.trans hw))
    (scale p) (scale z) (scale w) pre.ne pos regular
  apply five_realized_spread (non hx) (non hy) (non hp) (non (hd.trans hz)) (non (hd.trans hw)) hb
    ((mul_le_mul_of_nonneg_left (by linarith only [sum,non hp,non (hd.trans hz),non (hd.trans hw)]) hb.le).trans_lt mass)
    ((mul_le_mul_of_nonneg_left (by linarith only [sum,non hx,non hy]) hb.le).trans_lt mass) L R top
  simpa only [ite_eq_right pre.not_gt,add_zero] using bot

theorem protected_single_below {n : ℕ} {α β b P : ℝ}
    (hb : 0<b) (hp : 0<β) (large : b*n<α)
    (single : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 1 ≤ z → 1 ≤ w → x+y+z+w = n →
      (spread (fiveQuotient 0 y x z w b))^2 ≤ farLevelP P n b)
    (test : FiveRunTestLeft (β/α) b (b/β*n) (b/β) 0) :
    (α+β)^2 < farLevelP P n b := by
  have ha := (mul_nonneg hb.le (Nat.cast_nonneg n)).trans_lt large
  have he := div_pos hb hp
  obtain ⟨x,y,p,z,w,zero,hx,hy,hp',hz,hw,total,strict⟩ :=
    five_run_quotient_left ha hp hb he.le large test
  simp only [zero_div] at zero
  subst x
  simp only [zero_add] at total
  rw [div_self he.ne'] at hz hw
  have U := single p y z w hp' hy hz hw (by linarith only [total])
  nlinarith only [mul_self_lt_mul_self (add_pos ha hp).le strict,U]

end RightSpread.WordFlow
end

-- module FarReduction
section
namespace RightSpread.WordFlow
open Matrix NLA.Statements.SP08

/-- The side conditions of the far comparison at order `n` and parameter `b` with penalty `P`:
(R) `level`, (B) `tenth`, (X) `double`, and (F) the two face-table consequences `pair` and `single`.
Instances: `tailTable` (b < 7/50, P = 101) and `UpperInterval.midTable` (7/50 ≤ b ≤ 9/20, P = penalty). -/
structure FarTable (n : ℕ) (b P : ℝ) : Prop where
  order : 2 ≤ n
  pos : 0 < b
  half : b < 1/2
  level : ∀ k, IsBestSize n k (1-b) → farLevelP P n b < candSq n k (1-b)
  tenth : ∀ k, IsBestSize n k (1-b) → (n:ℝ)+b*n/10 < Real.sqrt (candSq n k (1-b))
  double : 1600*(n:ℝ)^2*b > P*((4-b)*(8-b))^2
  pair : ∀ x y z w : ℝ, (n:ℝ)/10 ≤ x → 0 ≤ y → 0 ≤ z → 1 ≤ w → x+y+z+w = n →
    (spread (fiveQuotient x y 0 z w b))^2 ≤ farLevelP P n b
  single : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 1 ≤ z → 1 ≤ w → x+y+z+w = n →
    (spread (fiveQuotient 0 y x z w b))^2 ≤ farLevelP P n b

/-- **The far proposition.** Given a far table, an ordered endpoint-valued maximizer with a mixed pattern
has spread strictly below the best candidate's. -/
theorem far_mixed_max_loses {n k : ℕ} {b P : ℝ} (T : FarTable n b P) (hk : IsBestSize n k (1-b))
    {A : Matrix (Fin n) (Fin n) ℝ} (mem : EntryInterval (1-b) A)
    (ends : ∀ i j, A i j=1-b ∨ A i j=1) (word : OrderedWords A)
    (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, EntryInterval (1-b) B → spread B ≤ spread A)
    (mixed : ¬NoMixed (1-b) A) :
    spread A < Real.sqrt (candSq n k (1-b)) := by
  have hb := T.pos
  have hB := T.half
  have hn2 := T.order
  by_contra! competitive
  obtain ⟨α,β,bot,hβ,large,ex,hi,lo,reg,sep⟩ :=
    far_strict_window hn2 hb hB (T.level k hk) (T.tenth k hk) mem hm competitive
  obtain ⟨l,m,E,X,Y,eq⟩ := ordered_word_encoding mem.1 ends word
  have enc := encoded_paired E X Y eq
  have mix := encoded_hasYX hb.ne' E X Y eq mixed
  have size : l+m=n := by simpa using Fintype.card_congr E
  have hα := (mul_nonneg hb.le (Nat.cast_nonneg n)).trans_lt large
  rcases matrix_far_alternative E X Y (by omega) mem.1 hα hβ hb enc large
    (reg l (by omega) X) (reg m (by omega) Y) hi lo mix with alt|bad
  · rcases alt with cost | pair | single
    · exact ex.not_gt (scaled_double_below hα hβ hb (by linarith) T.double cost)
    · exact ex.not_gt (protected_pair_below hb hβ large bot T.pair pair)
    · exact ex.not_gt (protected_single_below hb hβ large T.single single)
  · exact exclude_initial_word E X Y (by omega) hb hB hβ large mem enc reg lo sep bad

/-- The tail table: `b < 7/50`, `n ≥ 57`, `n²b ≥ 441`, `P = 101`, with the tail face catalogue. -/
theorem tailTable {n : ℕ} {b : ℝ} (hn : 57 ≤ n) (hb : 0 < b) (hB : b < 7/50)
    (far : 441 ≤ (n:ℝ)^2*b) (B : FarFaceBounds b) : FarTable n b 101 where
  order := by omega
  pos := hb
  half := by linarith
  level _ hk := farLevel_lt_best (by omega) hb (by linarith) hk
  tenth _ hk := RightSpread.best_sqrt_gt_tenth (by omega) hb (by linarith) hk
  double := by
    have h4 : 0 < 4-b := by linarith
    have h8 : 0 < 8-b := by linarith
    have hsmall : (4-b)*(8-b) ≤ 32 := calc
      _ ≤ 4*(8-b) := mul_le_mul_of_nonneg_right (by linarith) h8.le
      _ ≤ 32 := by linarith
    have hs := pow_le_pow_left₀ (mul_nonneg h4.le h8.le) hsmall 2
    nlinarith only [far,hs]
  pair _ _ _ _ hx hy hz hw tot := far_pair_upper hn hb (by linarith) far B hx hy hz hw tot
  single _ _ _ _ hx hy hz hw tot := far_single_upper hn hb (by linarith) B hx hy hz hw tot

end RightSpread.WordFlow
end
