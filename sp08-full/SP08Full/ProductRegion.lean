import GapCharts

/-! # The cap by a triangle and two intervals -/

/-! ## Mid Product Cap -/
section
namespace IntervalSpread.Certificate.ProductCap
open CubicGap
variable {R : Type*} [CommRing R]

def capP (L h x y z w : R) : R :=
  let m := x+y+z+w
  let A := 20*(L*m-h*(x+w))
  let B := 400*(-x*y*L-x*z*L+x*w*h-2*x*w*L-y*w*L-z*w*h+z*w*L)
  let C := 8000*(x*y*w*L+x*z*w*h-2*x*z*w*L-y*z*w*L)
  let E := 160000*x*y*z*w*L
  let g := 4*L-h
  let q := g*L*441
  let U := (400*L^3*441-(93*L+52*h)*g^2)*m^2 + 800*q*L*m*(x+w)-400*q*h*(x+w)^2
  normReduced A h B C E q U

theorem scale_norm (A h B C E q U a b : R) :
    normReduced (a*b*A) (b*h) (a^2*b*B) (a^3*b*C) (a^4*b*E)
      (b^2*q) (a^2*b^3*U) = a^12*b^21*normReduced A h B C E q U := by
  unfold normReduced cubicNorm
  ring

theorem scale_qU (A h B C E q U t : R) :
    normReduced A h B C E (t*q) (t*U) = t^6*normReduced A h B C E q U := by
  unfold normReduced cubicNorm
  ring

theorem capP_scale (L h x y z w a b : R) :
    capP (b*L) (b*h) (a*x) (a*y) (a*z) (a*w) =
    a^12*b^21*capP L h x y z w := by
  unfold capP
  rw [←scale_norm]
  congr 1 <;> ring

theorem capP_link (x y z w den radius : R) (hr : 21*radius=x+y+z+w) :
    capP den (4*den-(x+y+z+w)) x y z w =
      (441*(x+y+z+w))^6 * quotientScalar false true x y z w den radius := by
  rw [←normScalar_eq]
  unfold capP normScalar
  dsimp only [ite_true,ite_false,Bool.false_eq_true]
  rw [←scale_qU]
  have W : w = 21*radius-(x+y+z) := by linear_combination -hr
  subst w
  congr 1 <;> simp <;> ring

def product (l0 l1 z0 z1 X Y W : R) : R :=
  let k := X+Y+W
  let S := z0+z1
  let rem := 168*S-10*z1
  let x := 21*S*k+rem*X
  let y := rem*Y
  let z := 10*z1*k
  let w := 21*S*k+rem*W
  capP (100*(l0+l1)) (14*l0+45*l1) x y z w

theorem product_scale (l0 l1 z0 z1 X Y W a b c : R) :
    product (c*l0) (c*l1) (b*z0) (b*z1) (a*X) (a*Y) (a*W) =
    (a*b)^12*c^21*product l0 l1 z0 z1 X Y W := by
  unfold product
  rw [←capP_scale]
  congr 1 <;> ring

theorem physical_product (x y z w D h : ℝ) (m : ℝ) (eq : m=x+y+z+w) :
    product (45*D-100*h) (100*h-14*D) (m-21*z) (21*z)
      (10*x-m) (10*y) (10*w-m) =
    (210*(8*m-10*z))^12*3100^21*capP D h x y z w := by
  unfold product
  rw [←capP_scale]
  subst m
  congr 1 <;> ring
end IntervalSpread.Certificate.ProductCap
end

/-! ## Mid Triangle Cap -/
section
namespace IntervalSpread.Certificate.ProductCap

abbrev Triangle := Fin 3 → Fin 3 → ℕ
def mix (T : Triangle) {R : Type*} [CommRing R] (a b c : R) (k : Fin 3) : R :=
  (T 0 k : R)*a+(T 1 k : R)*b+(T 2 k : R)*c

def child0 (T : Triangle) : Triangle := ![T 0+T 0,T 0+T 1,T 2+T 0]
def child1 (T : Triangle) : Triangle := ![T 0+T 1,T 1+T 1,T 1+T 2]
def child2 (T : Triangle) : Triangle := ![T 2+T 0,T 1+T 2,T 2+T 2]
def child3 (T : Triangle) : Triangle := ![T 0+T 1,T 1+T 2,T 2+T 0]

def Valid (T : Triangle) (P : (Fin 3 → ℝ) → Prop) : Prop :=
  ∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → P (mix T a b c)

theorem split_valid (T : Triangle) (P : (Fin 3 → ℝ) → Prop)
    (a0 : Valid (child0 T) P) (a1 : Valid (child1 T) P)
    (a2 : Valid (child2 T) P) (a3 : Valid (child3 T) P) : Valid T P := by
  intro a b c ha hb hc
  by_cases h0 : b+c≤a
  · have e : mix T a b c = mix (child0 T) ((a-b-c)/2) b c := by
      funext k; simp [mix,child0]; ring
    rw [e]; exact a0 _ _ _ (by linarith) hb hc
  by_cases h1 : a+c≤b
  · have e : mix T a b c = mix (child1 T) a ((b-a-c)/2) c := by
      funext k; simp [mix,child1]; ring
    rw [e]; exact a1 _ _ _ ha (by linarith) hc
  by_cases h2 : a+b≤c
  · have e : mix T a b c = mix (child2 T) a b ((c-a-b)/2) := by
      funext k; simp [mix,child2]; ring
    rw [e]; exact a2 _ _ _ ha hb (by linarith)
  have e : mix T a b c = mix (child3 T) ((a+b-c)/2) ((b+c-a)/2) ((c+a-b)/2) := by
    funext k; simp [mix,child3]; ring
  rw [e]; exact a3 _ _ _ (by linarith) (by linarith) (by linarith)

def root : Triangle := ![![0,1,0],![1,0,0],![0,0,1]]

def Property (p : Fin 3 → ℝ) : Prop :=
  ∀ l0 l1 z0 z1 : ℝ, 0≤l0 → 0≤l1 → 0≤z0 → 0≤z1 →
    0≤product l0 l1 z0 z1 (p 0) (p 1) (p 2)

def affineChart (T : Triangle) {R : Type*} [CommRing R] (v : Fin 4 → R) : R :=
  let p := mix T 1 (v 0) (v 1)
  product 1 (v 3) 1 (v 2) (p 0) (p 1) (p 2)

set_option maxHeartbeats 2000000

@[fun_prop] theorem cont_cubicNorm (u v w L M N : ℝ → ℝ)
    (h_u : Continuous u) (h_v : Continuous v) (h_w : Continuous w) (h_L : Continuous L) (h_M : Continuous M) (h_N : Continuous N) :
    Continuous (fun t => CubicGap.cubicNorm (u t) (v t) (w t) (L t) (M t) (N t)) := by
  unfold CubicGap.cubicNorm
  fun_prop

@[fun_prop] theorem cont_normReduced (A h B C E q U : ℝ → ℝ)
    (h_A : Continuous A) (h_h : Continuous h) (h_B : Continuous B) (h_C : Continuous C) (h_E : Continuous E) (h_q : Continuous q) (h_U : Continuous U) :
    Continuous (fun t => CubicGap.normReduced (A t) (h t) (B t) (C t) (E t) (q t) (U t)) := by
  dsimp only [CubicGap.normReduced]
  apply cont_cubicNorm <;> fun_prop

@[fun_prop] theorem cont_capP (L h x y z w : ℝ → ℝ)
    (h_L : Continuous L) (h_h : Continuous h) (h_x : Continuous x) (h_y : Continuous y) (h_z : Continuous z) (h_w : Continuous w) :
    Continuous (fun t => capP (L t) (h t) (x t) (y t) (z t) (w t)) := by
  dsimp only [capP]
  apply cont_normReduced <;> fun_prop

@[fun_prop] theorem cont_product (l0 l1 z0 z1 X Y W : ℝ → ℝ)
    (h_l0 : Continuous l0) (h_l1 : Continuous l1) (h_z0 : Continuous z0) (h_z1 : Continuous z1) (h_X : Continuous X) (h_Y : Continuous Y) (h_W : Continuous W) :
    Continuous (fun t => product (l0 t) (l1 t) (z0 t) (z1 t) (X t) (Y t) (W t)) := by
  dsimp only [product]
  apply cont_capP <;> fun_prop

theorem product_continuous (T : Triangle) (a b c l0 l1 z0 z1 : ℝ) :
    Continuous (fun t : ℝ => product (l0+t) l1 (z0+t) z1
      (mix T (a+t) b c 0) (mix T (a+t) b c 1) (mix T (a+t) b c 2)) := by
  apply cont_product <;> (try dsimp only [mix]) <;> fun_prop

theorem valid_of_affine (T : Triangle)
    (h : ∀ v : Fin 4 → ℝ, (∀ i,0≤v i) → 0≤affineChart T v) : Valid T Property := by
  intro a b c ha hb hc l0 l1 z0 z1 hl0 hl1 hz0 hz1
  let F (t : ℝ) := product (l0+t) l1 (z0+t) z1
      (mix T (a+t) b c 0) (mix T (a+t) b c 1) (mix T (a+t) b c 2)
  have pos (t : ℝ) (ht : 0<t) : 0 ≤ F t := by
    let v : Fin 4 → ℝ := ![b/(a+t),c/(a+t),z1/(z0+t),l1/(l0+t)]
    have r := h v (by intro i; fin_cases i <;> simp [v] <;> positivity)
    have A : a+t ≠ 0 := by positivity
    have B : z0+t ≠ 0 := by positivity
    have C : l0+t ≠ 0 := by positivity
    have coords (i : Fin 3) : mix T (a+t) b c i = (a+t)*mix T 1 (v 0) (v 1) i := by
      simp [v,mix] <;> field_simp <;> ring
    have id : F t = ((a+t)*(z0+t))^12*(l0+t)^21*affineChart T v := by
      unfold F affineChart
      rw [←product_scale]
      simp [coords,v,A,B,C, mul_div_assoc'] <;> congr 1 <;> field_simp
    rw [id]
    exact mul_nonneg (by positivity) r
  have closed : ∀ t∈Set.Ici (0:ℝ), 0≤F t :=
    closure_Ioi (a:= (0:ℝ)) ▸ closure_minimal (fun t ht => pos t ht)
      (isClosed_le continuous_const (product_continuous T a b c l0 l1 z0 z1))
  simpa [F] using closed 0 (by exact (le_refl (0:ℝ)))
end IntervalSpread.Certificate.ProductCap
end

/-! ## Mid Product Certificate -/
section
namespace IntervalSpread.Certificate.ProductCap
open CubicGap Expression
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

def capE (L h x y z w : Expression) : Expression :=
  let m := x+y+z+w
  let A := (.number 20)*(L*m-h*(x+w))
  let B := (.number 400)*(-x*y*L-x*z*L+x*w*h-(.number 2)*x*w*L-y*w*L-z*w*h+z*w*L)
  let C := (.number 8000)*(x*y*w*L+x*z*w*h-(.number 2)*x*z*w*L-y*z*w*L)
  let E := (.number 160000)*x*y*z*w*L
  let g := (.number 4)*L-h
  let q := g*L*(.number 441)
  let U := ((.number 400)*L^3*(.number 441)-((.number 93)*L+(.number 52)*h)*g^2)*m^2 + (.number 800)*q*L*m*(x+w)-(.number 400)*q*h*(x+w)^2
  normE A h B C E q U

theorem capE_eq {R : Type*} [CommRing R] (f : Fin 4 → R) (L h x y z w : Expression) :
    (capE L h x y z w).value f = capP (L.value f) (h.value f) (x.value f) (y.value f) (z.value f) (w.value f) := by
  simp only [capE,capP,va,vm,vn,vs,vp,evalN,normE_eq]
  <;> push_cast <;> rfl

def productE (l0 l1 z0 z1 X Y W : Expression) : Expression :=
  let k := X+Y+W
  let S := z0+z1
  let rem := (.number 168)*S-(.number 10)*z1
  let x := (.number 21)*S*k+rem*X
  let y := rem*Y
  let z := (.number 10)*z1*k
  let w := (.number 21)*S*k+rem*W
  capE ((.number 100)*(l0+l1)) ((.number 14)*l0+(.number 45)*l1) x y z w

theorem productE_eq {R : Type*} [CommRing R] (f : Fin 4 → R) (l0 l1 z0 z1 X Y W : Expression) :
    (productE l0 l1 z0 z1 X Y W).value f = product (l0.value f) (l1.value f) (z0.value f) (z1.value f) (X.value f) (Y.value f) (W.value f) := by
  simp only [productE,product,va,vm,vn,vs,vp,evalN,capE_eq]
  <;> push_cast <;> rfl

def mixE (T : Triangle) (k : Fin 3) : Expression :=
  .number (T 0 k)+.number (T 1 k)*variableAt 0+.number (T 2 k)*variableAt 1

def chartE (T : Triangle) : Expression :=
  productE (.number 1) (variableAt 3) (.number 1) (variableAt 2) (mixE T 0) (mixE T 1) (mixE T 2)

theorem chartE_value {R : Type*} [CommRing R] (T : Triangle) (v : Fin 4 → R) :
    (chartE T).value v = affineChart T v := by
  simp only [chartE,productE_eq,affineChart,mix,mixE,va,vm,evalN,Expression.value,mul_one] <;> norm_num

def capMask (T : Triangle) (w N : ℕ) : Bool :=
  let g := blockGuard w N
  let z := affineChart T (fun i => ((2:ℤ)^(w+1))^(13^(i:ℕ)))
  decide ((((g:ℤ)+z).toNat &&& g)=g)

def capCheck (T : Triangle) : Bool :=
  let e := chartE T
  decide (∀ i : Fin 4, i≠3 → e.axis i < 13) && capMask T (e.majorant.log2+1) (e.packedDegree 13+1)

theorem valid_of_check (T : Triangle) (passed : capCheck T=true) : Valid T Property := by
  unfold capCheck at passed
  dsimp only at passed
  obtain ⟨ax,mask⟩ := Bool.and_eq_true_iff.mp passed
  apply valid_of_affine
  intro v hv
  rw [←chartE_value]
  apply nonneg_of_parts_order _ _ v hv
  apply packed_order_axes (e:=chartE T) (d:=13) (w:=(chartE T).majorant.log2+1) (N:=(chartE T).packedDegree 13+1) (of_decide_eq_true ax) Nat.lt_log2_self (Nat.lt_succ_self _)
  dsimp only
  rw [chartE_value,←blockGuard_eq]
  exact of_decide_eq_true mask

end IntervalSpread.Certificate.ProductCap
end

/-! ## Mid Product Leaves -/
section
namespace IntervalSpread.Certificate.ProductCap
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false
theorem cover030 : Valid (child0 (child3 (child0 root))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0310 : Valid (child0 (child1 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0311 : Valid (child1 (child1 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0312 : Valid (child2 (child1 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0313 : Valid (child3 (child1 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover031 : Valid (child1 (child3 (child0 root))) Property :=
  split_valid _ _ cover0310 cover0311 cover0312 cover0313
theorem cover032 : Valid (child2 (child3 (child0 root))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0330 : Valid (child0 (child3 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0331 : Valid (child1 (child3 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0332 : Valid (child2 (child3 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0333 : Valid (child3 (child3 (child3 (child0 root)))) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover033 : Valid (child3 (child3 (child0 root))) Property :=
  split_valid _ _ cover0330 cover0331 cover0332 cover0333
theorem cover00 : Valid (child0 (child0 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover01 : Valid (child1 (child0 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover02 : Valid (child2 (child0 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover03 : Valid (child3 (child0 root)) Property :=
  split_valid _ _ cover030 cover031 cover032 cover033
theorem cover30 : Valid (child0 (child3 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover31 : Valid (child1 (child3 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover32 : Valid (child2 (child3 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover33 : Valid (child3 (child3 root)) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover0 : Valid (child0 root) Property :=
  split_valid _ _ cover00 cover01 cover02 cover03
theorem cover1 : Valid (child1 root) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover2 : Valid (child2 root) Property :=
  valid_of_check _ (by decide +kernel)
theorem cover3 : Valid (child3 root) Property :=
  split_valid _ _ cover30 cover31 cover32 cover33
theorem root_valid : Valid root Property :=
  split_valid _ _ cover0 cover1 cover2 cover3
end IntervalSpread.Certificate.ProductCap
end

/-! ## Mid Product Rows -/
section
namespace IntervalSpread.Certificate.ProductCap
open CubicGap

/-- The large-w region admits one product parametrization. The three triangle
weights below sum to 8m - 10z. No cone search is needed on this region. -/
theorem cap_direct {x y z w b : ℝ} (hb : 7/50 ≤ b) (hB : b ≤ 9/20)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (mass : x+y+z+w = 4-b)
    (hx : (4-b)/10 ≤ x) (hs : z ≤ (4-b)/21) (hw : (4-b)/10 ≤ w) :
    0 ≤ farReal false true x y z w 1 ((4-b)/21) := by
  let m := x+y+z+w
  have hm : m = 4-b := mass
  have result := root_valid (10*y) (10*x-m) (10*w-m)
    (by linarith) (by linarith) (by linarith)
    (45*1-100*(4*1-m)) (100*(4*1-m)-14*1) (m-21*z) (21*z)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have ident := physical_product x y z w 1 (4*1-m) m rfl
  simp [root,mix] at result
  simp at ident
  rw [ident] at result
  have fac : 0 < (210*(8*m-10*z))^12*(3100:ℝ)^21 := by
    have : 0 < 8*m-10*z := by linarith
    positivity
  have pol := nonneg_of_mul_nonneg_right result fac
  have link := capP_link x y z w 1 ((4-b)/21) (by linarith)
  simp only [mul_one] at link
  rw [link] at pol
  have mp : 0 < x+y+z+w := by linarith
  have q := nonneg_of_mul_nonneg_right pol (show 0<(441*(x+y+z+w))^6 by positivity)
  rw [farReal_eq,factor_both]
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) q

end IntervalSpread.Certificate.ProductCap
end
