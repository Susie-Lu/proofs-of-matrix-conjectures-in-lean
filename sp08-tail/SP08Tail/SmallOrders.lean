import SP08Tail.Reduction

/-!
The small orders, swept directly by a tiny state machine over the realizable states.
-/

-- module TinyState
section
namespace IntervalSpread.WordFlow.Finite
structure State where
  p : ℕ
  m : ℕ
  d : ℕ
  c : ℕ

def step (C B : ℕ) (bit : Bool) (s : State) : State :=
  if s.d = 0 then s else
  if bit then
    let L := C*s.d+B*s.m
    let R := B*s.p
    if L < R then ⟨C*s.m,C*s.p,R-L,1+s.c⟩
    else ⟨C*s.p,C*s.m,L-R,s.c⟩
  else ⟨C*s.p+B*s.d,C*s.m,C*s.d,s.c⟩

def run (C B : ℕ) (upper : Bool) : List Bool → State
  | [] => if upper then ⟨0,1,1,0⟩ else ⟨1,0,1,0⟩
  | bit::xs => step C B bit (run C B upper xs)

def topOK (W B : ℕ) (s t : State) : Bool :=
  decide (0 < s.d ∧ 0 < t.d ∧ W*(s.p*t.d+t.p*s.d+2*s.d*t.d) ≤ W*(s.m*t.d+t.m*s.d)+B*s.d*t.d)

def botOK (W B : ℕ) (s t : State) : Bool :=
  decide (0 < s.d ∧ 0 < t.d ∧ (s.c+t.c=0 ∨ (s.c+t.c=1 ∧
    W*(s.p*t.d+t.p*s.d)+B*s.d*t.d ≤ W*(s.m*t.d+t.m*s.d+2*s.d*t.d))))

def test (n W B T A : ℕ) (x y : List Bool) : Bool :=
  decide (B*n < A ∧ A < T) &&
  topOK W B (run A B true x) (run A B true y) &&
  botOK W B (run (T-A) B false x) (run (T-A) B false y)

def mixedB : List Bool → Bool
  | [] => false
  | b::xs => mixedB xs || (b && xs.contains false)

def bits : List Bool → ℕ
  | [] => 0
  | b::xs => (if b then 2^xs.length else 0) + bits xs

def sweep : ℕ → (List Bool → Bool) → Bool
  | 0, f => f []
  | i+1, f => sweep i (fun xs => f (false::xs)) && sweep i (fun xs => f (true::xs))

def checkSplit (n W B T l pack : ℕ) : Bool :=
  sweep l fun x => sweep (n-l) fun y =>
    if mixedB x || mixedB y then
      let i := bits x * 2^(n-l)+bits y
      test n W B T ((pack >>> (20*i)) % 1048576) x y
    else true
end IntervalSpread.WordFlow.Finite
end

-- module TinySteps
section
namespace IntervalSpread.WordFlow.Finite
open Matrix SP08 NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1000000

def val (s : State) : ℝ := ((s.p:ℝ)-s.m)/s.d

theorem prev {C B : ℕ} {s : State} {a : Bool}
    (h : 0 < (step C B a s).d) : 0 < s.d := by
  by_contra! z
  simp [step,Nat.eq_zero_of_le_zero z] at h

theorem add_val {C B : ℕ} {s : State} (hc : 0 < C) (hd : 0 < s.d) :
    val (step C B false s) = val s + (B:ℝ)/C ∧ (step C B false s).c=s.c := by
  simp [val,step,hd.ne']
  field_simp
  ring

theorem inv_val {C B : ℕ} {s : State} (hc : 0 < C)
    (h : 0 < (step C B true s).d) :
    (B:ℝ)/C * val s ≠ 1 ∧ val (step C B true s) = xv (val s) ((B:ℝ)/C) ∧
    (step C B true s).c = (if 1 < (B:ℝ)/C * val s then 1 else 0) + s.c := by
  have hd := prev h
  have cc : (0:ℝ)<C := by exact_mod_cast hc
  have dd : (0:ℝ)<s.d := by exact_mod_cast hd
  have aux : (B:ℝ)/C * val s = (B*((s.p:ℝ)-s.m))/((C:ℝ)*s.d) := by
    unfold val
    ring
  have den : (0:ℝ)<C*(s.d:ℝ) := mul_pos cc dd
  by_cases lt : C*s.d+B*s.m < B*s.p
  · have L : (C:ℝ)*s.d+B*s.m < B*(s.p:ℝ) := by exact_mod_cast lt
    have g : 1 < (B:ℝ)/C * val s := by rw [aux,lt_div_iff₀ den]; linarith
    refine ⟨g.ne',?_,by simp [step,hd.ne',lt,g]⟩
    have nz : 1-(B:ℝ)/C * val s ≠ 0 := by linarith
    rw [xv,eq_div_iff nz]
    have pos : 0 < B*(s.p:ℝ)-((C:ℝ)*s.d+B*s.m) := sub_pos.mpr L
    simp only [step,ite_eq_right hd.ne',ite_true,ite_eq_left lt,val,Nat.cast_sub lt.le,
      Nat.cast_mul,Nat.cast_add]
    rw [div_mul_eq_mul_div,div_eq_iff pos.ne']
    field_simp
    ring
  · have sl : B*s.p < C*s.d+B*s.m := by
      simp [step,hd.ne',lt] at h
      omega
    have L : B*(s.p:ℝ) < (C:ℝ)*s.d+B*s.m := by exact_mod_cast sl
    have g : (B:ℝ)/C * val s < 1 := by rw [aux,div_lt_iff₀ den]; linarith
    refine ⟨g.ne,?_,by simp [step,hd.ne',lt,not_lt.mpr g.le]⟩
    have nz : 1-(B:ℝ)/C * val s ≠ 0 := by linarith
    rw [xv,eq_div_iff nz]
    have pos : 0 < (C:ℝ)*s.d+B*s.m-B*(s.p:ℝ) := sub_pos.mpr L
    simp only [step,ite_eq_right hd.ne',ite_true,ite_eq_right lt,val,Nat.cast_sub sl.le,
      Nat.cast_mul,Nat.cast_add]
    rw [div_mul_eq_mul_div,div_eq_iff pos.ne']
    field_simp
    ring

theorem realize {A B C W : ℕ} (ha : 0<A) (hc : 0<C) (hw : 0<W)
    {n : ℕ} (X : Fin n → Bool)
    (hi : 0 < (run A B true (reverseLetters X)).d)
    (lo : 0 < (run C B false (reverseLetters X)).d) :
    RealizedWord ((A:ℝ)/W) ((C:ℝ)/W) ((B:ℝ)/W) X (fun _ => 1)
      (run C B false (reverseLetters X)).c
      (-val (run A B true (reverseLetters X))) (val (run C B false (reverseLetters X))) := by
  let α : ℝ := (A:ℝ)/W
  let β : ℝ := (C:ℝ)/W
  let b : ℝ := (B:ℝ)/W
  have hα : 0<α := by unfold α; positivity
  have hβ : 0<β := by unfold β; positivity
  have eq1 : β/α*(b/β*1^2)=(B:ℝ)/A := by unfold α β b; field_simp
  have eq2 : b/β*1^2=(B:ℝ)/C := by unfold β b; field_simp
  unfold b at eq1 eq2
  induction n with
  | zero =>
    simpa [reverseLetters,run,val] using realized_empty α β b X (fun _ => 1)
  | succ n ih =>
    rw [reverseLetters,run] at hi lo
    have old := ih (X ∘ Fin.castSucc) (prev hi) (prev lo)
    let s := run A B true (reverseLetters (X ∘ Fin.castSucc))
    let t := run C B false (reverseLetters (X ∘ Fin.castSucc))
    rw [reverseLetters,run,run]
    cases key : X (Fin.last n) with
    | false =>
      have res := realized_step (X:=X) (e:=fun _ => 1) hα hβ old
        (by simp [key]) (by simp [key])
      have u := add_val (B:=B) (s:=s) ha (prev hi)
      have v := add_val (B:=B) (s:=t) hc (prev lo)
      change RealizedWord α β b X _ (step C B false t).c (-val (step A B false s)) (val (step C B false t))
      rw [u.1,v.1,v.2,neg_add_rev,add_comm (-((B:ℝ)/A)),←sub_eq_add_neg]
      simpa only [key,Bool.false_eq_true,false_and,ite_false,zero_add,eq1,eq2,s,t,
        show β/α*((B:ℝ)/C)=(B:ℝ)/A by rw [←eq2,eq1]] using res
    | true =>
      rw [key] at hi lo
      obtain ⟨hu,vu,_⟩ := inv_val (s:=s) ha hi
      obtain ⟨hv,vv,cv⟩ := inv_val (s:=t) hc lo
      have res := realized_step (X:=X) (e:=fun _ => 1) hα hβ old
        (fun _ => by
          change α+b*1^2*(-val s)≠0
          intro bad; apply hu; unfold α b at bad; field_simp at bad ⊢; linarith)
        (fun _ => by
          change -β+b*1^2*val t≠0
          intro bad; apply hv; unfold β b at bad; field_simp at bad ⊢; linarith)
      change RealizedWord α β b X _ (step C B true t).c (-val (step A B true s)) (val (step C B true t))
      rw [vu,vv,cv]
      have top : xu (β/α) (-val s) (b/β*1^2) = -xv (val s) ((B:ℝ)/A) := by
        unfold xu xv; rw [eq1,mul_neg,←sub_eq_add_neg,neg_div]
      simpa only [key,ite_true,true_and,top,eq2,s,t,xu,xv,
        show β/α*((B:ℝ)/C)=(B:ℝ)/A by rw [←eq2,eq1],mul_neg,←sub_eq_add_neg,neg_div] using res

theorem top_val {W B : ℕ} {s t : State} (hw : 0<W)
    (h : topOK W B s t = true) :
    0<s.d ∧ 0<t.d ∧ 2-(B:ℝ)/W ≤ -val s + -val t := by
  unfold topOK at h
  obtain ⟨a,b,e⟩ := of_decide_eq_true h
  have p : (W:ℝ)*(s.p*(t.d:ℝ)+t.p*(s.d:ℝ)+2*s.d*t.d) ≤
      (W:ℝ)*(s.m*(t.d:ℝ)+t.m*(s.d:ℝ))+B*(s.d:ℝ)*t.d := by exact_mod_cast e
  refine ⟨a,b,?_⟩
  unfold val
  field_simp
  linarith only [p]

theorem bot_val {W B : ℕ} {s t : State} (hw : 0<W)
    (h : botOK W B s t = true) :
    0<s.d ∧ 0<t.d ∧ ¬ (2 ≤ s.c+t.c ∨ (s.c+t.c=1 ∧ 2-(B:ℝ)/W < val s+val t)) := by
  unfold botOK at h
  obtain ⟨a,b,e⟩ := of_decide_eq_true h
  refine ⟨a,b,?_⟩
  rcases e with z|⟨z,e⟩
  · rw [z]; simp
  have p : (W:ℝ)*(s.p*(t.d:ℝ)+t.p*(s.d:ℝ))+B*(s.d:ℝ)*t.d ≤
      (W:ℝ)*(s.m*(t.d:ℝ)+t.m*(s.d:ℝ)+2*s.d*t.d) := by exact_mod_cast e
  have hh : val s + val t ≤ 2-(B:ℝ)/W := by
    unfold val
    field_simp
    linarith only [p]
  rw [z]
  simp [not_lt.mpr hh]

theorem checked_bound {n l m W B T A : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (E : (Fin l ⊕ Fin m) ≃ Fin n) (X : Fin l → Bool) (Y : Fin m → Bool)
    (hw : 0<W) (hb : 0<B) (hn : 0<n) (sym : M.IsHermitian)
    (enc : M.submatrix E E=pairedMatrix X Y (fun _ => 1) (fun _ => 1) ((B:ℝ)/W))
    (ok : test n W B T A (reverseLetters X) (reverseLetters Y)=true) :
    spread M ≤ (T:ℝ)/W := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨big,lt⟩,h⟩,g⟩ := ok
  obtain ⟨x,y,u⟩ := top_val hw h
  obtain ⟨v,w,r⟩ := bot_val hw g
  have ha : 0<A := by omega
  have hc : 0<T-A := by omega
  have rx := realize ha hc hw X x v
  have ry := realize ha hc hw Y y w
  have len : l+m=n := by simpa using Fintype.card_congr E
  have pos : 0<(B:ℝ)/W := by positivity
  have scale : (B:ℝ)/W*n < (A:ℝ)/W := by
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<W)]
    exact_mod_cast big
  have large {j : ℕ} (hj : j ≤ n) : (B:ℝ)/W*(∑ _ : Fin j, (1:ℝ)^2)<(A:ℝ)/W := by
    simpa using (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) pos.le).trans_lt scale
  have U : sSup (spectrum ℝ M) ≤ (A:ℝ)/W := by
    apply le_of_not_gt
    rw [top_pair_test E X Y _ _ hn sym pos enc (large (by omega)) (large (by omega)),rx.upper,ry.upper]
    exact not_lt_of_ge u
  have L : -((↑(T-A):ℝ)/W) ≤ sInf (spectrum ℝ M) := by
    apply le_of_not_gt
    intro bad
    have z := (bottom_pair_test E X Y _ _ hn sym pos enc rx.bot ry.bot).1 bad
    rw [rx.lower,ry.lower,rx.count,ry.count] at z
    exact r z
  rw [Nat.cast_sub lt.le,sub_div] at L
  unfold spread
  linarith

theorem mixed_yes {xs : List Bool} (h : MixedLetters xs) : mixedB xs=true := by
  induction xs with
  | nil => exact h.elim
  | cons b xs ih =>
    rw [MixedLetters] at h
    rcases h with h|⟨rfl,h⟩
    · simp [mixedB,ih h]
    · simp [mixedB,h]

theorem sweep_ok {n : ℕ} {f : List Bool → Bool} (h : sweep n f=true)
    (xs : List Bool) (size : xs.length=n) : f xs=true := by
  induction n generalizing xs f with
  | zero =>
    have := List.eq_nil_of_length_eq_zero size
    subst xs
    exact h
  | succ n ih =>
    simp only [sweep,Bool.and_eq_true] at h
    cases xs with
    | nil => simp at size
    | cons b xs =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      cases b
      · exact ih h.1 xs size
      · exact ih h.2 xs size

theorem split_witness {n W B T l m : ℕ} (X : Fin l → Bool) (Y : Fin m → Bool)
    (size : l+m=n) (hm : HasYX X ∨ HasYX Y)
    (tab : ∀ j ≤ n, ∃ p, checkSplit n W B T j p=true) :
    ∃ A, test n W B T A (reverseLetters X) (reverseLetters Y)=true := by
  obtain ⟨p,q⟩ := tab l (by omega)
  unfold checkSplit at q
  have h := sweep_ok (sweep_ok q (reverseLetters X) (reverseLetters_length X))
    (reverseLetters Y) (by rw [reverseLetters_length]; omega)
  have mix : (mixedB (reverseLetters X) || mixedB (reverseLetters Y))=true := by
    rcases hm with a|a
    · simp [mixed_yes (mixedLetters_of_hasYX X a)]
    · simp [mixed_yes (mixedLetters_of_hasYX Y a)]
  rw [ite_eq_left mix] at h
  exact ⟨_,h⟩

end
end IntervalSpread.WordFlow.Finite
end
