import FastScan
import TailReduction

open RightSpread (NoMixed single_of_noMixed orderedWords_of_max OrderedWords)
open RightSpread.WordFlow
/-! # Exact fraction dynamics. Adapted from TailSmallOrders. -/
section
namespace IntervalSpread.WordFlow.Fast
open Matrix NLA.Statements.SP08
noncomputable section
set_option maxHeartbeats 1000000

def run (C B : ℕ) (upper : Bool) : List Bool → S
  | [] => if upper then ⟨0,1,1,0⟩ else ⟨1,0,1,0⟩
  | bit::xs => step C B bit (run C B upper xs)

theorem prev {C B : ℕ} {s : S} {a : Bool}
    (h : 0 < (step C B a s).d) : 0 < s.d := by
  by_contra! z
  simp [step,Nat.eq_zero_of_le_zero z] at h

theorem add_val {C B : ℕ} {s : S} (hc : 0 < C) (hd : 0 < s.d) :
    val (step C B false s) = val s + (B:ℝ)/C ∧ (step C B false s).c=s.c := by
  simp [val,step,hd.ne']
  field_simp
  ring

theorem inv_val {C B : ℕ} {s : S} (hc : 0 < C)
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


structure Clocks (A C B : ℕ) : Prop where
  oddA : A%2=1
  oddC : C%2=1
  evenB : B%2=0
  posB : 0<B

variable {A C B : ℕ}

theorem odd_step {s : S} (hc : C%2=1) (hb : B%2=0) (h : s.d%2=1) (b : Bool) :
    (step C B b s).d%2=1 := by
  have cd : C*s.d%2=1 := by rw [Nat.mul_mod,hc,h]
  have l : (C*s.d+B*s.m)%2=1 := by rw [Nat.add_mod,cd,Nat.mul_mod B,hb]; simp
  have r : B*s.p%2=0 := by rw [Nat.mul_mod,hb]; simp
  have ne : s.d ≠ 0 := by omega
  cases b
  · simpa [step,ne] using cd
  · simp only [step,ite_eq_right ne,ite_true]
    split <;> dsimp <;> omega

theorem step_below {s t : S} (hc : C%2=1) (hb : B%2=0) (hp : 0<B)
    (d : s.d%2=1) (e : t.d%2=1) (old : Below s t) (b : Bool) :
    Below (step C B b s) (step C B b t) := by
  have pc : 0<C := by omega
  change BottomLE _ (val (step C B b s)) _ (val (step C B b t))
  cases b
  · obtain ⟨a,g⟩ := add_val (s:=s) (B:=B) pc (by omega)
    obtain ⟨c,k⟩ := add_val (s:=t) (B:=B) pc (by omega)
    rw [a,g,c,k]
    exact bottomLE_y old
  · have f := odd_step hc hb d true
    have g := odd_step hc hb e true
    obtain ⟨a,a',a''⟩ := inv_val (s:=s) (B:=B) pc (by omega)
    obtain ⟨c,c',c''⟩ := inv_val (s:=t) (B:=B) pc (by omega)
    rw [a',a'',c',c'']
    exact bottomLE_x (by positivity) a c old

def evalPair (A C B : ℕ) (xs : List Bool) : P := (run A B true xs, run C B false xs)

theorem eval_cons (b : Bool) (xs : List Bool) :
    evalPair A C B (b::xs) = next A C B b (evalPair A C B xs) := by
  simp [evalPair,next,run]

theorem valid_next {x : P} (p : Clocks A C B) (v : Valid x) (b : Bool) :
    Valid (next A C B b x) :=
  ⟨odd_step p.oddA p.evenB v.1 b,odd_step p.oddC p.evenB v.2 b⟩

theorem valid_eval (p : Clocks A C B) (xs : List Bool) :
    Valid (evalPair A C B xs) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => rw [eval_cons]; exact valid_next p ih b

theorem map_rep (p : Clocks A C B) {xs : List Bool} {ys : List P} (b : Bool)
    (r : Rep (evalPair A C B xs) ys) :
    Rep (evalPair A C B (b::xs)) (ys.map (next A C B b)) := by
  rw [eval_cons]
  obtain ⟨y,m,v,d,e⟩ := r
  have h := valid_eval p xs
  exact ⟨_,List.mem_map_of_mem m,valid_next p v b,
    step_below p.oddA p.evenB p.posB h.1 v.1 d b,
    step_below p.oddC p.evenB p.posB h.2 v.2 e b⟩

theorem shift_y (p : Clocks A C B) {xs ys : List Bool} {r : ℝ}
    (h : Safe r (evalPair A C B xs) (evalPair A C B (false::ys))) :
    Safe r (evalPair A C B (false::xs)) (evalPair A C B ys) := by
  have swap {s t : S} {D j : ℕ} {u : ℝ} (a : D%2=1) (d : s.d%2=1) (e : t.d%2=1)
      (h : Bound j u s (step D B false t)) : Bound j u (step D B false s) t := by
    obtain ⟨x,k⟩ := add_val (s:=s) (B:=B) (C:=D) (by omega) (by omega)
    obtain ⟨y,l⟩ := add_val (s:=t) (B:=B) (C:=D) (by omega) (by omega)
    unfold Bound at *
    rwa [x,k,add_right_comm,add_assoc,←y,←l]
  have a := valid_eval p xs
  have b := valid_eval p ys
  rw [eval_cons] at h ⊢
  exact h.imp (swap p.oddA a.1 b.1) (swap p.oddC a.2 b.2)

end
end IntervalSpread.WordFlow.Fast
end
