import Defs
/-! # Complementary word lengths and exact Schur states -/
section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 1200000

structure S where
  p : Nat
  m : Nat
  d : Nat
  c : Nat

def step (C B : Nat) (bit : Bool) (s : S) : S :=
  if s.d = 0 then s else
  if bit then
    let L := C*s.d+B*s.m
    let R := B*s.p
    if L < R then ⟨C*s.m,C*s.p,R-L,1+s.c⟩
    else ⟨C*s.p,C*s.m,L-R,s.c⟩
  else ⟨C*s.p+B*s.d,C*s.m,C*s.d,s.c⟩

def le (s t : S) : Bool :=
  decide (s.d % 2 = 1 ∧ t.d % 2 = 1 ∧ (s.c < t.c ∨
    (s.c = t.c ∧ s.p*t.d+t.m*s.d ≤ s.m*t.d+t.p*s.d)))

abbrev P := S × S

def next (A C B : Nat) (b : Bool) (s : P) : P := (step A B b s.1,step C B b s.2)

def push (x : P) : List P → List P
  | [] => [x]
  | y::ys => if le x.1 y.1 && le x.2 y.2 then y::ys else x::y::ys

def merge : Nat → List P → List P → List P → List P
  | 0,xs,ys,out => (xs ++ ys).reverse ++ out
  | _+1,[],[],out => out
  | k+1,x::xs,[],out => merge k xs [] (push x out)
  | k+1,[],y::ys,out => merge k [] ys (push y out)
  | k+1,x::xs,y::ys,out =>
    if le y.1 x.1 then merge k xs (y::ys) (push x out)
    else merge k (x::xs) ys (push y out)

def join (xs ys : List P) := (merge 500 xs ys []).reverse

def top (W B : Nat) (s t : S) : Bool :=
  decide (0 < s.d ∧ 0 < t.d ∧ s.c+t.c=0 ∧
    W*(s.p*t.d+t.p*s.d+2*s.d*t.d) ≤ W*(s.m*t.d+t.m*s.d)+B*s.d*t.d)

def bot (W B : Nat) (s t : S) : Bool :=
  decide (0 < s.d ∧ 0 < t.d ∧ (s.c+t.c=0 ∨ (s.c+t.c=1 ∧
    W*(s.p*t.d+t.p*s.d)+B*s.d*t.d ≤ W*(s.m*t.d+t.m*s.d+2*s.d*t.d))))

def ordered (f : P → S) (x : P) : List P → Bool
  | [] => true
  | y::ys => le (f y) (f x) && ordered f y ys

def good (f : P → S) : List P → Bool
  | [] => true
  | x::xs => ordered f x xs

def scan (W B : Nat) : Nat → List P → List P → Bool
  | 0,_,_ => false
  | _+1,[],_ => true
  | _+1,_,[] => true
  | k+1,x::xs,y::ys =>
    if top W B x.1 y.1 then scan W B k (x::xs) ys
    else bot W B x.2 y.2 && scan W B k xs (y::ys)

def check (W B : Nat) : List (List P) → List (List P) → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => good Prod.fst x && good Prod.snd y && scan W B 500 x y && check W B xs ys

def layers (W B A C : Nat) : Nat → P → List P → List (List P) → List (List P) → Bool
  | 0,_,_,xs,ys => check W B xs ys.reverse
  | n+1,p,m,xs,ys =>
    let a := join [p] m
    let x := m.map (next A C B true)
    let y := a.map (next A C B false)
    layers W B A C n (next A C B true p) (join x y) (x::xs) (a.reverse::ys)

def start : P := (⟨0,1,1,0⟩,⟨1,0,1,0⟩)
def trial (n W B A C : Nat) : Bool := layers W B A C n start [] [] []

noncomputable def val (s : S) : ℝ := ((s.p:ℝ)-s.m)/s.d
def Valid (x : P) := x.1.d % 2 = 1 ∧ x.2.d % 2 = 1
def Below (s t : S) := s.c < t.c ∨ (s.c = t.c ∧ val s ≤ val t)
def Dom (x y : P) := Below x.1 y.1 ∧ Below x.2 y.2
def Rep (x : P) (xs : List P) := ∃ y ∈ xs, Valid y ∧ Dom x y

theorem Below.refl (s : S) : Below s s := Or.inr ⟨rfl,le_rfl⟩
theorem Below.trans {s t u : S} (a : Below s t) (b : Below t u) : Below s u := by
  rcases a with h|⟨h,k⟩ <;> rcases b with g|⟨g,l⟩
  · exact .inl (h.trans g)
  · exact .inl (h.trans_eq g)
  · exact .inl (h.symm ▸ g)
  · exact .inr ⟨h.trans g,k.trans l⟩

theorem le_sound {s t : S} (h : le s t = true) :
    s.d % 2 = 1 ∧ t.d % 2 = 1 ∧ Below s t := by
  obtain ⟨a,b,z⟩ := of_decide_eq_true h
  refine ⟨a,b,?_⟩
  rcases z with z|⟨z,l⟩
  · exact Or.inl z
  right
  refine ⟨z,?_⟩
  have d : 0 < s.d := by omega
  have e : 0 < t.d := by omega
  have L : (s.p:ℝ)*t.d+t.m*(s.d:ℝ) ≤ s.m*(t.d:ℝ)+t.p*(s.d:ℝ) := by exact_mod_cast l
  unfold val
  field_simp
  linarith only [L]

theorem rep_self {x : P} {xs : List P} (h : Valid x) (m : x ∈ xs) : Rep x xs :=
  ⟨x,m,h,Below.refl _,Below.refl _⟩

theorem rep_trans {x y : P} {xs : List P} (d : Dom x y) (r : Rep y xs) : Rep x xs := by
  obtain ⟨z,m,v,a,b⟩ := r
  exact ⟨z,m,v,d.1.trans a,d.2.trans b⟩

theorem push_rep {x y : P} {ys : List P} (v : Valid x) (h : x ∈ y::ys) :
    Rep x (push y ys) := by
  cases ys with
  | nil => exact rep_self v h
  | cons z zs =>
    rw [push]
    split
    · rename_i a
      rcases List.mem_cons.mp h with rfl|m
      · obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
        obtain ⟨_,e,f⟩ := le_sound b
        obtain ⟨_,g,k⟩ := le_sound c
        exact ⟨z,List.mem_cons_self,⟨e,g⟩,f,k⟩
      · exact rep_self v m
    · exact rep_self v h

theorem merge_rep {x : P} (v : Valid x) (k : Nat) (xs ys out : List P)
    (h : x ∈ xs ∨ x ∈ ys ∨ x ∈ out) : Rep x (merge k xs ys out) := by
  induction k generalizing x xs ys out with
  | zero => apply rep_self v; simp [merge]; tauto
  | succ k ih =>
    have move (a : P) (as bs : List P) (m : x ∈ a::as ∨ x ∈ bs ∨ x ∈ out) :
        Rep x (merge k as bs (push a out)) := by
      by_cases hh : x ∈ as ∨ x ∈ bs
      · exact ih v as bs _ (hh.imp_right Or.inl)
      obtain ⟨y,mem,good,d⟩ := push_rep (y:=a) (ys:=out) v (by simp at m hh ⊢; tauto)
      exact rep_trans d (ih good as bs _ (.inr (.inr mem)))
    cases xs <;> cases ys
    · apply rep_self v; simpa [merge] using h
    · rw [merge]; apply move; simp at h ⊢; tauto
    · rw [merge]; exact move _ _ _ h
    · rw [merge]; split
      · exact move _ _ _ h
      · rename_i a as b bs _
        by_cases hh : x ∈ a::as ∨ x ∈ bs
        · exact ih v _ _ _ (hh.imp_right Or.inl)
        obtain ⟨y,mem,good,d⟩ := push_rep (y:=b) (ys:=out) v (by simp at h hh ⊢; tauto)
        exact rep_trans d (ih good (a::as) bs _ (.inr (.inr mem)))

theorem join_rep {x : P} {xs ys : List P} (h : Rep x xs ∨ Rep x ys) :
    Rep x (join xs ys) := by
  have k : ∃ y, (y ∈ xs ∨ y ∈ ys) ∧ Valid y ∧ Dom x y := by
    rcases h with ⟨y,m,g,d⟩|⟨y,m,g,d⟩
    · exact ⟨y,.inl m,g,d⟩
    · exact ⟨y,.inr m,g,d⟩
  obtain ⟨y,m,g,d⟩ := k
  simpa [Rep,join] using rep_trans d (merge_rep g 500 xs ys [] (m.imp_right Or.inl))

end IntervalSpread.WordFlow.Fast
end
