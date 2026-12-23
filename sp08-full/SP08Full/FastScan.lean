import FastBase
/-! # Certificates for complementary pairs -/
section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 1200000

def Bound (j : ℕ) (r : ℝ) (s t : S) :=
  s.c + t.c < j ∨ (s.c+t.c=j ∧ val s + val t ≤ r)

def Safe (b : ℝ) (x y : P) :=
  Bound 0 (b-2) x.1 y.1 ∨ Bound 1 (2-b) x.2 y.2

theorem Bound.flip {j : ℕ} {r : ℝ} {x y : S} (h : Bound j r x y) : Bound j r y x := by
  simpa only [Bound,add_comm] using h

theorem Bound.shrink {j : ℕ} {r : ℝ} {x y z : S} (h : Bound j r x y) (l : Below z x) :
    Bound j r z y := by
  rcases l with a|⟨a,d⟩ <;> rcases h with k|⟨k,u⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega,(add_le_add_left d _).trans u⟩

theorem Safe.flip {b : ℝ} {x y : P} (h : Safe b x y) : Safe b y x :=
  h.imp Bound.flip Bound.flip

theorem Safe.shrink {b : ℝ} {x y z w : P} (h : Safe b x y) (d : Dom z x) (e : Dom w y) :
    Safe b z w := by
  exact h.imp (fun a => ((a.shrink d.1).flip.shrink e.1).flip)
    (fun a => ((a.shrink d.2).flip.shrink e.2).flip)

variable {W B : ℕ}

theorem top_sound {s t : S} (hw : 0<W) (h : top W B s t = true) :
    Bound 0 ((B:ℝ)/W-2) s t := by
  obtain ⟨a,b,c,e⟩ := of_decide_eq_true h
  have p : (W:ℝ)*(s.p*(t.d:ℝ)+t.p*(s.d:ℝ)+2*s.d*t.d) ≤
      (W:ℝ)*(s.m*(t.d:ℝ)+t.m*(s.d:ℝ))+B*(s.d:ℝ)*t.d := by exact_mod_cast e
  refine .inr ⟨c,?_⟩
  unfold val
  field_simp
  linarith only [p]

theorem bot_sound {s t : S} (hw : 0<W) (h : bot W B s t = true) :
    Bound 1 (2-(B:ℝ)/W) s t := by
  obtain ⟨a,b,e⟩ := of_decide_eq_true h
  rcases e with z|⟨z,e⟩
  · exact .inl (by omega)
  have p : (W:ℝ)*(s.p*(t.d:ℝ)+t.p*(s.d:ℝ))+B*(s.d:ℝ)*t.d ≤
      (W:ℝ)*(s.m*(t.d:ℝ)+t.m*(s.d:ℝ)+2*s.d*t.d) := by exact_mod_cast e
  refine .inr ⟨z,?_⟩
  unfold val
  field_simp
  linarith only [p]

theorem good_tail {f : P → S} {x : P} {xs : List P} (h : good f (x::xs) = true) :
    good f xs = true := by
  cases xs <;> simp [good,ordered] at * <;> tauto

theorem good_below {f : P → S} {x z : P} {xs : List P} (h : good f (x::xs) = true)
    (m : z ∈ x::xs) : Below (f z) (f x) := by
  induction xs generalizing x with
  | nil =>
    simp at m
    rw [m]
    exact Below.refl _
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact Below.refl _
    have l := ih (good_tail h) m
    simp only [good,ordered,Bool.and_eq_true] at h
    exact l.trans (le_sound h.1).2.2

theorem scan_sound (hw : 0<W) {k : ℕ} {xs ys : List P}
    (a : good Prod.fst xs = true) (b : good Prod.snd ys = true)
    (h : scan W B k xs ys = true) {z w : P} (m : z ∈ xs) (n : w ∈ ys) :
    Safe ((B:ℝ)/W) z w := by
  induction k generalizing xs ys with
  | zero => simp [scan] at h
  | succ k ih =>
    cases xs with
    | nil => simp at m
    | cons x xs =>
      cases ys with
      | nil => simp at n
      | cons y ys =>
        rw [scan] at h
        split at h
        · rename_i e
          rcases List.mem_cons.mp n with rfl|n
          · exact .inl ((top_sound hw e).shrink (good_below a m))
          exact ih a (good_tail b) h m n
        · obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp m with rfl|m
          · exact .inr (((bot_sound hw e).flip.shrink (good_below b n)).flip)
          exact ih (good_tail a) b h m n

def Matches (b : ℝ) (xs ys : List P) :=
  ∀ ⦃x y : P⦄, Rep x xs → Rep y ys → Safe b x y

theorem check_sound (hw : 0<W) {xs ys : List (List P)} (h : check W B xs ys = true) :
    ∀ i (hi : i < xs.length), ∃ j : i < ys.length, Matches ((B:ℝ)/W) xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [check] at h
    | cons y ys =>
      simp only [check,Bool.and_eq_true] at h
      intro i hi
      cases i with
      | zero =>
        refine ⟨by simp,?_⟩
        intro z w u v
        change Rep z x at u
        change Rep w y at v
        obtain ⟨_,m,_,d⟩ := u
        obtain ⟨_,n,_,e⟩ := v
        exact (scan_sound hw h.1.1.1 h.1.1.2 h.1.2 m n).shrink d e
      | succ i =>
        obtain ⟨j,p⟩ := ih h.2 i (by simpa using hi)
        exact ⟨by simpa using j,p⟩

end IntervalSpread.WordFlow.Fast
end
