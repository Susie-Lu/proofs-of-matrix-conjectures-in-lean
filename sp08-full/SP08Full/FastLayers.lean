import FastStep

open RightSpread.WordFlow
/-! # Coverage of all prefixes and both orders of the two words -/
section
namespace IntervalSpread.WordFlow.Fast
set_option maxHeartbeats 1000000

variable {W B A C : ℕ}

def PrefixOK (A C B i : ℕ) (p : P) (m : List P) :=
  ∀ xs : List Bool, xs.length = i →
    Rep (evalPair A C B xs) (join [p] m) ∧ (false ∈ xs → Rep (evalPair A C B xs) m) ∧ (false ∉ xs → evalPair A C B xs = p)

theorem prefix_step {i : ℕ} {p : P} {m : List P} (c : Clocks A C B)
    (h : PrefixOK A C B i p m) :
    PrefixOK A C B (i+1) (next A C B true p)
      (join (m.map (next A C B true)) ((join [p] m).map (next A C B false))) := by
  intro xs size
  cases xs with
  | nil => simp at size
  | cons b xs =>
    have r := h xs (by simpa using size)
    cases b
    · have t := join_rep (xs:=m.map (next A C B true)) (Or.inr (map_rep c false r.1))
      exact ⟨join_rep (.inr t), fun _ => t, by simp⟩
    · by_cases y : false ∈ xs
      · have t := join_rep (ys:=(join [p] m).map (next A C B false))
          (Or.inl (map_rep c true (r.2.1 y)))
        exact ⟨join_rep (.inr t), fun _ => t, by simp [y]⟩
      · have eq : evalPair A C B (true::xs) = next A C B true p := by
          rw [eval_cons,r.2.2 y]
        refine ⟨join_rep (.inl (rep_self (valid_eval c _) (by simp [eq]))), by simp [y],fun _ => eq⟩

def Archive (A C B i : ℕ) (xs ys : List (List P)) :=
  xs.length = i ∧ ys.length = i ∧
  ∀ (u : List Bool) (j : ℕ) (_ : u.length+j+1=i),
    (∀ h : j < xs.length, false ∈ u → Rep (evalPair A C B (true::u)) xs[j]) ∧
    (∀ h : j < ys.length, Rep (evalPair A C B u) ys[j])

theorem archive_step {i : ℕ} {p : P} {m : List P} {xs ys : List (List P)}
    (c : Clocks A C B) (h : PrefixOK A C B i p m) (a : Archive A C B i xs ys) :
    Archive A C B (i+1) (m.map (next A C B true)::xs) ((join [p] m).reverse::ys) := by
  obtain ⟨h1,h2,k⟩ := a
  refine ⟨by simp [h1],by simp [h2],?_⟩
  intro u j l
  cases j with
  | zero =>
    have r := h u (by omega)
    constructor
    · intro _ y; exact map_rep c true (r.2.1 y)
    · intro _
      simpa [Rep] using r.1
  | succ j =>
    have t := k u j (by omega)
    exact ⟨fun _ => t.1 (by omega),fun _ => t.2 (by omega)⟩

theorem layers_sound {i k : ℕ} {p : P} {m : List P} {xs ys : List (List P)}
    (c : Clocks A C B) (hw : 0<W) (h : PrefixOK A C B i p m) (a : Archive A C B i xs ys)
    (z : layers W B A C k p m xs ys = true)
    (u v : List Bool) (l : u.length + v.length + 1 = i+k) (y : false ∈ u) :
    Safe ((B:ℝ)/W) (evalPair A C B (true::u)) (evalPair A C B v) := by
  induction k generalizing i p m xs ys with
  | zero =>
    rw [layers] at z
    obtain ⟨h1,h2,f⟩ := a
    obtain ⟨j,t⟩ := check_sound hw z v.length (by omega)
    apply t ((f u v.length (by omega)).1 _ y)
    rw [List.getElem_reverse]
    exact (f v _ (by omega)).2 _
  | succ k ih =>
    rw [layers] at z
    exact ih (prefix_step c h) (archive_step c h a) z (by omega)

theorem trial_mixed {n : ℕ} (c : Clocks A C B) (hw : 0<W) (z : trial n W B A C = true)
    {u v : List Bool} (l : u.length + v.length = n) (mix : MixedLetters u) :
    Safe ((B:ℝ)/W) (evalPair A C B u) (evalPair A C B v) := by
  induction u generalizing v with
  | nil => exact mix.elim
  | cons b u ih =>
    simp only [List.length_cons] at l
    rw [MixedLetters] at mix
    cases b
    · apply shift_y c
      apply ih (by simp; omega)
      simpa using mix
    · have y : false ∈ u := mix.elim mixed_false_mem And.right
      have r : PrefixOK A C B 0 start [] := by
        intro xs hx
        obtain rfl := List.eq_nil_of_length_eq_zero hx
        exact ⟨join_rep (.inl (rep_self ⟨rfl,rfl⟩ List.mem_cons_self)),by simp,fun _ => rfl⟩
      have a : Archive A C B 0 [] [] := ⟨rfl,rfl,fun _ _ e => by omega⟩
      exact layers_sound c hw r a z u v (by omega) y

theorem trial_sound {n : ℕ} (c : Clocks A C B) (hw : 0<W) (z : trial n W B A C = true)
    {u v : List Bool} (l : u.length + v.length = n) (mix : MixedLetters u ∨ MixedLetters v) :
    Safe ((B:ℝ)/W) (evalPair A C B u) (evalPair A C B v) := by
  rcases mix with mix|mix
  · exact trial_mixed c hw z l mix
  · exact (trial_mixed c hw z (u:=v) (v:=u) (by omega) mix).flip

end IntervalSpread.WordFlow.Fast
end
