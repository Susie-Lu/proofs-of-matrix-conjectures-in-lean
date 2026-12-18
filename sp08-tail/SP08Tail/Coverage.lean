import SP08Tail.Certificates

/-!
Chart lookup tables, and the packed cone check that reads them.
-/

-- module ChartLookup
section
namespace IntervalSpread.Certificate

/-- The split index is stored explicitly so lookup only evaluates the selected branch. -/
inductive ChartLookup (α : Type) where
  | block (xs : Array α)
  | split (index : ℕ) (left right : ChartLookup α)

namespace ChartLookup

def rows {α : Type} : ChartLookup α → Array α
  | .block xs => xs
  | .split _ a b => a.rows ++ b.rows

def count {α : Type} : ChartLookup α → ℕ
  | .block xs => xs.size
  | .split k _ b => k+b.count

def valid {α : Type} : ChartLookup α → Bool
  | .block _ => true
  | .split k a b => decide (k=a.count) && a.valid && b.valid

def get {α : Type} : ChartLookup α → ℕ → Option α
  | .block xs, i => xs[i]?
  | .split k a b, i => if i<k then a.get i else b.get (i-k)

theorem correct {α : Type} (t : ChartLookup α) (h : t.valid=true) :
    t.count=t.rows.size ∧ ∀ i, t.get i=t.rows[i]? := by
  induction t with
  | block xs => exact ⟨rfl,fun _ => rfl⟩
  | split k a b ha hb =>
    obtain ⟨⟨hk,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    have eq := of_decide_eq_true hk
    obtain ⟨sa,ea⟩ := ha h1
    obtain ⟨sb,eb⟩ := hb h2
    refine ⟨by simp [count,rows,eq,sa,sb],?_⟩
    intro i
    simp only [get,rows,Array.getElem?_append,eq,sa,ea,eb]

end ChartLookup

end IntervalSpread.Certificate
end

-- module ConePackedCheck
section
namespace IntervalSpread.Certificate
namespace PackedForm

def encode (B : ℤ) (f : Form) : ℤ :=
  f.x + B * (f.p + B * (f.z + B * (f.w + B * f.t)))

private theorem digit {B a b c d : ℤ} (hB : 0 < B)
    (h : a + B*b = c + B*d) (bound : |a-c| < B) : a = c ∧ b = d := by
  have hd : B ∣ a-c := ⟨d-b, by linear_combination h⟩
  have ha : a=c := by
    by_contra ne
    exact (not_le_of_gt bound) (Int.le_abs_of_dvd (sub_ne_zero.mpr ne) hd)
  refine ⟨ha, mul_left_cancel₀ (ne_of_gt hB) ?_⟩
  omega

theorem encode_injective {B : ℤ} (hB : 0 < B) {f g : Form} (h : encode B f = encode B g)
    (hx : |f.x-g.x| < B) (hp : |f.p-g.p| < B) (hz : |f.z-g.z| < B)
    (hw : |f.w-g.w| < B) : f = g := by
  obtain ⟨ex,h1⟩ := digit hB h hx
  obtain ⟨ep,h2⟩ := digit hB h1 hp
  obtain ⟨ez,h3⟩ := digit hB h2 hz
  obtain ⟨ew,et⟩ := digit hB h3 hw
  cases f; cases g; congr

private def base : ℤ := 2^192
private structure Code where
  value : ℤ
  size : ℤ

private def coord (f : Form) : Fin 5 → ℤ := ![f.x,f.p,f.z,f.w,f.t]
private def Rel (f : Form) (q : Code) : Prop :=
  encode base f = q.value ∧ ∀ i, |coord f i| ≤ q.size

private def ofForm (f : Form) : Code :=
  ⟨encode base f, |f.x| + |f.p| + |f.z| + |f.w| + |f.t|⟩
private def zero : Code := ⟨0,0⟩
private def add (a b : Code) : Code := ⟨a.value+b.value,a.size+b.size⟩
private def scale (n : ℕ) (a : Code) : Code := ⟨n*a.value,n*a.size⟩
private def neg (a : Code) : Code := ⟨-a.value,a.size⟩

private theorem ofForm_rel (f : Form) : Rel f (ofForm f) := by
  refine ⟨rfl,?_⟩
  intro i
  fin_cases i <;> simp [coord,ofForm] <;> linarith [abs_nonneg f.x,abs_nonneg f.p,
    abs_nonneg f.z,abs_nonneg f.w,abs_nonneg f.t]

private theorem zero_rel : Rel Form.zero zero := by
  refine ⟨by simp [encode,Form.zero,zero],?_⟩
  intro i
  fin_cases i <;> simp [coord,Form.zero,zero]

private theorem add_rel {f g : Form} {a b : Code} (h : Rel f a) (k : Rel g b) :
    Rel (f.plus g) (add a b) := by
  refine ⟨?_,?_⟩
  · rw [show encode base (f.plus g) = encode base f+encode base g by simp [encode,Form.plus]; ring,h.1,k.1]
    rfl
  · intro i
    have e : coord (f.plus g) i=coord f i+coord g i := by fin_cases i <;> rfl
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (h.2 i) (k.2 i))

private theorem scale_rel (n : ℕ) {f : Form} {a : Code} (h : Rel f a) :
    Rel (f.smul n) (scale n a) := by
  refine ⟨?_,?_⟩
  · rw [show encode base (f.smul n)=n*encode base f by simp [encode,Form.smul]; ring,h.1]
    rfl
  · intro i
    have e : coord (f.smul n) i=(n:ℤ)*coord f i := by fin_cases i <;> rfl
    rw [e,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h.2 i) (Int.natCast_nonneg _)

private theorem neg_rel {f : Form} {a : Code} (h : Rel f a) : Rel (f.smul (-1)) (neg a) := by
  refine ⟨?_,?_⟩
  · rw [show encode base (f.smul (-1)) = -encode base f by simp [encode,Form.smul]; ring,h.1]
    rfl
  · intro i
    have e : coord (f.smul (-1)) i= -coord f i := by fin_cases i <;> simp [coord,Form.smul]
    rw [e,abs_neg]
    exact h.2 i

private def same (a b : Code) := decide (a.value=b.value ∧ a.size+b.size < base)
private theorem same_sound {a b : Code} {f g : Form} (hf : Rel f a) (hg : Rel g b)
    (test : same a b=true) : f=g := by
  obtain ⟨eq,small⟩ := of_decide_eq_true test
  have bd (i : Fin 5) : |coord f i-coord g i| < base := by
    have t := abs_sub_le (coord f i) 0 (coord g i)
    simp only [sub_zero,zero_sub,abs_neg] at t
    exact (t.trans (add_le_add (hf.2 i) (hg.2 i))).trans_lt small
  exact encode_injective (by decide : 0<base) (hf.1.trans (eq.trans hg.1.symm))
    (bd 0) (bd 1) (bd 2) (bd 3)

private def linear (hs : List Code) : Combination → Code
  | [] => zero
  | (i,c)::rest => add (scale c ((hs[i]?).getD zero)) (linear hs rest)

private theorem linear_rel {hs : List Form} {cs : List Code}
    (h : ∀ i : ℕ, Rel ((hs[i]?).getD Form.zero) ((cs[i]?).getD zero)) (w : Combination) :
    Rel (combination hs w) (linear cs w) := by
  induction w with
  | nil => exact zero_rel
  | cons a _ ih => exact add_rel (scale_rel a.2 (h a.1)) ih

private def row (w : FiveTuple Code) (r : ChartRow) : Code :=
  add (add (add (add (scale r.a w.a) (scale r.b w.b)) (scale r.c w.c)) (scale r.d w.d)) (scale r.e w.e)

private def rowTest (w : FiveTuple Code) (n : ℕ) (r : ChartRow) (t : Code) :=
  same (scale 1000 (row w r)) (scale n t)

private theorem row_sound {w : FiveTuple Code} {v : FiveTuple Form}
    (ha : Rel v.a w.a) (hb : Rel v.b w.b) (hc : Rel v.c w.c) (hd : Rel v.d w.d)
    (he : Rel v.e w.e) {n : ℕ} {r : ChartRow} {t : Form} {q : Code} (ht : Rel t q)
    (test : rowTest w n r q = true) : rowIdentity v n r t=true := by
  exact decide_eq_true (same_sound (scale_rel 1000 (add_rel (add_rel (add_rel
    (add_rel (scale_rel r.a ha) (scale_rel r.b hb)) (scale_rel r.c hc)) (scale_rel r.d hd))
    (scale_rel r.e he))) (scale_rel n ht) test)

private def test (lookup : ℕ → Option (MassData ChartRow)) (t : MassData Code) (cs : List Code) :
    CoverTree → Bool
  | .fork f a b => test lookup t (ofForm f :: cs) a && test lookup t (neg (ofForm f) :: cs) b
  | .leaf i n w =>
    match lookup i with
    | none => false
    | some r =>
      let v := w.map (linear cs)
      decide (0<n) && rowTest v n r.x t.x && rowTest v n r.y t.y &&
        rowTest v n r.p t.p && rowTest v n r.z t.z && rowTest v n r.w t.w && rowTest v n r.gap t.gap

private theorem test_sound (charts : Array (MassData ChartRow)) (target : MassData Form)
    (lookup : ℕ → Option (MassData ChartRow)) (hl : ∀ i, lookup i=charts[i]?)
    (tree : CoverTree) {hs : List Form} {cs : List Code}
    (hc : ∀ i : ℕ, Rel ((hs[i]?).getD Form.zero) ((cs[i]?).getD zero))
    (ok : test lookup (target.map ofForm) cs tree=true) : tree.check charts target hs=true := by
  induction tree generalizing hs cs with
  | fork f a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply iha _ ha
      intro i
      cases i with
      | zero => exact ofForm_rel f
      | succ j => exact hc j
    · apply ihb _ hb
      intro i
      cases i with
      | zero => exact neg_rel (ofForm_rel f)
      | succ j => exact hc j
  | leaf i n w =>
    simp only [CoverTree.check,test,hl] at ok ⊢
    cases e : charts[i]? with
    | none => simp [e] at ok
    | some r =>
      rw [e] at ok
      simp only [leafIdentity,Bool.and_eq_true] at ok ⊢
      obtain ⟨⟨⟨⟨⟨⟨hn,hx⟩,hy⟩,hp⟩,hz⟩,hw⟩,hg⟩ := ok
      have rowOk := fun (r : ChartRow) (f : Form) =>
        @row_sound (w.map (linear cs)) (w.map (combination hs))
          (linear_rel hc w.a) (linear_rel hc w.b) (linear_rel hc w.c)
          (linear_rel hc w.d) (linear_rel hc w.e) n r f (ofForm f) (ofForm_rel f)
      exact ⟨⟨⟨⟨⟨⟨hn,rowOk _ _ hx⟩,rowOk _ _ hy⟩,rowOk _ _ hp⟩,rowOk _ _ hz⟩,rowOk _ _ hw⟩,rowOk _ _ hg⟩

def indexedCheck (tree : CoverTree) (index : ChartLookup (MassData ChartRow)) (target : MassData Form) (hs : List Form) :=
  test index.get (target.map ofForm) (hs.map ofForm) tree

theorem indexed_sound {tree : CoverTree} {charts : Array (MassData ChartRow)}
    {index : ChartLookup (MassData ChartRow)} (valid : index.valid=true) (eq : index.rows=charts)
    {target : MassData Form} {hs : List Form} (ok : indexedCheck tree index target hs=true) :
    tree.check charts target hs=true := by
  have h := (index.correct valid).2
  rw [eq] at h
  apply test_sound charts target _ h tree _ ok
  intro i
  rw [List.getElem?_map]
  cases hs[i]? with
  | none => exact zero_rel
  | some f => exact ofForm_rel f

end PackedForm
end IntervalSpread.Certificate
end
