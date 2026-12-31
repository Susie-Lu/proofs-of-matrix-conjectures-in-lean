import PF01Proof.Rectangle
namespace NLA.Statements.PF01.Eight.Slice
open Finset
noncomputable section
abbrev V := I → ℝ
abbrev Form := V →ₗ[ℝ] ℝ
/-- A centered coordinate vector on eight indices. -/
def point (i : I) : V := Pi.single i 1 - (1/8 : ℝ) • (1 : V)
/-- The sum of the centered coordinate vectors on a set. -/
def sign (s : C) : V := ∑ i ∈ s, point i

/-- A four-set has sign coordinates ±1/2 according to membership. -/
lemma sign_eval {s : C} (cutSize : s.card = 4) (i : I) :
    sign s i = if i ∈ s then 1/2 else -1/2 := by
  by_cases h : i ∈ s <;> norm_num [sign,point,Finset.sum_apply,Pi.single_apply,
    sum_sub_distrib,h,cutSize]

/-- Complementation negates the sign vector. -/
lemma sign_compl (s : C) : sign sᶜ = -sign s := by
  apply eq_neg_of_add_eq_zero_right
  unfold sign
  rw [sum_add_sum_compl]
  funext i
  simp [point,Finset.sum_apply,Pi.single_apply,sum_sub_distrib,I]

/-- The alternating sum over the rectangle of two disjoint exchanges. -/
def delta (F : C → ℝ) (i j k l : I) (s : C) :=
  F (insert i (insert k s)) - F (insert j (insert k s)) -
  (F (insert i (insert l s)) - F (insert j (insert l s)))

/-- The mixed difference of a product of linear forms is the polarized product on the two exchange
directions. -/
lemma prod_delta (A B : Form) (i j k l : I) (ki : k ≠ i) (kj : k ≠ j)
    (li : l ≠ i) (lj : l ≠ j) (s : C) (hi : i ∉ s) (hj : j ∉ s) (hk : k ∉ s) (hl : l ∉ s) :
    delta (fun z => A (sign z) * B (sign z)) i j k l s =
      A (point i - point j) * B (point k - point l) +
      A (point k - point l) * B (point i - point j) := by
  simp [delta,sign,sum_insert,ki.symm,kj.symm,li.symm,lj.symm,hi,hj,hk,hl]
  ring

/-- A function on four-sets represented by a sum of two products of linear forms. -/
def Quad (F : C → ℝ) : Prop :=
  ∃ A B D E : Form, ∀ s : C, s.card = 4 →
    F s = A (sign s) * B (sign s) + D (sign s) * E (sign s)

/-- The mixed exchange difference of a quadratic is independent of the base pair. -/
lemma quad_delta {F : C → ℝ} (hf : Quad F) (i j k l : I) (ki : k ≠ i) (kj : k ≠ j)
    (li : l ≠ i) (lj : l ≠ j) :
    ∃ c : ℝ, ∀ s : C, s.card = 2 → i ∉ s → j ∉ s → k ∉ s → l ∉ s →
      delta F i j k l s = c := by
  obtain ⟨A,B,D,E,h⟩ := hf
  refine ⟨(A (point i - point j) * B (point k - point l) + A (point k - point l) * B (point i - point j)) +
    (D (point i - point j) * E (point k - point l) + D (point k - point l) * E (point i - point j)),fun s ds hi hj hk hl => ?_⟩
  have e (a b : I) (ha : a ∉ s) (hb : b ∉ s) (ne : b ≠ a) :=
    h (insert a (insert b s)) (by simp [ha,hb,ne.symm,ds])
  have r : delta F i j k l s =
      delta (fun z => A (sign z) * B (sign z)) i j k l s +
      delta (fun z => D (sign z) * E (sign z)) i j k l s := by
    unfold delta
    rw [e i k hi hk ki,e i l hi hl li,e j k hj hk kj,e j l hj hl lj]
    ring
  rw [r,prod_delta A B i j k l ki kj li lj s hi hj hk hl,
    prod_delta D E i j k l ki kj li lj s hi hj hk hl]

/-- A coordinate outside the exchanges factors out of the rectangle difference. -/
lemma bit_delta (F : C → ℝ) (i j k l m : I) (mi : m ≠ i) (mj : m ≠ j)
    (mk : m ≠ k) (ml : m ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (s : C) (ds : s.card = 2) (hi : i ∉ s) (hj : j ∉ s) (hk : k ∉ s) (hl : l ∉ s) :
    delta (fun z => sign z m * F z) i j k l s =
      (if m ∈ s then (1/2 : ℝ) else -1/2) * delta F i j k l s := by
  have e (a b : I) (ha : a ∉ s) (hb : b ∉ s) (ne : b ≠ a) :=
    sign_eval (s := insert a (insert b s)) (by simp [ha,hb,ne.symm,ds]) m
  simp only [delta]
  rw [e i k hi hk ki,e i l hi hl li,e j k hj hk kj,e j l hj hl lj]
  simp only [mem_insert,mi,mj,mk,ml,false_or]
  ring

/-- If multiplication by every sign coordinate gives a quadratic, all rectangle differences vanish. -/
lemma flat_bits {F : C → ℝ} (hf : ∀ m, Quad (fun z => sign z m * F z)) : Flat F := by
  intro i j k l ij kl ki kj li lj s ds hi hj hk hl
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have b1 := card_insert_le i (insert j (insert k (insert l s)))
  have b2 := card_insert_le j (insert k (insert l s))
  have b3 := card_insert_le k (insert l s)
  have b4 := card_insert_le l s
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((insert i (insert j (insert k (insert l s))))ᶜ).card by
    rw [card_compl,show Fintype.card I = 8 by rfl]; omega)
  simp only [mem_compl,mem_insert,not_or] at hc
  let t : C := insert c (s.erase a)
  have dt : t.card = 2 := by
    rw [card_insert_of_notMem (fun h => hc.2.2.2.2 (mem_of_mem_erase h)),
      card_erase_of_mem ha,ds]
  have off (m : I) (hm : m ∉ s) (cm : c ≠ m) : m ∉ t := by
    simp [t,cm.symm,hm]
  have rel (m : I) (hm : m ∈ s) :
      (1/2 : ℝ) * delta F i j k l s =
        (if m ∈ t then (1/2 : ℝ) else -1/2) * delta F i j k l t := by
    obtain ⟨d,hd⟩ := quad_delta (hf m) i j k l ki kj li lj
    have e (z : I) (hz : z ∉ s) : m ≠ z := by rintro rfl; contradiction
    have he := (hd s ds hi hj hk hl).trans (hd t dt (off i hi hc.1)
      (off j hj hc.2.1) (off k hk hc.2.2.1) (off l hl hc.2.2.2.1)).symm
    rw [bit_delta F i j k l m (e i hi) (e j hj) (e k hk) (e l hl) ki kj li lj s ds hi hj hk hl,
      ite_eq_left hm,bit_delta F i j k l m (e i hi) (e j hj) (e k hk) (e l hl) ki kj li lj t dt
        (off i hi hc.1) (off j hj hc.2.1) (off k hk hc.2.2.1) (off l hl hc.2.2.2.1)] at he
    exact he
  have ea := rel a ha
  have eb := rel b hb
  rw [ite_eq_right (show a ∉ t by simp [t,show a ≠ c by rintro rfl; exact hc.2.2.2.2 ha])] at ea
  rw [ite_eq_left (show b ∈ t from mem_insert_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩))] at eb
  apply sub_eq_zero.mp
  change delta F i j k l s = 0
  linarith

/-- An odd function that becomes quadratic after each coordinate multiplication is linear on the
slice. -/
theorem odd_linear {F : C → ℝ} (hf : ∀ m, Quad (fun z => sign z m * F z))
    (ho : ∀ s : C, s.card = 4 → F sᶜ = -F s) :
    ∃ A : Form, ∀ s : C, s.card = 4 → F s = A (sign s) := by
  obtain ⟨a,b,h⟩ := flat_affine (flat_bits hf)
  refine ⟨dotProductEquiv ℝ I a,fun s hs => ?_⟩
  have hc : (sᶜ).card = 4 := by rw [card_compl,hs]; rfl
  have e := ho s hs
  rw [h _ hc,h _ hs] at e
  change F s = a ⬝ᵥ sign s
  rw [h _ hs,dotProduct,← sum_add_sum_compl s (fun i => a i * sign s i)]
  rw [sum_congr (f := fun i => a i * sign s i) (s₁ := s) rfl (g := fun i => a i * (1/2 : ℝ)) (fun i hi => by rw [sign_eval hs,ite_eq_left hi]),
    sum_congr (f := fun i => a i * sign s i) (s₁ := sᶜ) rfl (g := fun i => a i * (-1/2 : ℝ))
      (fun i hi => by rw [sign_eval hs,ite_eq_right (mem_compl.mp hi)]),
    ← sum_mul,← sum_mul]
  linarith
end
end NLA.Statements.PF01.Eight.Slice
