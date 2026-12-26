import MF15Proof.InnerBounds

/-! Propagate gains through a pair outside the suffix. -/

namespace NLA.Statements.MF15.Eight
open Matrix Finset

lemma outerBlock {a c b p q f k g l s U H V R ρ X Z : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hs : 0 < s) (hv : 0 < V)
    (hr : 0 < R) (hρ : 89/100*R ≤ ρ) (hs' : 4/5*R ≤ s)
    (ha' : a ≤ ρ) (hc' : c ≤ ρ) (hdiag : 89/100*R ≤ a+c-ρ)
    (hd : 89/100*ρ*R+2398/10000*R^2 ≤ a*c-p*q-g*f-l*k)
    (ht : 0 < a*(c*b-k*l)-p*(q*b-k*g)+f*(q*l-c*g))
    (h0 : -s*U ≤ a*U+p*H+f*(-V)) (h1 : a*U+p*H+f*(-V) ≤ X)
    (h2 : -s*H ≤ q*U+c*H+k*(-V)) (h3 : q*U+c*H+k*(-V) ≤ Z)
    (h4 : -s*(-V) ≤ g*U+l*H+b*(-V)) :
    71/100*R^2*V ≤ g*X+l*Z := by
  have hr' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd' : 0 ≤ a*c-p*q := by
    linarith only [hd,mul_nonneg hg hf,mul_nonneg hl hk,mul_pos hr' hr,sq_nonneg R]
  have h5 : s*(a*c-p*q-g*f-l*k)*V + s*(g*a*U+l*c*H) ≤ g*(c+s)*X+l*(a+s)*Z := by
    linarith only [mul_pos ht hv,mul_le_mul_of_nonneg_left h4 hd',
      mul_le_mul_of_nonneg_left h0 (mul_nonneg hl hq),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hg hp),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hg (add_nonneg hc hs.le)),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hl (add_nonneg ha hs.le))]
  have h6 : s*(a*c-p*q-g*f-l*k)*V + s*(a+c-ρ)*(s*V) ≤ (ρ+s)*(g*X+l*Z) := by
    have hpos : 0 ≤ a+c-ρ := (by positivity : 0 ≤ 89/100*R).trans hdiag
    have hh : s*V ≤ g*U+l*H := by linarith only [h4,mul_nonneg hb hv.le]
    linarith only [h5,mul_le_mul_of_nonneg_left (h0.trans h1) (mul_nonneg hg (sub_nonneg.mpr hc')),
      mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hl (sub_nonneg.mpr ha')),
      mul_le_mul_of_nonneg_left hh (mul_nonneg hs.le hpos)]
  have hscale : (ρ+s)*(71/100*R^2) ≤ s*(89/100*ρ*R+2398/10000*R^2)+s*(89/100*R)*s := by
    have h1' := sub_nonneg.mpr hρ
    have h2' := sub_nonneg.mpr hs'
    linarith only [mul_nonneg (mul_nonneg h1' h2') hr.le, mul_nonneg (sq_nonneg (s-4/5*R)) hr.le,
      mul_nonneg h1' (sq_nonneg R),mul_nonneg h2' (sq_nonneg R),pow_pos hr 3]
  apply le_of_mul_le_mul_left _ (add_pos hr' hs)
  linarith only [h6,mul_le_mul_of_nonneg_right hscale hv.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hs.le) hv.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag hs.le) (mul_pos hs hv).le]

variable (W : Eight) {R ρ : ℝ}

lemma outerGain (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    : 71/100*R^2*(-W.col8 1 t) ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  have hm' (i) := W.innerStep hb ht hn i
  simp only [he',sum_insert (show u ∉ ({v,t} : Finset _) by simp [huv,hut]),
    sum_pair hvt] at hm'
  have hdiag : 89/100*R ≤ W.A u u+W.A v v-ρ := by
    have hout : (W.suffix 2)ᶜ = {u,v} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_compl.mpr hu)
        (singleton_subset_iff.mpr (mem_compl.mpr hv))) ?_
      rw [card_compl,hb,card_pair huv]; decide
    have hsum := sum_add_sum_compl (W.suffix 2) (fun i => W.A i i)
    rw [hout,sum_pair huv,W.tr] at hsum
    have hr := h.pos
    have hl : ∑ m ∈ Icc 2 8, W.D m < 36/100*R := by
      by_contra! hh
      linarith only [h.thin 2 q le_rfl hq hm he,
        pow_le_pow_left₀ (by positivity : 0 ≤ 36/100*R) hh 2,sq_nonneg R]
    linarith only [hsum,(W.suffix_cost 2).trans hl.le,h.small]
  refine outerBlock (U:=W.col8 1 u) (H:=W.col8 1 v) (W.ha u u) (W.ha v v) (W.ha u v) (W.ha v u) (W.ha u t)
    (W.ha v t) (W.ha t u) (W.ha t v) (W.ha t t) W.hs (neg_pos.mpr (W.inN.mp hn))
    h.pos ((W.highOutside h le_rfl hq hm he hb hu).trans (h.diag u)) hs
    (h.diag u) (h.diag v) hdiag (W.innerPair h hj hq hm he ht huv hu hv)
    (W.innerDet h hc hd hs hq hm he ht hn huv hu hv).1 ?_ ?_ ?_ ?_ ?_
  · simpa [add_assoc] using (hm' u).1
  · simpa [add_assoc] using (hm' u).2
  · simpa [add_assoc] using (hm' v).1
  · simpa [add_assoc] using (hm' v).2
  simpa [add_assoc] using (hm' t).1

end NLA.Statements.MF15.Eight

namespace NLA.Statements.MF15.Eight
open Matrix Finset
variable (W : Eight) {R ρ : ℝ}

lemma outerPush (u t i : Fin 6) (hu : u ≠ t) (d : ℝ) (hd : 0 ≤ d) (ha : d ≤ W.A u u)
    (k : ℕ) :
    d^k*(W.A i t*W.A t u+W.A i u*W.A u u) ≤ (W.A^(2+k)) i u := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,add_zero,sq,Matrix.mul_apply]
    exact pair_lower (fun r => W.A i r * W.A r u) t u hu.symm
      (fun _ _ _ => mul_nonneg (W.ha _ _) (W.ha _ _))
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (2+k),Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(2+k)) i r*W.A r u)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u))
    rw [mul_comm ((W.A^(2+k)) i u) (W.A u u)]
    exact mul_le_mul ha ih (mul_nonneg (pow_nonneg hd _) (add_nonneg (mul_nonneg (W.ha _ _) (W.ha _ _))
      (mul_nonneg (W.ha _ _) (W.ha _ _)))) (W.ha u u)

lemma outerShare (hr : 0 < R) (hs : 4/5*R ≤ W.s) (u : Fin 6)
    (ha : 89/100*R ≤ W.A u u) (hx : 0 ≤ W.col8 2 u) :
    71/100*R^2*(-W.col8 1 u) ≤ W.A u u*W.col8 2 u := by
  have hh : -W.s*W.col8 1 u ≤ W.col8 2 u := by
    unfold col8
    linarith only [lev_pair W.hd W.hs 2 u W.j,powers_nn W.ha 2 u W.j]
  rcases le_total (-W.col8 1 u) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans (mul_nonneg (W.ha _ _) hx)
  have hmin : 71/100*R^2 ≤ W.A u u*W.s := by
    linarith only [mul_le_mul ha hs (by positivity) (W.ha u u), sq_nonneg R]
  linarith only [mul_le_mul_of_nonneg_right hmin e,mul_le_mul_of_nonneg_left hh (W.ha u u)]

lemma outerPay (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hu2 : 0 ≤ W.col8 2 u) (hv2 : 0 ≤ W.col8 2 v) (k : ℕ) :
    (89/100*R)^k*(71/100*R^2)*W.X 2 ≤
      (W.A^(2+k)) (W.v 2) u * W.col8 2 u + (W.A^(2+k)) (W.v 2) v * W.col8 2 v := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hut : u ≠ t := fun e => hu (e.symm ▸ ht)
  have hvt : v ≠ t := fun e => hv (e.symm ▸ ht)
  have he' : (W.innerSet t)ᶜ = {u,v,t} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,innerSet,hu,hv]
    rw [card_compl,innerSet,card_erase_of_mem ht,hb]
    simp [huv,hut,hvt]
  let i := W.v 2
  have hh := (W.innerStep hb ht hn i).2
  rw [he',sum_insert (show u ∉ ({v,t} : Finset _) by simp [huv,hut]),sum_pair hvt] at hh
  have ha := W.highOutside h le_rfl hq hm he hb hu
  have hb' := W.highOutside h le_rfl hq hm he hb hv
  have hr := h.pos
  have hg := W.outerGain h hj hc hd hs hq hm he ht hn huv hu hv
  have hu' := W.outerShare hr hs u ha hu2
  have hv' := W.outerShare hr hs v hb' hv2
  let d := 89/100*R
  have hp : 0 ≤ d := by unfold d; positivity
  have hpay : 71/100*R^2*(-W.col8 2 i) ≤
      (W.A i t*W.A t u+W.A i u*W.A u u)*W.col8 2 u+
      (W.A i t*W.A t v+W.A i v*W.A v v)*W.col8 2 v := by
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 71/100*R^2),
      mul_le_mul_of_nonneg_left hg (W.ha i t),mul_le_mul_of_nonneg_left hu' (W.ha i u),
      mul_le_mul_of_nonneg_left hv' (W.ha i v)]
  change d^k*_* (-W.col8 2 i) ≤ (W.A^(2+k)) i u * _ + (W.A^(2+k)) i v * _
  linarith only [mul_le_mul_of_nonneg_left hpay (pow_nonneg hp k),
    mul_le_mul_of_nonneg_right (W.outerPush u t i hut d hp ha k) hu2,
    mul_le_mul_of_nonneg_right (W.outerPush v t i hvt d hp hb' k) hv2]

lemma outerEnd (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ) (hw : W.AllShiftCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    {t : Fin 6} (ht : t ∈ W.suffix 2) (hn : t ∈ W.N 1)
    (h2 : (W.N 2).card ≤ 1) : False := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,hb]; decide
  obtain ⟨u,v,huv,hout⟩ := card_eq_two.mp hcard
  have hu : u ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  have hv : v ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  let i := W.v 2
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hiu : i ≠ u := fun e => hu (e ▸ hi)
  have hiv : i ≠ v := fun e => hv (e ▸ hi)
  have hi2 : i ∈ W.N 2 := W.v_in 2 (by decide)
  have hiq : i ∈ W.N q := by unfold i; rw [← he]; exact W.v_in q hm
  have hq' : q ≠ 3 := by rintro rfl; exact W.near hi2 hiq
  let k := q-4
  have hk : k ≤ 4 := by unfold k; omega
  have hL : q-2 = 2+k := by unfold k; omega
  have hy (j) (hj : j ≠ i) : 0 ≤ W.col8 2 j :=
    le_of_not_gt fun hh => hj (card_le_one.mp h2 j (W.inN.mpr hh) _ hi2)
  have hbad : (W.A^(2+k)) i i * (-W.X 2) +
      ((W.A^(2+k)) i u * W.col8 2 u + (W.A^(2+k)) i v * W.col8 2 v) < 0 := by
    have hneg : (∑ j, (W.A^(2+k)) i j * W.col8 2 j) < 0 := by
      unfold col8
      rw [← Matrix.mul_apply,← W.lev_long,show 2+1+(2+k)=q+1 by omega]
      exact W.inN.mp hiq
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (W.A^(2+k)) i j * W.col8 2 j)
      (subset_univ ({i,u,v} : Finset _)) (fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (hy j (fun e => hj (mem_insert.mpr (Or.inl e)))))
    rw [sum_insert (by simp [hiu,hiv] : i ∉ ({u,v} : Finset _)),sum_pair huv] at hh
    rw [show -W.X 2 = W.col8 2 i from neg_neg _]
    exact hh.trans_lt hneg
  have hr := h.pos
  have pay := W.outerPay h hj hc hd hs hq hm he ht hn huv hu hv (hy u hiu.symm) (hy v hiv.symm) k
  let d := 89/100*R
  have hcost := hw hs i 2 q le_rfl hq hm hi2 hiq
  rw [hL] at hcost
  have hcoeff : 2*R^(2+k) ≤ 5*d^k*(71/100*R^2) := by
    have hh : (2:ℝ) ≤ 5*(89/100:ℝ)^k*(71/100) := by
      interval_cases k <;> norm_num
    unfold d
    rw [mul_pow,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg R) (pow_nonneg hr.le k))]
  have hh := mul_le_mul_of_nonneg_right (hcost.trans hcoeff) (W.xp 2 (by decide)).le
  change (W.A^(2+k)) (W.v 2) (W.v 2) * (-W.X 2) +
      ((W.A^(2+k)) (W.v 2) u * W.col8 2 u + (W.A^(2+k)) (W.v 2) v * W.col8 2 v) < 0 at hbad
  unfold d at hh
  linarith only [hh,pay,hbad]

lemma outerChoice (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ) (hw : W.AllShiftCost R)
    (ha : W.AllCost R) (hf : W.FineCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2) :
    (W.N 2).card = 2 := by
  obtain ⟨t,hn,ht⟩ := W.noHighStart h ha hw hf hs hq hm he
  have hu := W.innerSecond h hj hc hd hs hq hm he ht hn
  by_contra hh
  exact W.outerEnd h hj hc hd hw hs hq hm he ht hn (by omega)

lemma outerThird (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (ht : W.v 1 ∈ W.suffix 2) (h1 : (W.N 1).card ≤ 1) :
    625/1000*R^2*W.X 1 ≤ W.col8 3 (W.v 1) := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hcard : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,hb]; decide
  obtain ⟨u,v,huv,hout⟩ := card_eq_two.mp hcard
  have hu : u ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  have hv : v ∉ W.suffix 2 := mem_compl.mp (by rw [hout]; simp)
  let i := W.v 2
  let t := W.v 1
  have hn : t ∈ W.N 1 := W.v_in 1 (by decide)
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  have h2 : W.N 2 ⊆ {u,v,i} := by
    intro r hr
    by_cases hh : r ∈ W.suffix 2
    · rcases (W.innerFill hb ht hn r hh).1 2 hr with ⟨_,_,e⟩|⟨e,_⟩
      · simp [i,e]
      omega
    have hh' := mem_compl.mpr hh
    rw [hout,mem_insert,mem_singleton] at hh'
    simp only [mem_insert,mem_singleton]
    exact hh'.imp_right Or.inl
  have hg : 71/100*R^2*W.X 1 ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v :=
    W.outerGain h hj hc hd hs hq hm he ht hn huv hu hv
  have hy := W.xp 1 (by decide)
  have loss : -(85/1000*R^2*W.X 1) ≤ W.A t i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i t*W.X 1 ≤ W.col8 2 i at hh
    have hiq : i ∈ W.N q := by unfold i; rw [← he]; exact W.v_in q hm
    have hl := (hc hs i 2 q le_rfl hq hm (W.v_in 2 (by decide)) hiq).1
    linarith only [mul_le_mul_of_nonneg_left hh (W.ha t i),
      mul_le_mul_of_nonneg_right (square_edge W.ha i t i) hy.le,
      mul_le_mul_of_nonneg_right hl hy.le]
  have keep : W.A t u*W.col8 2 u+(W.A t v*W.col8 2 v+W.A t i*W.col8 2 i) ≤ W.col8 3 t := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A t r*W.col8 2 r)
      (subset_univ ({u,v,i} : Finset _)) (fun r _ hr =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr (h2 (W.inN.mpr h'))))
    rw [sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    exact hh
  change _ ≤ W.col8 3 t
  linarith only [hg,loss,keep]

lemma outerAgain (h : W.Spectral R ρ)
    {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (ht : W.v 1 ∈ W.suffix 2) (hg : 625/1000*R^2*W.X 1 ≤ W.col8 3 (W.v 1)) :
    ∃ r, 3 < r ∧ r ≤ 8 ∧ W.v 3 ∈ W.N r := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  have hn : W.v 3 ≠ W.v 1 := by
    intro e
    have hh := W.inN.mp (W.v_in 3 (by decide))
    rw [e] at hh
    have hp := W.xp 1 (by decide)
    exact hh.not_ge ((by positivity : 0 ≤ 625/1000*R^2*W.X 1).trans hg)
  have hi : W.v 3 ∈ W.innerSet (W.v 1) :=
    mem_erase.mpr ⟨hn,mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)⟩
  obtain ⟨a,b,ha,hab,hb,ea,eb⟩ := W.innerTwice hb ht (W.v_in 1 (by decide)) hi
  have ha' : a ≠ 2 := by rintro rfl; exact W.different 2 (by decide) ea.symm
  exact ⟨b,by omega,hb,eb ▸ W.v_in b hb⟩

lemma laterHigh (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (ht : W.v 1 ∈ W.suffix 2) (h1 : (W.N 1).card ≤ 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hv2 : v ∈ W.N 2) (h2 : W.N 2 ⊆ {v,W.v 2}) :
    W.A (W.v 1) u*W.col8 3 u+W.A (W.v 1) u*W.A u v*(-W.col8 2 v) ≥
      391/1000*R^3*W.X 1 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  let i := W.v 2
  let t := W.v 1
  have hn : t ∈ W.N 1 := W.v_in 1 (by decide)
  have hi : i ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 2 ∈ Icc 2 8)
  have hui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hvi : v ≠ i := fun e => hv (e.symm ▸ hi)
  have hx := W.xp 1 (by decide)
  have hr := h.pos
  have hg : 71/100*R^2*W.X 1 ≤ W.A t u*W.col8 2 u+W.A t v*W.col8 2 v :=
    W.outerGain h hj hc hd hs hq hm he ht hn huv hu hv
  have hg' : 71/100*R^2*W.X 1 ≤ W.A t u*W.col8 2 u := by
    have hh : W.col8 2 v < 0 := W.inN.mp hv2
    linarith only [hg,mul_nonpos_of_nonneg_of_nonpos (W.ha t v) hh.le]
  have hcube : W.A t u*W.A u i*W.A i t ≤ (W.A^3) i i := by
    have hh := single_le_sum (f:=fun r => W.A i r*(W.A^2) r i)
      (fun _ _ => mul_nonneg (W.ha _ _) (powers_nn W.ha _ _ _)) (mem_univ t)
    rw [← Matrix.mul_apply,← pow_succ'] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (square_edge W.ha t u i) (W.ha i t)]
  have loss : -(24/100*R^3*W.X 1) ≤ W.A t u*W.A u i*W.col8 2 i := by
    have hh := W.simpleSum (by decide) h1 1 i
    rw [pow_one] at hh
    change -W.A i t*W.X 1 ≤ W.col8 2 i at hh
    have hiq : i ∈ W.N q := by unfold i; rw [← he]; exact W.v_in q hm
    have hl := (hc hs i 2 q le_rfl hq hm (W.v_in 2 (by decide)) hiq).2
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (W.ha t u) (W.ha u i)),
      mul_le_mul_of_nonneg_right (hcube.trans hl) hx.le]
  have keep : W.A u u*W.col8 2 u+(W.A u v*W.col8 2 v+W.A u i*W.col8 2 i) ≤ W.col8 3 u := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun r => W.A u r*W.col8 2 r)
      (subset_univ ({u,v,i} : Finset _)) (fun r _ hr =>
        mul_nonneg (W.ha _ _) (le_of_not_gt fun h' => hr (mem_insert.mpr (.inr (h2 (W.inN.mpr h'))))))
    rw [sum_insert (by simp [huv,hui] : u ∉ ({v,i} : Finset _)),sum_pair hvi] at hh
    unfold col8 at hh ⊢
    rw [← Matrix.mul_apply,← lev_next W.hd] at hh
    exact hh
  have hb' := W.highOutside h le_rfl hq hm he hb hu
  change W.A t u*W.col8 3 u+W.A t u*W.A u v*(-W.col8 2 v) ≥ _
  linarith only [loss,mul_le_mul_of_nonneg_left keep (W.ha t u),
    mul_le_mul hb' hg' (by positivity) (W.ha u u),mul_pos (pow_pos hr 3) hx]

lemma laterPath (t e u : Fin 6) (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ W.A u u) (k : ℕ) :
    d^k*((W.A^2) e t*W.A t u) ≤ (W.A^(3+k)) e u := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,add_zero,pow_succ W.A 2,Matrix.mul_apply]
    exact single_le_sum (f:=fun r => (W.A^2) e r * W.A r u)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ t)
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,pow_succ W.A (3+k),Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum (f:=fun r => (W.A^(3+k)) e r*W.A r u)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u))
    rw [mul_comm ((W.A^(3+k)) e u) (W.A u u)]
    exact mul_le_mul hu ih (mul_nonneg (pow_nonneg hd _) (mul_nonneg
      (powers_nn W.ha _ _ _) (W.ha _ _))) (W.ha u u)

lemma laterShort (_h : W.Spectral R ρ) (hc : W.AllCost R)
    (h1 : (W.N 1).card ≤ 1) (h3 : (W.N 3).card ≤ 1)
    (hg : 625/1000*R^2*W.X 1 ≤ W.col8 3 (W.v 1)) :
    W.v 3 ∉ W.N 5 := by
  intro hn
  let e := W.v 3
  let t := W.v 1
  have hx := W.xp 1 (by decide)
  have he : 0 < W.X 3 := W.xp 3 (by decide)
  have hne : t ≠ e := by
    intro h'
    change _ ≤ W.col8 3 t at hg
    rw [h'] at hg
    change 0 < -W.col8 3 e at he
    linarith only [he,hg,mul_nonneg (sq_nonneg R) hx.le]
  have hbad : (W.A^2) e t*W.col8 3 t + (W.A^2) e e * (-W.X 3) < 0 := by
    rw [show -W.X 3 = W.col8 3 e from neg_neg _]
    have hh := pair_lower (fun r => (W.A^2) e r * W.col8 3 r) t e hne (fun r _ hr =>
      mul_nonneg (powers_nn W.ha _ _ _) (le_of_not_gt fun h' => hr
        (card_le_one.mp h3 r (W.inN.mpr h') e (W.v_in 3 (by decide)))))
    refine hh.trans_lt ?_
    unfold col8
    rw [← Matrix.mul_apply,← W.lev_long]
    exact W.inN.mp hn
  have hh := W.simpleSum (by decide) h1 2 e
  have hl : W.X 3 ≤ (W.A^2) e t*W.X 1 := by
    change -(W.A^2) e t * W.X 1 ≤ W.col8 3 e at hh
    change -W.col8 3 e ≤ _
    linarith only [hh]
  have hcost : 4*(W.A^2) e e ≤ R^2 :=
    hc e 3 5 le_rfl (by decide) (by decide) (W.v_in 3 (by decide)) hn
  change _ ≤ W.col8 3 t at hg
  linarith only [hbad,mul_le_mul_of_nonneg_left hg (powers_nn W.ha 2 e t),
    mul_le_mul_of_nonneg_right hcost he.le,mul_le_mul_of_nonneg_left hl (sq_nonneg R),
    mul_nonneg (sq_nonneg R) he.le]

lemma laterLong (h : W.Spectral R ρ) (hc : W.AllCost R)
    (hs : 4/5*R ≤ W.s) (h1 : (W.N 1).card ≤ 1) (h3 : (W.N 3).card ≤ 1)
    {u v : Fin 6} (huv : u ≠ v) (hu : u ∉ W.suffix 2) (hv : v ∉ W.suffix 2)
    (hv2 : v ∈ W.N 2) (ha : 89/100*R ≤ W.A u u)
    (hg : W.A (W.v 1) u*W.col8 3 u+W.A (W.v 1) u*W.A u v*(-W.col8 2 v) ≥
      391/1000*R^3*W.X 1)
    {r : ℕ} (hr : 7 ≤ r) (hm : r ≤ 8) (hn : W.v 3 ∈ W.N r) : False := by
  let e := W.v 3
  let t := W.v 1
  let k := r-7
  let d := 4/5*R
  have hR := h.pos
  have hd : 0 < d := by unfold d; positivity
  have hk : k ≤ 1 := by unfold k; omega
  have hr' : 3+(4+k)=r := by unfold k; omega
  have hx := W.xp 1 (by decide)
  have he := W.xp 3 (by decide)
  have hi : e ∈ W.suffix 2 := mem_image_of_mem W.v (by decide : 3 ∈ Icc 2 8)
  have heu : e ≠ u := fun eq => hu (eq ▸ hi)
  have hev : e ≠ v := fun eq => hv (eq ▸ hi)
  have hnn (i) (hi : i ≠ e) : 0 ≤ W.col8 3 i :=
    le_of_not_gt fun hh => hi (card_le_one.mp h3 i (W.inN.mpr hh) e (W.v_in 3 (by decide)))
  have hbad : (W.A^(4+k)) e e * (-W.X 3) +
      ((W.A^(4+k)) e u * W.col8 3 u + (W.A^(4+k)) e v * W.col8 3 v) < 0 := by
    have hneg : (∑ j, (W.A^(4+k)) e j * W.col8 3 j) < 0 := by
      unfold col8
      rw [← Matrix.mul_apply,← W.lev_long,show 3+1+(4+k)=r+1 by omega]
      exact W.inN.mp hn
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (W.A^(4+k)) e j * W.col8 3 j)
      (subset_univ ({e,u,v} : Finset _)) (fun j _ hj =>
        mul_nonneg (powers_nn W.ha _ _ _) (hnn j (fun eq => hj (mem_insert.mpr (Or.inl eq)))))
    rw [sum_insert (by simp [heu,hev] : e ∉ ({u,v} : Finset _)),sum_pair huv] at hh
    rw [show -W.X 3 = W.col8 3 e from neg_neg _]
    exact hh.trans_lt hneg
  have hdu : d ≤ W.A u u := by unfold d; linarith only [ha,hR]
  have hpu := W.laterPath t e u d hd.le hdu (k+1)
  rw [show 3+(k+1)=4+k by omega,pow_succ] at hpu
  have hpv : d^k*((W.A^2) e t*W.A t u)*W.A u v ≤ (W.A^(4+k)) e v := by
    rw [show 4+k=3+k+1 by omega,pow_succ W.A,Matrix.mul_apply]
    refine le_trans (mul_le_mul_of_nonneg_right (W.laterPath t e u d hd.le hdu k) (W.ha u v)) ?_
    exact single_le_sum (f:=fun j => (W.A^(3+k)) e j*W.A j v)
      (fun _ _ => mul_nonneg (powers_nn W.ha _ _ _) (W.ha _ _)) (mem_univ u)
  have hv' : d*(-W.col8 2 v) ≤ W.col8 3 v := by
    have hh : W.col8 3 v + W.s*W.col8 2 v = (W.A^3) v W.j := lev_pair W.hd W.hs 3 v W.j
    have hn' : W.col8 2 v < 0 := W.inN.mp hv2
    change d ≤ W.s at hs
    linarith only [hh,powers_nn W.ha 3 v W.j,mul_le_mul_of_nonpos_right hs hn'.le]
  have hv'' := mul_le_mul hpv hv' (mul_nonneg hd.le (neg_pos.mpr (W.inN.mp hv2)).le)
    (powers_nn W.ha (4+k) e v)
  have hlow : W.X 3 ≤ (W.A^2) e t*W.X 1 := by
    have hh := W.simpleSum (by decide) h1 2 e
    change -(W.A^2) e t * W.X 1 ≤ W.col8 3 e at hh
    change -W.col8 3 e ≤ _
    linarith only [hh]
  have hcost := hc e 3 r le_rfl (by omega) hm (W.v_in 3 (by decide)) hn
  rw [show r-3=4+k by omega] at hcost
  have hcoeff : R^(4+k) ≤ 4*d^k*d*(391/1000*R^3) := by
    have hh : (1:ℝ) ≤ 4*(4/5:ℝ)^k*(4/5)*(391/1000) := by
      interval_cases k <;> norm_num
    unfold d
    rw [mul_pow,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hR.le 4) (pow_nonneg hR.le k))]
  change W.A t u*W.col8 3 u+W.A t u*W.A u v*(-W.col8 2 v) ≥ _ at hg
  linarith only [hbad,hv'',mul_le_mul_of_nonneg_right hpu (hnn u heu.symm),
    mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg (pow_nonneg hd.le k) hd.le)
      (powers_nn W.ha 2 e t)),mul_le_mul_of_nonneg_right hcost he.le,
    mul_le_mul_of_nonneg_right hcoeff he.le,
    mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4*d^k*d*(391/1000*R^3))]

lemma laterChoice (h : W.Spectral R ρ) (hj : W.SquareBound R ρ)
    (hc : W.MidCost R) (hd : W.InnerBound R ρ) (hw : W.AllShiftCost R)
    (ha : W.AllCost R) (hf : W.FineCost R)
    (hs : 4/5*R ≤ W.s) {q : ℕ} (hq : 2 < q) (hm : q ≤ 8) (he : W.v q = W.v 2)
    (h1 : (W.N 1).card ≤ 1) (h3 : (W.N 3).card ≤ 1) :
    W.v 3 ∈ W.N 6 ∧ ∀ r, 3 < r → r ≤ 8 → W.v 3 ∈ W.N r → r = 6 := by
  obtain ⟨hb,-⟩ := W.twoShape (W.suffix_card h le_rfl hq hm he)
  obtain ⟨t,hn,ht⟩ := W.noHighStart h ha hw hf hs hq hm he
  have ht1 := card_le_one.mp h1 t hn _ (W.v_in 1 (by decide))
  subst t
  have hg := W.outerThird h hj hc hd hs hq hm he ht h1
  have hcard := W.outerChoice h hj hc hd hw ha hf hs hq hm he
  obtain ⟨v,hv,hvi⟩ := exists_mem_ne (by omega : 1 < (W.N 2).card) (W.v 2)
  have h2 : W.N 2 ⊆ {v,W.v 2} := by
    have hsub : ({v,W.v 2} : Finset _) ⊆ W.N 2 :=
      insert_subset hv (singleton_subset_iff.mpr (W.v_in 2 (by decide)))
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvi,hcard])).symm.subset
  have hv' : v ∉ W.suffix 2 := by
    intro hvs
    rcases (W.innerFill hb ht hn v hvs).1 2 hv with ⟨_,_,e⟩|⟨e,_⟩
    · exact hvi e.symm
    omega
  have htwo : (W.suffix 2)ᶜ.card = 2 := by rw [card_compl,hb]; decide
  obtain ⟨u,hu,huv⟩ := exists_mem_ne (by omega : 1 < (W.suffix 2)ᶜ.card) v
  have hu' := mem_compl.mp hu
  have hh := W.laterHigh h hj hc hd hs hq hm he ht h1 huv hu' hv' hv h2
  have uniq (r : ℕ) (hr : 3 < r) (hr' : r ≤ 8) (hret : W.v 3 ∈ W.N r) : r = 6 := by
    by_cases hr7 : 7 ≤ r
    · exact (W.laterLong h ha hs h1 h3 huv hu' hv' hv
        (W.highOutside h le_rfl hq hm he hb hu') hh hr7 hr' hret).elim
    have h4 : r ≠ 4 := by rintro rfl; exact W.near (W.v_in 3 (by decide)) hret
    have h5 : r ≠ 5 := by rintro rfl; exact W.laterShort h ha h1 h3 hg hret
    omega
  obtain ⟨r,hr,hr',hret⟩ := W.outerAgain h hq hm he ht hg
  exact ⟨uniq r hr hr' hret ▸ hret,uniq⟩
end NLA.Statements.MF15.Eight
