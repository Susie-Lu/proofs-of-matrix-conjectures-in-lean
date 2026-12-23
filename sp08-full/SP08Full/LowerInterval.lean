import LowDegrees

open RightCore
open RightSpread (NoMixed single_of_noMixed positive_frame positive_eigenframe eigen_orth orderedWords_of_max
  OrderedWords candidate_value candidate_rank best_interior best_iff_nearest cand_mem interval_attains
  best_rounding_loss best_taylor_loss fiveQuotient fiveMassVector fiveMask fiveMask_symm fiveQuotient_symm fiveDensity
  extreme_roots quadratic_roots)
open IntervalSpreadNeg (SideForm side_of_spectrum Forbids exclude_groups group_rule plane_pd mixed_det_pattern)
open SP08Neg (boxMatrix box_hermitian box_mulVec defect)

/-! # The lower interval up to and including eleven twentieths -/

namespace IntervalSpread
open Matrix NLA.Statements.SP08
noncomputable section

theorem top_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a α : ℝ}
    (ha : EntryInterval a A) (ha0 : 0<a) {F : Fin n → ℝ} (ef : A *ᵥ F=α • F)
    (hf : ∀ i, 0 ≤ F i) (hF : normSq F=1) : 0<α ∧ α≤n := by
  classical
  obtain ⟨j,hj⟩ : ∃ i, 0<F i := by
    by_contra! h
    have he : F=0 := funext (fun i => le_antisymm (h i) (hf i))
    simp [he,normSq] at hF
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F ⟨j,Finset.mem_univ _⟩
  have fi := hj.trans_le (hi j (Finset.mem_univ j))
  have row : ∑ j, A i j*F j=α*F i := congrFun ef i
  constructor
  · apply pos_of_mul_pos_left (b := F i) _ fi.le
    rw [←row]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (ha0.le.trans (ha.2 i j).1) (hf j))
      ⟨i,Finset.mem_univ _,mul_pos (ha0.trans_le (ha.2 i i).1) fi⟩
  · apply (mul_le_mul_iff_of_pos_right fi).mp;rw [←row]
    calc
      _ ≤ ∑ _j : Fin n,F i := Finset.sum_le_sum (fun j _ =>
        (show A i j*F j≤F j by simpa using mul_le_mul_of_nonneg_right (ha.2 i j).2 (hf j)).trans (hi j (Finset.mem_univ j)))
      _ = _ := by simp [nsmul_eq_mul]

theorem face18 {p : ℕ} {a t : ℝ} (ha : 0<a) (hu : a≤11/20) (ht : 0<t)
    (tf : t≤49/80+13/50*a) (t7 : t≤7/10) (small : a≤1/8 → t≤2/5) (hp : 6≤p) :
    Forbids !![1,a,1;a,a,1;1,1,a] ![p,1,1] 1 ((1-a)*t) := by
  have pl : (6:ℝ)≤p := by exact_mod_cast hp
  refine face_seven ha.le (by linarith) ht.le (by omega) ?_ ?_
  · rcases le_total a (1/8) with h|h
    · nlinarith only [small h,pl,mul_pos ha ht]
    · nlinarith only [t7,pl,mul_le_mul_of_nonneg_right h ht.le]
  have D : 0≤144+169*a-233*t := by linarith
  rcases le_total a (1/8) with h|h
  · have sq := pow_le_pow_left₀ (by linarith : 0≤13*a+8) (show 13*a+8≤10 by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_right pl D,ha,small h,mul_le_mul_of_nonneg_left sq ht.le]
  · have aa := mul_le_mul_of_nonneg_left hu ha.le
    have aaa := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
    have tf' := mul_le_mul_of_nonneg_right tf (sq_nonneg (13*a+8))
    nlinarith only [mul_le_mul_of_nonneg_right pl D,tf',tf,h,aa,aaa]

set_option maxHeartbeats 3200000
theorem exact_lower_18 {a : ℝ} {n k : ℕ} (pub : PublishedInputs)
    (hl : 0<a) (hu : a≤11/20) (hn : 18≤n) (hk : IsBestSize n k a) : ExactAtSize n k a := by
  classical
  let f : ℝ := 49/80+(13/50)*a
  have f0 : 0<f := by dsimp [f]; linarith
  have f7 : f≤19/25 := by dsimp [f]; linarith

  have h1 : a<1 := by linarith
  have hn2 : 2 ≤ n := by omega
  have hmid : a≤43/50 := by linarith
  have pm : a≤(Real.sqrt 17-3)/2 := by
    have hh : (41:ℝ)/10 ≤ Real.sqrt 17 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  let M := 1/(3+a)
  have hm : (3+a)*M=1 := by dsimp [M]; field_simp
  have ml : 20/71 ≤ M := by
    dsimp [M]; apply (le_div_iff₀ (by linarith : 0<3+a)).mpr; linarith
  have mu : M≤1/3 := by dsimp [M]; apply (div_le_iff₀ (by linarith : 0<3+a)).mpr;linarith
  have hr := (best_iff_nearest (by linarith : -1<a) h1 hn2 hk.1).mp hk
  have rr : |(k:ℝ)-M*n|≤(1:ℝ)/2 := by convert hr using 1 <;> dsimp [M] <;> ring
  have fa : (2+a)*(3+a)≤16*f^2 := by dsimp [f]; nlinarith only [hl,sq_nonneg a]

  have cfg : ∃ η g r : ℝ, 0≤η ∧ η<2 ∧ 0≤g ∧ 0<r ∧ r≤1 ∧
      (1+a)*(2+a)≤η^2 ∧ 8*(1+a)≤η^2*(3+a) ∧ f^2≤(1-η^2/4)*g^2 ∧
      |(k:ℝ)-M*n|≤r/2 ∧ (n=18 → ((a≤3/10 ∧ ((a≤1/5 ∧ g≤69/50 ∧ r≤4*a) ∨
        (1/5≤a ∧ a≤13/50 ∧ g≤147/100) ∨ (13/50≤a ∧ g≤301/200))) ∨
        (3/10≤a ∧ r≤10/11))) ∧ (n≠18 → ((a≤3/10 ∧ g≤38/25 ∧ (20≤n → a≤1/5 → g≤69/50) ∧ r≤2/3+2*(n:ℝ)*a/9 ∧ (n=19 → r≤2/3)) ∨ 3/10≤a)) := by
    by_cases hn18 : n=18
    · subst n
      push_cast at rr
      have m0 : 0≤M := by linarith
      rcases le_total a (3/10) with ah|al
      · rcases le_total a (1/5) with h|h
        · have ml' : 5/16≤M := by nlinarith only [hm,mul_le_mul_of_nonneg_right h m0]
          have kp : 5<k := by exact_mod_cast (show (5:ℝ)<k by linarith [(abs_le.mp rr).1])
          have ku : k<7 := by exact_mod_cast (show (k:ℝ)<7 by linarith [(abs_le.mp rr).2])
          have ke : k=6 := by omega
          subst k
          refine ⟨87/50,69/50,4*a,by norm_num,by norm_num,by norm_num,by positivity,
            by linarith,?_,?_,?_,?_,fun _ => Or.inl ⟨ah,Or.inl ⟨h,le_rfl,le_rfl⟩⟩,
            fun e => (e rfl).elim⟩
          · nlinarith [mul_le_mul_of_nonneg_left h hl.le]
          · linarith
          · have ff : f≤1329/2000 := by dsimp [f];linarith
            nlinarith only [pow_le_pow_left₀ f0.le ff 2]
          · rw [abs_le];push_cast;constructor <;> nlinarith only [hm,mu,hl,mul_le_mul_of_nonneg_left mu hl.le]
        rcases le_total a (13/50) with h'|h'
        · refine ⟨177/100,147/100,1,by norm_num,by norm_num,by norm_num,by norm_num,
            le_rfl,?_,?_,?_,by push_cast;exact rr,fun _ => Or.inl ⟨ah,Or.inr (Or.inl ⟨h,h',le_rfl⟩)⟩,
            fun e => (e rfl).elim⟩
          · nlinarith [mul_le_mul_of_nonneg_left h' hl.le]
          · linarith
          · have ff : f≤6801/10000 := by dsimp [f];linarith
            nlinarith only [pow_le_pow_left₀ f0.le ff 2]
        · refine ⟨222/125,301/200,1,by norm_num,by norm_num,by norm_num,by norm_num,
            le_rfl,?_,?_,?_,by push_cast;exact rr,fun _ => Or.inl ⟨ah,Or.inr (Or.inr ⟨h',le_rfl⟩)⟩,
            fun e => (e rfl).elim⟩
          · nlinarith [mul_le_mul_of_nonneg_left ah hl.le]
          · linarith
          · have ff : f≤1381/2000 := by dsimp [f];linarith
            nlinarith only [pow_le_pow_left₀ f0.le ff 2]
      · have mu' : M≤10/33 := by nlinarith only [hm,mul_le_mul_of_nonneg_right al m0]
        have kp : 4<k := by exact_mod_cast (show (4:ℝ)<k by linarith [(abs_le.mp rr).1])
        have ku : k<6 := by exact_mod_cast (show (k:ℝ)<6 by linarith [(abs_le.mp rr).2])
        have ke : k=5 := by omega
        subst k
        refine ⟨1989/1000,73/10,10/11,by norm_num,by norm_num,by norm_num,by norm_num,
          by norm_num,?_,?_,?_,?_,fun _ => Or.inr ⟨al,le_rfl⟩,fun e => (e rfl).elim⟩
        · nlinarith [mul_le_mul_of_nonneg_left hu hl.le]
        · linarith
        · nlinarith only [pow_le_pow_left₀ f0.le f7 2]
        · rw [abs_le];push_cast;constructor <;> linarith
    rcases le_total a (3/10) with ah|al
    · by_cases eq : n=19
      · subst n
        have m1 : 10/33 ≤ M := by nlinarith only [hm,mul_le_mul_of_nonneg_right ah (by dsimp [M];positivity : 0≤M)]
        push_cast at rr
        have kp : 5<k := by exact_mod_cast (show (5:ℝ)<k by linarith [(abs_le.mp rr).1])
        have ku : k<7 := by exact_mod_cast (show (k:ℝ)<7 by linarith [(abs_le.mp rr).2])
        have ke : k=6 := by omega
        subst k
        refine ⟨89/50,38/25,2/3,by norm_num,by norm_num,by norm_num,by norm_num,
          by norm_num,?_,?_,?_,?_,(fun e => (hn18 e).elim),fun _ => Or.inl ⟨ah,le_rfl,?_,?_,fun _ => le_rfl⟩⟩
        · nlinarith [mul_le_mul_of_nonneg_left ah hl.le]
        · linarith
        · have ff : f≤1381/2000 := by dsimp [f];linarith
          nlinarith only [pow_le_pow_left₀ f0.le ff 2]
        · rw [abs_le];push_cast;constructor <;> linarith
        · intro h;omega
        · push_cast;linarith
      let r := min 1 (2/3+2*(n:ℝ)*a/9)
      have r0 : 0<r := lt_min (by norm_num) (by positivity)
      have r1 : r≤1 := min_le_left _ _
      have rk := round21 hl hm rr
      have rs : r≤2/3+2*(n:ℝ)*a/9 := min_le_right _ _
      rcases le_or_gt a (1/5) with hi|hi
      · refine ⟨87/50,69/50,r,by norm_num,by norm_num,by norm_num,r0,r1,?_,?_,?_,rk,
          (fun e => (hn18 e).elim),fun _ => Or.inl ⟨ah,by norm_num,fun _ _ => le_rfl,rs,fun h => (eq h).elim⟩⟩
        · nlinarith [mul_le_mul_of_nonneg_left hi hl.le]
        · linarith
        · have ff : f≤1329/2000 := by dsimp [f];linarith
          nlinarith only [pow_le_pow_left₀ f0.le ff 2]
      refine ⟨89/50,38/25,r,by norm_num,by norm_num,by norm_num,r0,r1,?_,?_,?_,rk,
        (fun e => (hn18 e).elim),fun _ => Or.inl ⟨ah,le_rfl,fun _ h => (hi.not_ge h).elim,rs,fun h => (eq h).elim⟩⟩
      · nlinarith [mul_le_mul_of_nonneg_left ah hl.le]
      · linarith
      · have ff : f≤1381/2000 := by dsimp [f];linarith
        nlinarith only [pow_le_pow_left₀ f0.le ff 2]
    · refine ⟨1989/1000,73/10,1,by norm_num,by norm_num,by norm_num,by norm_num,
        le_rfl,?_,?_,?_,rr,(fun e => (hn18 e).elim),fun _ => Or.inr al⟩
      · nlinarith [mul_le_mul_of_nonneg_left hu hl.le]
      · linarith
      · nlinarith only [pow_le_pow_left₀ f0.le f7 2]
  obtain ⟨η,g,r,e0,e2,g0,r0,r1,l1,l2,gs,rk,par18,par⟩ := cfg
  apply exact_of_single (by linarith) h1 hn2 hk
  intro A hA hmax
  obtain ⟨gap,ep,pos,_,tr,bound⟩ := sized_budget hl hmid pm (by omega) pub hk hm
    e0 e2 f0 g0 r0 r1 l1 l2 fa gs rk hA hmax
  have t0 := mul_pos f0 r0
  have tf : f*r≤f := by nlinarith only [mul_le_mul_of_nonneg_left r1 f0.le]
  have t7 := tf.trans f7
  obtain ⟨F,G,ef,eg,hF,nF,nG,one,low⟩ := positive_eigenframe hn2 hl h1 hA hmax
  have orth := eigen_orth hA.1 ef eg gap
  let P := Finset.univ.filter (fun i => A i i=1)
  have mem (i) : i∈P ↔ A i i=1 := by simp [P]
  have outside (i) (hi : i∉P) := (ep i i).resolve_right (fun h => hi ((mem i).2 h))
  have large (i) (hi : i∈P) : |G i|<F i := by
    nlinarith only [sq_abs (G i),(one i i).1 ((mem i).1 hi),hF i,abs_nonneg (G i)]
  have clique (i) (hi : i∈P) (j) (hj : j∈P) : A i j=1 := by
    have L := mul_lt_mul'' (large i hi) (large j hj) (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at L; apply (one i j).2; linarith only [L,le_abs_self (G i*G j)]
  rw [mul_assoc (1-a) r] at tr
  have ce := abs_le.mp (diag_count_error h1 ep tr P mem)

  have hc : -(f*r*Real.sqrt n+3*g) ≤ (P.card:ℝ)-(1-M)*n := by
    nlinarith only [ce.1,mul_le_mul_of_nonneg_right r1 g0]
  have big (i) (hi : i∉P) : F i < |G i| := by
    have H := (low i i).mp (outside i hi)
    nlinarith only [H,sq_abs (G i),abs_nonneg (G i),hF i]
  have link (u) (hu : u∉P) (v) (hv : v∉P) (h : 0<G u ↔ 0<G v) : A u v=a := by
    have H := mul_lt_mul'' (big u hu) (big v hv) (hF u) (hF v)
    apply (low u v).mpr
    by_cases hp : 0<G u
    · rw [abs_of_pos hp,abs_of_pos (h.mp hp)] at H; linarith
    · rw [abs_of_nonpos (le_of_not_gt hp),abs_of_nonpos (le_of_not_gt (mt h.mpr hp)),neg_mul_neg] at H
      linarith
  have card_large (al : 3/10≤a) (er : r/n≤1/19) : (n=18 → 6≤P.card) ∧ (19≤n → 7≤P.card) := by
    let S := Finset.univ \ P
    let T := S.filter fun i => 0<G i
    have out (i) (hi : i∈S) := (Finset.mem_sdiff.mp hi).2
    have ft : 13/20≤1-a → f≤71/100 := by dsimp [f];intro;linarith
    have fs : 11/20≤1-a → f≤73/100 := by dsimp [f];intro;linarith
    have q := bound er al hu f7 fs ft T (by
      intro i hi j hj
      obtain ⟨ii,gi⟩ := Finset.mem_filter.mp hi
      obtain ⟨jj,gj⟩ := Finset.mem_filter.mp hj
      exact link i (out _ ii) j (out _ jj) (iff_of_true gi gj))
    have neg (i) (hi : i∈S\T) : ¬0<G i := fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
    have u := bound er al hu f7 fs ft (S\T) (by
      intro i hi j hj
      exact link i (out _ (Finset.mem_sdiff.mp hi).1) j (out _ (Finset.mem_sdiff.mp hj).1)
        (iff_of_false (neg i hi) (neg j hj)))
    have e := Finset.card_sdiff_add_card_eq_card (show T⊆S from Finset.filter_subset _ _)
    have e' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    change S.card+P.card=_ at e'
    rw [Finset.card_univ,Fintype.card_fin] at e'
    have eq : ((S\T).card:ℝ)+T.card+P.card=n := by exact_mod_cast (show (S\T).card+T.card+P.card=n by omega)
    by_cases hn' : n≤19
    · have ne : (n:ℝ)≤19 := by exact_mod_cast hn'
      have qt : T.card<7 := by exact_mod_cast (show (T.card:ℝ)<7 by linarith)
      have qu : (S\T).card<7 := by exact_mod_cast (show ((S\T).card:ℝ)<7 by linarith)
      omega
    have ne : (20:ℝ)≤n := by exact_mod_cast (by omega : 20≤n)
    have hh : 7≤P.card := by exact_mod_cast (show (6:ℝ)<P.card by linarith only [q,u,eq,ne])
    omega
  have cond (ne18 : n≠18) : (a≤3/10 ∧ f*r≤(49/80+13/50*a)*(2/3+2*(n:ℝ)*a/9) ∧
      2*(n:ℝ)/3-f*r*Real.sqrt n-24/5 ≤ P.card ∧ 7≤P.card) ∨ (3/10≤a ∧ 7≤P.card) := by
    rcases par ne18 with ⟨al,g8,g7,rr',r19⟩|al
    · refine Or.inl ⟨al,mul_le_mul_of_nonneg_left rr' f0.le,?_,?_⟩
      nlinarith only [hc,g8,mul_le_mul_of_nonneg_right mu (Nat.cast_nonneg (α:=ℝ) n)]
      have sq : Real.sqrt n ≤ ((n:ℝ)+25)/10 := by
        nlinarith only [sq_nonneg (Real.sqrt (n:ℝ)-5),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
      have nn := Nat.cast_nonneg (α:=ℝ) n
      have pe : (6:ℝ)<P.card := by
        by_cases eq : n=19
        · have rr2 := r19 eq
          have u : f*r≤1381/2000*(2/3) := mul_le_mul (by dsimp [f];linarith) rr2 r0.le (by norm_num)
          have ne : (n:ℝ)=19 := by exact_mod_cast eq
          nlinarith only [ne,ce.1,mul_le_mul_of_nonneg_right mu nn,
            mul_le_mul u sq (Real.sqrt_nonneg _) (by norm_num),mul_le_mul g8 rr2 r0.le (by norm_num)]
        have n20 : 20≤n := by omega
        have N : (20:ℝ)≤n := by exact_mod_cast n20
        rcases le_total a (1/5) with hi|hi
        · have ff : f*r≤1329/2000 := by dsimp [f] at *; linarith
          nlinarith only [N,hc,g7 n20 hi,mul_le_mul_of_nonneg_right mu nn,
            mul_le_mul ff sq (Real.sqrt_nonneg _) (by norm_num)]
        · have ff : f*r≤1381/2000 := by dsimp [f] at *; linarith
          have Ml : M≤5/16 := by
            dsimp [M]; apply (div_le_iff₀ (by linarith : 0<3+a)).mpr;linarith
          nlinarith only [N,hc,g8,mul_le_mul_of_nonneg_right Ml nn,
            mul_le_mul ff sq (Real.sqrt_nonneg _) (by norm_num)]
      exact_mod_cast pe
    have h19 : 19≤n := by omega
    have er := (div_le_div_of_nonneg_right r1 (Nat.cast_nonneg (α:=ℝ) n)).trans
      (one_div_le_one_div_of_le (by norm_num) (show (19:ℝ)≤n by exact_mod_cast h19))
    exact Or.inr ⟨al,(card_large al er).2 h19⟩
  have parts : (7≤P.card ∨ (6≤P.card ∧ f*r≤7/10)) ∧
      Forbids !![1,a,1;a,a,1;1,1,a] ![P.card,1,1] 1 ((1-a)*(f*r)) := by
    by_cases eq : n=18
    · have ne : (n:ℝ)=18 := by exact_mod_cast eq
      have sq : Real.sqrt n ≤ 17/4 := by
        nlinarith only [ne,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
      have aux (m u v : ℝ) (hm' : M≤ m) (hg : g≤u) (hf : f*r≤v) (v0 : 0≤v)
          (test : 5 < (1-m)*18-v*(17/4)-3*u) : 6≤P.card := by
        rw [ne] at hc sq
        exact_mod_cast (show (5:ℝ)<P.card by
          nlinarith only [hc,hm',hg,test,mul_le_mul hf sq (Real.sqrt_nonneg _) v0])
      have h : 6≤P.card ∧ f*r≤7/10 ∧ (a≤1/8 → f*r≤2/5) := by
        rcases par18 eq with ⟨ah,h⟩|⟨al,h⟩
        · refine ⟨?_,by dsimp [f] at tf ⊢;linarith,?_⟩
          · rcases h with ⟨al,g7,_⟩|⟨al,au,g7⟩|⟨al,g7⟩
            · exact aux _ _ (1329/2000) mu g7 (by dsimp [f] at tf ⊢;linarith) (by norm_num) (by norm_num)
            · have mm : M≤5/16 := by nlinarith only [hm,mul_le_mul_of_nonneg_right al (show 0≤M by linarith)]
              exact aux _ _ (6801/10000) mm g7 (by dsimp [f] at tf ⊢;linarith) (by norm_num) (by norm_num)
            · have mm : M≤50/163 := by nlinarith only [hm,mul_le_mul_of_nonneg_right al (show 0≤M by linarith)]
              exact aux _ _ (1381/2000) mm g7 (by dsimp [f] at tf ⊢;linarith) (by norm_num) (by norm_num)
          · intro a8
            rcases h with ⟨_,_,r4⟩|⟨al,_⟩|⟨al,_⟩
            · nlinarith only [mul_le_mul f7 (show r≤1/2 by linarith) r0.le (by norm_num)]
            · linarith
            · linarith
        · have er : r/n≤1/19 := by rw [ne];linarith
          exact ⟨(card_large al er).1 eq,by nlinarith only [mul_le_mul f7 h r0.le (by norm_num)],by intro;linarith⟩
      exact ⟨Or.inr ⟨h.1,h.2.1⟩,face18 hl hu t0 tf h.2.1 h.2.2 h.1⟩
    have h := anchors21 hl hu (by omega) t0 tf (cond eq)
    exact ⟨Or.inl h.1,h.2⟩
  obtain ⟨p10,face⟩ := parts
  have p6 : 6≤P.card := p10.elim (fun h => by omega) And.left
  let B := P.filter fun i => ∀ j,A i j=1
  have bfull (i) (hi : i∈B) : ∀ j, A i j=1 := (Finset.mem_filter.mp hi).2

  have sparse (k) (hk' : k∉P) : (P.filter fun j => A j k=a).card ≤ 1 :=
    sparse_seven hA.1 hl.le h1 t0 (by linarith only [t7]) ep P p10 pos clique k hk' (outside k hk')
      (not_all_low hA ep hF orth one low P large clique outside le_rfl (by omega)
        pos (mul_pos (sub_pos.mpr h1) t0) face k hk')
  have bc0 := many_full_rows h1 ep hF one low P clique sparse
  change P.card≤B.card+2 at bc0
  have same : ∀ u, ∀ v∉P, ∀ w∉P, A u v=a → A u w=a → A v w=a := by
    intro u v hv w hw huv huw
    have sv := (mul_nonneg (hF u) (hF v)).trans_lt (sub_neg.mp ((low u v).mp huv))
    have sw := (mul_nonneg (hF u) (hF w)).trans_lt (sub_neg.mp ((low u w).mp huw))
    have H := mul_lt_mul'' (big v hv) (big w hw) (hF v) (hF w)
    apply (low v w).mpr
    rcases mul_pos_iff.mp sv with ⟨h,hv'⟩|⟨h,hv'⟩
    · have hw' := pos_of_mul_pos_right sw h.le
      rw [abs_of_pos hv',abs_of_pos hw'] at H; linarith
    · have hw' := neg_of_mul_pos_right sw h.le
      rw [abs_of_neg hv',abs_of_neg hw',neg_mul_neg] at H; linarith

  have two : ∀ u∉P, ∀ v∉P, ∀ w∉P, A u v=a ∨ A u w=a ∨ A v w=a := by
    intro u hu v hv w hw
    by_cases uv : 0<G u ↔ 0<G v
    · exact Or.inl (link u hu v hv uv)
    by_cases uw : 0<G u ↔ 0<G w
    · exact Or.inr (Or.inl (link u hu w hw uw))
    exact Or.inr (Or.inr (link v hv w hw (by clear * - uv uw; tauto)))
  obtain ⟨kp,kn⟩ := best_interior (by linarith : -1<a) h1 hn2 hk
  have comp := hmax _ (cand_mem h1.le n k)
  rw [candidate_value h1 kp kn] at comp
  have b := sub_pos.mpr h1
  obtain ⟨ha0,han⟩ := top_bounds hA hl ef hF nF
  let β := -sInf (spectrum ℝ A)
  have eb : A *ᵥ G=(-β) • G := by simpa [β] using eg
  have hs : 2*(n:ℝ)*(n*(1+(1-a)/8+3*(1-a)^2/128)-(sSup (spectrum ℝ A)+β))≤1-a := by
    have H := best_taylor_loss hn2 b (by linarith) (show IsBestSize n k (1-(1-a)) by simpa using hk)
    rw [sub_sub_cancel] at H
    unfold spread at comp
    dsimp [β]
    nlinarith only [H,mul_le_mul_of_nonneg_left comp (Nat.cast_nonneg (α:=ℝ) n)]
  have sy (u v) : v∈lows A a u ↔ u∈lows A a v := by
    rw [mem_lows,mem_lows,show A v u=A u v from congrFun (congrFun hA.1 u) v]
  apply single_of_noMixed hl h1 hn2 hk hA hmax
  intro i j hii hij
  have sf : 0 < ∑ j,F j := Finset.sum_pos' (fun j _ => hF j)
    ⟨i,Finset.mem_univ _,(abs_nonneg _).trans_lt (large i ((mem i).mpr hii))⟩
  have tiny (C : Finset (Fin n)) (hc : ∀ u∈C, ∀ v∈C, A u v=a) (u v) (hu : A u u=1)
      (hv : v∈C) (uv : A u v=a) : C.card≤2 := by
    rcases p10 with h|⟨h,h7⟩
    · exact two_clique hA hl.le h1 ep (side_increase pos (mul_le_mul_of_nonneg_left t7 b.le))
        B C bfull (by omega) hc u v hu hv uv
    · exact two_clique_four hA hl.le h1 ep (side_increase pos (mul_le_mul_of_nonneg_left h7 b.le))
        B C bfull (by omega) hc u v hu hv uv
  have ji : j∈lows A a i := mem_lows.mpr hij
  have noP (u) (h : u∈lows A a i) : u∉P := fun h' =>
    h1.ne ((mem_lows.mp h).symm.trans (clique i ((mem i).mpr hii) u h'))
  have loop (v) (h : 3≤(lows A a v).card) : v∈lows A a v := by
    apply mem_lows.mpr
    apply (ep v v).resolve_right
    intro hv
    have out (u) (e : u∈lows A a v) : u∉P := fun h' =>
      h1.ne ((mem_lows.mp e).symm.trans (clique v ((mem v).mpr hv) u h'))
    obtain ⟨k',hk'⟩ := Finset.card_pos.mp (by omega : 0<(lows A a v).card)
    have z := tiny (lows A a v)
      (fun u e w e' => same v u (out u e) w (out w e') (mem_lows.mp e) (mem_lows.mp e'))
      v k' hv hk' (mem_lows.mp hk')
    omega
  have cl (u v w) (v1 : v∈lows A a u) (w1 : w∈lows A a u)
      (v2 : v∈lows A a v) (w2 : w∈lows A a w) : w∈lows A a v := by
    exact mem_lows.mpr (same u v (fun e => h1.ne ((mem_lows.mp v2).symm.trans ((mem v).mp e)))
      w (fun e => h1.ne ((mem_lows.mp w2).symm.trans ((mem w).mp e))) (mem_lows.mp v1) (mem_lows.mp w1))
  have gain (e : n=18) : 18+(1-a)*(227/100+2*(1-a)/5)≤ sSup (spectrum ℝ A)+β := by
    have h := (Residual.gain18 (by linarith : 9/20≤1-a) (by linarith) 0).1
    rw [sub_sub_cancel,←e] at h
    have le := h.trans ((Real.sqrt_le_sqrt (hk.2 5 (by omega))).trans comp)
    simpa only [spread,β,sub_eq_add_neg] using le
  have sr (v) (hv : A v v=a) : ((lows A a v).filter fun j => A j j=1).card ≤ 1 := by
    apply le_trans _ (sparse v (fun h => h1.ne (hv.symm.trans ((mem v).mp h))))
    apply Finset.card_le_card
    intro u hu'
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hu'
    exact Finset.mem_filter.mpr ⟨(mem u).mpr e,mem_lows.mp ((sy v u).mp h)⟩
  have high := Residual.degree_gt_three hn i j
    (fun e => h1.ne ((mem_lows.mp e).symm.trans hii)) ji (mem_lows.mpr (outside _ (noP j ji))) loop cl (by linarith : 9/20≤1-a) (by linarith)
    sy hF sf (by simpa only [normSq_eq] using nG : ∑ i,(G i)^2=1)
    ha0 han (low_equation ep ef) (low_equation ep eb) hs gain
  obtain ⟨Q,hq,pure,small,nonempty⟩ := class_three hA hl.le h1 ep
    P tiny
    mem clique sparse same two high i j hii hij
  have ng : G≠0 := by intro he; simp [he,normSq] at nG
  have loses := isolated_three hA.1 ep hl h1 (by linarith) hn ef eb hF sf ng ha0 han
    hs gain Q hq pure small sr nonempty
  have sub : Q.card≤n := by simpa using Finset.card_le_univ Q
  have strict := loses.trans_le (hk.2 _ sub)
  have upper := pow_le_pow_left₀ (Real.sqrt_nonneg _) comp 2
  rw [Real.sq_sqrt ((sq_nonneg _).trans strict.le)] at upper
  exact strict.not_ge (by simpa [β,spread,sub_eq_add_neg] using upper)

end
end IntervalSpread
