import MF15Proof.Chain

/-! Apply the six cases and integrate to obtain the sharp threshold. -/

namespace NLA.Statements.MF15
open Finset

/-- After small shifts and returns from level two have been excluded,
the first selected return gives a contradiction. -/
theorem noRemaining (W : Eight) (z y : Fin 6)
    (hz : ∀ i, W.l i ≤ W.l z) (hy : y ∈ univ.erase z)
    (hym : ∀ i ∈ univ.erase z, W.l i ≤ W.l y)
    (hs' : 6/100*(∑ i ∈ (univ.erase z).erase y,W.l i) < W.s)
    (two : ∀ q, 2 < q → q ≤ 8 → W.v 2 ∉ W.N q) : False := by
  let R := ∑ i ∈ (univ.erase z).erase y, W.l i
  have hR : R = ∑ i ∈ (univ.erase z).erase y, W.l i := rfl
  have hs : 0.06*R ≤ W.s := by unfold R; linarith only [hs']
  obtain ⟨p,j,P⟩ := W.firstPair8 two
  have cases := P.classify hz hy hym hR hs two
  -- This already covers both returns from 3, including unselected dips.
  have three (k) (hk : 3 < k) (hu : k ≤ 8) := W.unchosenThird8 hz hy hym hR hs two hk hu
  have retire (h4 : (W.suffix 4).card=4) (k) (hk : 4 < k) (hu : k ≤ 8) :=
    W.unchosenFourth8 hz hy hym hR hs two three h4 hk hu
  have hp : p ≠ 3 := by
    rintro rfl
    exact three j P.lt P.hi (P.eq ▸ W.v_in j P.hi)
  rcases cases with ⟨h,_⟩|⟨h,_⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  · exact hp h
  · exact hp h
  · have hi : W.v 4 ∈ W.suffix 5 := mem_image.mpr ⟨j,mem_Icc.mpr ⟨P.lt,P.hi⟩,P.eq⟩
    have he : W.suffix 4 = W.suffix 5 := by
      unfold Eight.suffix at hi ⊢
      rw [← Ioc_insert_left (by decide : 4 ≤ 8),image_insert,show Ioc 4 8 = Icc 5 8 by decide,
        insert_eq_of_mem hi]
    have D : W.CommonPlace8 4 j z y R :=
      ⟨P,.inl rfl,he ▸ hb,hz,hy,hym,hR,hs,two,three,by intro h; omega⟩
    obtain ⟨x,t,w,k,l,H⟩ := D.lastPlace
    exact H.close
  · exact Eight.ShortPlace8.close (W:=W) ⟨by unfold Eight.SatPlace8;rw [hb],two,three⟩
  · have D : W.CommonPlace8 5 j z y R :=
      ⟨P,.inr rfl,hb,hz,hy,hym,hR,hs,two,three,
        fun _ => retire (by rw [P.cardStep (by decide : 2 ≤ 4) (by decide),hb])⟩
    exact D.noFive
  · have h4 : (W.suffix 4).card=4 := by
      rw [P.cardStep (by decide : 2 ≤ 4) (by decide),P.cardStep (by decide : 2 ≤ 5) (by decide),hb]
    exact Eight.TailSix8.close (W:=W) (j:=j) ⟨P,two,three,retire h4⟩ hz hy hym hR

/-- The threshold 8 is admissible in order six: every real 6×6 generalized doubly nonnegative matrix has entrywise
nonnegative conventional powers for all real exponents greater than 8. -/
theorem solved8 : CE6UpperFrom 8000 :=
  eight_from_remaining noRemaining

end NLA.Statements.MF15
