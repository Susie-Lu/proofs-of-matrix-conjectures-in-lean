import PF01Proof.SmallFit
import PF01Proof.Site
namespace NLA.Statements.PF01.Eight
open Nine Matrix Module Finset
noncomputable section
variable {a b : Family} {X Y : Fin 8 → Mat} {Z W S T : Mat} {f g : Cut → ℝ}
    {p : Fin 8 → V2}

/-- The fixed sum belongs to the factor span, has zero centered coordinates and differs from every sum
by an axis multiple. -/
lemma fixed_data (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g) (twoForms : Bi p)
    (rowFixed : FixedSum p a S) :
    S ∈ space a ∧ testMap Y S = 0 ∧
      ∀ s : Cut, s.card = 4 → ∃ m : ℝ, a s + a sᶜ = S + m • Z := by
  obtain ⟨t,ht⟩ := twoForms.exists_good
  have e : S = (∑ i, X i) + offset f t • Z := (rowFixed t ht).symm.trans (rowAxis.sums ht.1)
  refine ⟨?_,?_,fun s hs => ⟨offset f s - offset f t,?_⟩⟩
  · rw [e]
    exact (space a).add_mem rowAxis.total_mem ((space a).smul_mem _ rowAxis.ext.1)
  · rw [e,map_add,map_smul,colAxis.on_total rowAxis,colAxis.on_extra rowAxis.ext,smul_zero,add_zero]
  rw [rowAxis.sums hs,e,sub_smul]
  abel

/-- The subspace of exceptional cuts is too small to allow two fixed sums off the common zero set. -/
theorem fixed_impossible (pairing : Pair a b) (rowAxis : Axis a b X Z f) (colAxis : Axis b a Y W g)
    (zUnit : IsUnit Z) (wUnit : IsUnit W) {r : ℝ} (dr : finrank ℝ (Intertwine.eig (Z*W) r) = 3)
    (twoForms : Bi p) (rowFixed : FixedSum p a S) (colFixed : FixedSum p b T) : False := by
  obtain ⟨sm,sz,sa⟩ := fixed_data rowAxis colAxis twoForms rowFixed
  obtain ⟨tm,tz,sb⟩ := fixed_data colAxis rowAxis twoForms colFixed
  have ps := pairing.bi_pd twoForms rowFixed
  have pt := pairing.flip.bi_pd twoForms colFixed
  obtain ⟨c,cn,st,ts⟩ := transport_scalar pairing twoForms rowFixed colFixed
  obtain ⟨U,du,su,hu⟩ := fit_bound pairing rowAxis colAxis zUnit wUnit ps pt sm tm st ts cn dr
  -- All exceptional cut vectors lie in D. Passing to the quotient leaves three dimensions.
  let D := U.map (testMap Y)
  have wide := wide_center D (small_image U du su ps.isUnit.ne_zero sz)
  have aux (s : Cut) (hs : Good (fun i => D.mkQ (center i)) s) :
      a s + a sᶜ = S ∧ b s + b sᶜ = T := by
    obtain ⟨m,am⟩ := sa s hs.1
    obtain ⟨k,bk⟩ := sb s hs.1
    by_cases ne : m = 0 ∧ k = 0
    · simp [am,bk,ne.1,ne.2]
    obtain ⟨x,y,e⟩ := adjusted_pair pairing rowAxis colAxis twoForms rowFixed colFixed s hs.1
    have fits' := exceptional_fit pairing rowAxis colAxis zUnit wUnit ps pt st sm tm sz tz hs.1 am bk ne e
    have mem := hu _ ((space a).sub_mem (member a s hs.1) ((space a).smul_mem x rowAxis.ext.1)) _
      ((space b).sub_mem (member b sᶜ (card_compl8 hs.1)) ((space b).smul_mem y colAxis.ext.1)) e fits'
    exfalso
    apply hs.2
    rw [← map_sum]
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    exact ⟨_,mem,by rw [map_sub,map_smul,colAxis.on_factor hs.1,colAxis.on_extra rowAxis.ext,smul_zero,sub_zero]⟩
  exact pairing.no_fixed wide (S := S) (T := T) (fun s hs => (aux s hs).1) (fun s hs => (aux s hs).2)

/-- The triple eigenspace case is impossible. -/
theorem exclude_triple : ExcludeTriple := by
  intro a b X Y Z W f g h u v ha hb uz uw c hc
  obtain ⟨p,hp,S,T,hs,ht⟩ := fixed_site h u v ha hb uz uw hc
  exact fixed_impossible h u v uz uw hc hp hs ht

/-- No intersection matrix of order at least eight has a real PSD factorization of size four. -/
theorem fiveFrom_eight : FiveFrom 8 := fiveFrom_eight_iff_triple.mpr exclude_triple

end
end NLA.Statements.PF01.Eight
