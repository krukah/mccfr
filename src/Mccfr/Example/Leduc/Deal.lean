import Mccfr.Example.Leduc
import Mccfr.Simplex
namespace Example.Leduc

/-- Chance deals the first hole card, each of the six equally likely. -/
noncomputable def
  first
  :
    Simplex Edge
  :=
    Simplex.mk
      (Sum.elim (fun _ => 6⁻¹) (fun _ => 0))
      (Sum.forall.mpr ⟨fun _ => by simp, fun _ => le_rfl⟩)
      (by simp [Fintype.sum_sum_type])

/-- Chance deals one of the cards other than `mine` and `hers`, each equally likely: the second hole card when `hers`
is `mine`, the board when they are the two hole cards. -/
noncomputable def
  deal
    (mine : Card)
    (hers : Card)
  :
    Simplex Edge
  :=
    Simplex.mk
      (Sum.elim
        (fun card =>
          if card ≠ mine ∧ card ≠ hers
          then ((Finset.univ.filter fun left : Card => left ≠ mine ∧ left ≠ hers).card : ℝ)⁻¹
          else 0)
        (fun _ => 0))
      (Sum.forall.mpr ⟨fun _ => ite_nonneg (by positivity) le_rfl, fun _ => le_rfl⟩)
      (by
        have left :
            ∀ mine hers : Card, (Finset.univ.filter fun left : Card => left ≠ mine ∧ left ≠ hers).card ≠ 0 :=
          by decide
        simp [
          Fintype.sum_sum_type,
          Finset.sum_ite,
          left mine hers
        ])

end Example.Leduc
