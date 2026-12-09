import Mccfr.Example.Leduc.Recall
import Mccfr.Extensive.Weighted.Nash
namespace Example.Leduc

/-- Leduc hold'em is played heads-up. -/
theorem
  headsUp
  :
    HeadsUp (Fin 2)
  :=
    Fintype.card_fin 2

/-- Every infoset has two actions. -/
theorem
  card_menu
    (spot : Spot)
  :
    Fintype.card (Menu spot) = 2
  :=
    (Fintype.card_congr (actions spot)).symm.trans Fintype.card_bool

/-- Leduc hold'em has 120 infosets: in the first round four betting spots for each of three ranks, and in the second
four for each rank, each of three ways the first round closed, and each board rank. -/
theorem
  card_spot
  :
    Fintype.card Spot = 120
  :=
    (Fintype.card_congr Spot.equiv).trans rfl

/-- The players' regret bounds in Leduc hold'em: `2 * 7 * √(2 epochs)` at each of 120 infosets. -/
theorem
  sum_blackwell
    (epochs : ℕ)
  :
    ∑ player, Extensive.blackwell Spot 7 epochs player = 1680 * √(2 * epochs)
  :=
    by
    simp only [
      Extensive.blackwell,
      Extensive.myturn,
      Regret.blackwell,
      card_menu,
      Finset.sum_fiberwise
    ]
    simp [card_spot]
    ring

/-- Vanilla CFR's average strategy in Leduc hold'em is Nash up to `1680 √(2 epochs) / epochs`:
`Extensive.isNash_average` with the game's own numbers. -/
theorem
  isNash_average
    (epochs : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (1680 * √(2 * epochs) / epochs) (extensive.solve epochs).average
  :=
    by
    rw [← sum_blackwell]
    exact extensive.isNash_average headsUp zerosum bounded epochs

end Example.Leduc
