import Mccfr.Example.Kuhn.Recall
import Mccfr.Extensive.Accumulates.Nash
namespace Example.Kuhn

/-- Every infoset has two actions. -/
theorem
  card_menu
    (spot : Spot)
  :
    Fintype.card (Menu spot) = 2
  :=
    (Fintype.card_congr (actions spot)).symm.trans Fintype.card_bool

/-- Kuhn poker has twelve infosets. -/
theorem
  card_spot
  :
    Fintype.card Spot = 12
  :=
    (Fintype.card_congr Spot.equiv).trans rfl

/-- The players' regret bounds in Kuhn poker: `2 * 2 * √(2 epochs)` at each of twelve infosets. -/
theorem
  sum_blackwell
    (epochs : ℕ)
  :
    ∑ player, Extensive.blackwell Spot 2 epochs player = 48 * √(2 * epochs)
  :=
    by
    simp only [
      Extensive.blackwell,
      Extensive.infosetsOf,
      Regret.blackwell,
      card_menu,
      Finset.sum_fiberwise
    ]
    simp [card_spot]
    ring

/-- Vanilla CFR's average strategy in Kuhn poker is Nash up to `48 √(2 epochs) / epochs`:
`Extensive.isNash_averageStrategy` with the game's own numbers. -/
theorem
  isNash_averageStrategy
    (epochs : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (48 * √(2 * epochs) / epochs) (extensive.cfrVanilla epochs).averageStrategy
  :=
    by
    rw [← sum_blackwell]
    exact extensive.isNash_averageStrategy (Fintype.card_fin 2) zerosum bounded epochs

end Example.Kuhn
