import Mccfr.Example.Kuhn.Game
import Mccfr.Simplex.Density
import Mccfr.Strategy.Splice
namespace Example.Kuhn

/-- The probability that `strategy` bets at `spot`; it passes with the rest. -/
def
  chance
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    ℝ
  :=
    (strategy spot).density (bet spot)

theorem
  chance_nonneg
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    0 ≤ chance strategy spot
  :=
    (strategy spot).density_nonneg (bet spot)

theorem
  chance_le_one
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    chance strategy spot ≤ 1
  :=
    (strategy spot).density_le_one (bet spot)

/-- A policy passes whenever it does not bet. -/
theorem
  density_pass
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    (strategy spot).density (pass spot) = 1 - chance strategy spot
  :=
    by
    have total := (strategy spot).sum_density
    rw [sum_menu] at total
    rw [chance]
    linarith

/-- A deviation bets as the comparator does at the deviating player's infosets, and as the strategy does elsewhere. -/
theorem
  chance_splice
    (comparator : Strategy Spot)
    (strategy   : Strategy Spot)
    (player     : Fin 2)
    (spot       : Spot)
  :
    chance (comparator.splice strategy player) spot =
    if spot.player = player
    then chance comparator spot
    else chance strategy   spot
  :=
    by
    simp only [
      chance,
      Strategy.splice,
      player_spot
    ]
    split_ifs
    · rfl
    · rfl

/-- One deal's value to player 0, in the four betting probabilities it meets. -/
theorem
  value_hand
    (strategy : Strategy Spot)
    (mine     : Fin 3)
    (hers     : Fin 3)
  :
    (hand mine hers).value strategy 0 =
    (1 - chance strategy ⟨0, mine, false⟩) * (
      (1 - chance strategy ⟨1, hers, false⟩) * (if hers < mine then 1 else -1) +
           chance strategy ⟨1, hers, false⟩  * (
        (1 - chance strategy ⟨0, mine, true⟩) * -1 +
             chance strategy ⟨0, mine, true⟩  * (if hers < mine then 2 else -2))) +
         chance strategy ⟨0, mine, false⟩  * (
      (1 - chance strategy ⟨1, hers, true⟩) * 1 +
           chance strategy ⟨1, hers, true⟩  * (if hers < mine then 2 else -2))
  :=
    by
    simp only [
      hand,
      showdown,
      value_branch,
      density_pass,
      Game.value,
      Normal.Reward.paid,
      ↓reduceIte,
      chance
    ]

end Example.Kuhn
