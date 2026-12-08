import Mccfr.Example.Kuhn.Game
import Mccfr.Simplex.Density
import Mccfr.Strategy.Splice
namespace Example.Kuhn

/-- The probability that `strategy` bets at `spot`; it passes with the rest. -/
def
  betting
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    ℝ
  :=
    (strategy spot).density (bet spot)

theorem
  betting_nonneg
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    0 ≤ betting strategy spot
  :=
    (strategy spot).density_nonneg (bet spot)

theorem
  betting_le_one
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    betting strategy spot ≤ 1
  :=
    (strategy spot).density_le_one (bet spot)

/-- A policy passes whenever it does not bet. -/
theorem
  density_pass
    (strategy : Strategy Spot)
    (spot     : Spot)
  :
    (strategy spot).density (pass spot) = 1 - betting strategy spot
  :=
    by
    have total := (strategy spot).sum_density
    rw [sum_menu] at total
    rw [betting]
    linarith

/-- A deviation bets as the comparator does at the deviating player's infosets, and as the strategy does elsewhere. -/
theorem
  betting_splice
    (comparator : Strategy Spot)
    (strategy   : Strategy Spot)
    (player     : Fin 2)
    (spot       : Spot)
  :
    betting (comparator.splice strategy player) spot =
    if spot.player = player
    then betting comparator spot
    else betting strategy   spot
  :=
    apply_ite (fun policy : Simplex (Menu spot) => policy.density (bet spot)) _ _ _

/-- One deal's value to player 0, in the four betting probabilities it meets. -/
theorem
  value_hand
    (strategy : Strategy Spot)
    (mine     : Fin 3)
    (hers     : Fin 3)
  :
    (hand mine hers).value strategy 0 =
    (1 - betting strategy ⟨0, mine, false⟩) * (
      (1 - betting strategy ⟨1, hers, false⟩) * (if hers < mine then 1 else -1) +
           betting strategy ⟨1, hers, false⟩  * (
        (1 - betting strategy ⟨0, mine, true⟩) * -1 +
             betting strategy ⟨0, mine, true⟩  * (if hers < mine then 2 else -2))) +
         betting strategy ⟨0, mine, false⟩  * (
      (1 - betting strategy ⟨1, hers, true⟩) * 1 +
           betting strategy ⟨1, hers, true⟩  * (if hers < mine then 2 else -2))
  :=
    by
    simp only [
      hand,
      showdown,
      branch,
      sum_menu,
      Equiv.symm_apply_apply,
      Bool.false_eq_true,
      density_pass,
      Game.value,
      Game.paid,
      ↓reduceIte,
      betting
    ]

end Example.Kuhn
