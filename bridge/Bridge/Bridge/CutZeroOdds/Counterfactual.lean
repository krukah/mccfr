import Bridge.Bridge.CutZeroOdds
namespace Bridge

variable
  [Info I E P]

/-- Pruning changes no counterfactual value: the edges it cuts carry no reach. -/
theorem
  counterfactual_cutZeroOdds
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    (cutZeroOdds game).counterfactual strategy player reach = game.counterfactual strategy player reach
  :=
    by
    induction game generalizing reach with
    | leaf reward =>
      exact rfl
    | roll odds child previous =>
      simp only [
        cutZeroOdds,
        Game.counterfactual
      ]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases cut : odds.density e = 0
      · simp only [
          cut,
          ↓reduceIte,
          Game.gather,
          (child e).scales strategy 0 player reach,
          zero_smul
        ]
      · simp only [
          cut,
          ↓reduceIte,
          previous e
        ]
    | move info child previous =>
      simp only [
        cutZeroOdds,
        Game.gather,
        previous,
        value_cutZeroOdds
      ]

end Bridge
