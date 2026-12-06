import Bridge.Bridge.Prune
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]

/-- Pruning changes no counterfactual value: the edges it cuts carry no reach. -/
theorem
  counterfactual_prune
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    (prune game).counterfactual strategy player reach = game.counterfactual strategy player reach
  :=
    by
    induction game generalizing reach with
    | leaf reward =>
      exact rfl
    | roll odds child previous =>
      simp only [
        prune,
        Game.counterfactual
      ]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases cut : odds.density e = 0
      · simp only [
          cut,
          ↓reduceIte,
          Game.counterfactual,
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
        prune,
        Game.counterfactual,
        previous,
        value_prune
      ]

end Bridge
