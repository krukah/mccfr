import Mccfr.Game.Counterfactual.Decompose

namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** Under perfect recall, a deviation's gain is the sum of its counterfactual advantages, infoset by
infoset.

[Zinkevich et al. 2007], Theorem 3, as an equality: what a player gains by deviating to any comparator is the
comparator's advantage on the counterfactual values, summed over the infosets. -/
theorem
  regret_decomposition
    [Fintype I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : InfosetPast I)
    (game       : Game I)
  :
    Game.Decomposes comparator strategy player past game
  :=
    Game.decomposes comparator strategy player past game

end Game
