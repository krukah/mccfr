import Mccfr.Strategy.Resolve
import Mccfr.Subgame
import Mccfr.Trunk.Value
namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]
  [DecidableEq S]
  {strategy : Strategy I}

/-- What the whole game is worth to `player` if the subgame pays nothing: the part of play that misses it. -/
noncomputable def
  missed
    (subgame  : Subgame I S)
    (strategy : Strategy I)
    (player   : P)
  :
    ℝ
  :=
    (subgame.trunk.whole fun _ => .leaf 0).value strategy player

/-- The subgame is worth what its states are, on average over how often play enters at each. -/
theorem
  reach_mul_value_dealt
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (solved   : Strategy (Deal I S))
    (player   : P)
  :
    subgame.reach strategy * (subgame.dealt strategy positive).game.value solved player =
    subgame.trunk.arrival strategy ⬝ᵥ fun state => (subgame.rest state).value (Deal.played solved) player
  :=
    by
    rw [
      ← Simplex.sum_mul_normalize_dotProduct _ _ positive,
      Simplex.density_dotProduct,
      dealt,
      Game.value_roll,
      Simplex.mean_map
    ]
    exact congrArg _ (congrArg _ (funext fun state => Deal.value_after solved player (subgame.rest state)))

/-- Solving a subgame [Brown & Sandholm 2017b] splits the whole game's value: play `solved` in the subgame and
`strategy` above it, and the whole game is worth what the part missing the subgame is, plus how often play enters times
what the subgame is worth. -/
theorem
  value_resolve
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (solved   : Strategy (Deal I S))
    (player   : P)
  :
    subgame.whole.game.value ((Deal.played solved).resolve strategy subgame.inside) player =
    subgame.missed strategy player +
    subgame.reach strategy * (subgame.dealt strategy positive).game.value solved player
  :=
    by
    have same :
        subgame.trunk.Nodes fun info => (Deal.played solved).resolve strategy subgame.inside info = strategy info :=
      subgame.above.mono fun _ apart => ite_eq_right apart
    rw [
      whole,
      Trunk.value_whole,
      subgame.trunk.arrival_congr same,
      Game.value_congr player _ (subgame.trunk.nodes_whole (rest := fun _ => .leaf 0) (fun _ => trivial) same),
      subgame.reach_mul_value_dealt positive,
      missed
    ]
    refine congrArg _ (congrArg _ (funext fun state => ?_))
    exact Game.value_congr player _ ((subgame.below state).mono fun _ within => ite_eq_left within)

end Subgame
