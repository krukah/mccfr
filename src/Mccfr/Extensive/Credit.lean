import Mccfr.Extensive.Myturn
import Mccfr.Strategy.Advantage
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- What a table of counterfactual values credits `player` for deviating from `strategy` to `comparator`: the
comparator's advantage at the player's infosets. -/
noncomputable abbrev
  credit
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategy   : Strategy I)
  :
    Table I →ₗ[ℝ] ℝ
  :=
    comparator.advantage strategy extensive.past (myturn player)

end Extensive
