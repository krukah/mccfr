import Mccfr.Extensive.DeviationGain
import Mccfr.Game.LocalGain.Responds.Front
namespace Extensive

variable
  [Info I E P]
  {D : ℕ}
  (extensive : Extensive I)

/-- What a local best response wins at `info` over the strategy's own play: the best of its edges, each priced as if
the player then goes on with the best of `continuations`, against the others' range there [Lisý & Bowling 2017]. -/
noncomputable def
  localResponse
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy I)
    (info          : I)
  :
    ℝ
  :=
    ⨆ answer : Menu info × Fin D,
    extensive.game.localGain (continuations answer.2) strategy (Info.player info) 1 info answer.1

/-- Some edge and continuation win what a local best response does. -/
theorem
  exists_localGain_eq_localResponse
    [NeZero D]
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy I)
    (info          : I)
  :
    ∃ answer : Menu info × Fin D,
    extensive.game.localGain (continuations answer.2) strategy (Info.player info) 1 info answer.1 =
    extensive.localResponse continuations strategy info
  :=
    exists_eq_ciSup_of_finite

/-- A deviation that answers once, at a front of its player's infosets, gains its local gains there, each scaled by
how often the player plays to it. -/
theorem
  deviationGain_respond
    [DecidableEq E]
    (strategy  : Strategy I)
    (edge      : ∀ info : I, Menu info)
    (onward    : I → Strategy I)
    {front     : Finset I}
    (unordered : extensive.past.Unordered front)
    (player    : P)
  :
    extensive.deviationGain (strategy.respond edge onward extensive.past front) player strategy =
    ∑ info ∈ front,
    strategy.reach (extensive.past info) *
    extensive.game.localGain (onward info) strategy player 1 info (edge info)
  :=
    by
    simpa [deviationGain, Strategy.reach_nil] using
      Game.responds unordered player extensive.game (fun _ => []) 1 extensive.perfect (by simp)

end Extensive
