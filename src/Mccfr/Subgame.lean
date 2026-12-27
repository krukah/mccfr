import Mccfr.Deal.Game
import Mccfr.Extensive
import Mccfr.Game.Nodes.Forget
import Mccfr.Simplex.Normalize
import Mccfr.Trunk.Arrival
import Mccfr.Trunk.Recalls

/-- A game tree with perfect recall and a subgame of it, whose infosets, those `inside`, are met nowhere above it: play
enters at one of the states `S`, where every player has `known` its own choices so far. -/
structure
  Subgame
    (I : Type*)
    [Info I E P]
    (S : Type*)
  where
    trunk    : Trunk I S
    rest     : S → Game I
    inside   : Finset I
    past     : InfosetPast I
    known    : S → P → History I
    above    : trunk.Nodes fun info => info ∉ inside
    below    : ∀ state, (rest state).Nodes fun info => info ∈ inside
    entered  : ∀ state player, ∀ choice ∈ known state player, choice.1 ∉ inside
    perfect  : trunk.Recalls past known fun _ => []
    recalled : ∀ state, (rest state).Recalls past (known state)

namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  (subgame : Subgame I S)

/-- The whole game, of which the subgame is a part. -/
def
  whole
  :
    Extensive I
  where
    game    := subgame.trunk.whole subgame.rest
    past    := subgame.past
    perfect := subgame.trunk.recalls_whole subgame.recalled subgame.perfect

variable
  [Fintype S]
  [DecidableEq S]

/-- The subgame by itself, under the ranges a strategy enters it with: chance deals each state in proportion to how
often play enters there, and only choices made in the subgame are recalled. -/
noncomputable def
  dealt
    (strategy : Strategy I)
    (positive : 0 < subgame.trunk.arrival strategy)
  :
    Extensive (Deal I S)
  where
    game    := .roll (Simplex.map Sum.inr (Simplex.normalize (subgame.trunk.arrival strategy) positive))
      (Sum.elim (fun _ => .leaf 0) fun state => Deal.after (subgame.rest state))
    past    := Deal.past fun info => Game.within subgame.inside (subgame.past info)
    perfect := Sum.rec (fun _ => trivial) fun state => by
      have silent :
          (fun player => Game.within subgame.inside (subgame.known state player))
            = fun _ => [] :=
        funext fun player => List.filter_eq_nil_iff.mpr fun choice made => by
          simpa using subgame.entered state player choice made
      have forgotten := Game.recalls_within _ (subgame.below state) (subgame.recalled state)
      rw [silent] at forgotten
      exact Deal.recalls_after _ forgotten

/-- How often a strategy enters the subgame at all. -/
noncomputable def
  reach
    (strategy : Strategy I)
  :
    ℝ
  :=
    ∑ state, subgame.trunk.arrival strategy state

end Subgame
