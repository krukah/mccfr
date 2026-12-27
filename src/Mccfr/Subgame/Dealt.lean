import Mccfr.Deal.Game
import Mccfr.Game.Nodes.Forget
import Mccfr.Simplex.Normalize
import Mccfr.Subgame
import Mccfr.Trunk.Arrival
namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]
  [DecidableEq S]
  (subgame : Subgame I S)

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

/-- What every leaf of every state's game pays, every leaf of the dealt subgame does. -/
theorem
  leaves_dealt
    {strategy : Strategy I}
    (positive : 0 < subgame.trunk.arrival strategy)
    {pays     : (P → ℝ) → Prop}
    (zero     : pays 0)
    (leaves   : ∀ state, (subgame.rest state).Leaves pays)
  :
    (subgame.dealt strategy positive).game.Leaves pays
  :=
    Sum.rec (fun _ => zero) fun state => Deal.leaves_after zero (subgame.rest state) (leaves state)

end Subgame
