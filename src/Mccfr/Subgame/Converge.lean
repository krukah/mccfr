import Mccfr.Extensive.Trace.Converge
import Mccfr.Game.Zerosum
import Mccfr.Subgame
namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]
  [DecidableEq S]
  {strategy : Strategy I}

/-- What every leaf of every state's game pays, every leaf of the dealt subgame does. -/
theorem
  leaves_dealt
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    {pays     : (P → ℝ) → Prop}
    (zero     : pays 0)
    (leaves   : ∀ state, (subgame.rest state).Leaves pays)
  :
    (subgame.dealt strategy positive).game.Leaves pays
  :=
    Sum.rec (fun _ => zero) fun state => Deal.leaves_after zero (subgame.rest state) (leaves state)

/-- MCCFR with external sampling solves a subgame dealt by reach [Brown & Sandholm 2017b]: whatever strategy it is
entered under, the average strategy's expected exploitability in it shrinks as in any other game. -/
theorem
  mean_exploit_dealt_le
    [Fintype I]
    [DecidableEq E]
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (heads    : HeadsUp P)
    (zerosum  : ∀ state, (subgame.rest state).Zerosum)
    {bound    : ℝ}
    (bounded  : ∀ state, (subgame.rest state).Bounded bound)
    (epochs   : ℕ)
    [NeZero epochs]
  :
    ((subgame.dealt strategy positive).mccfrExternal epochs).mean
      (fun memory => (subgame.dealt strategy positive).exploit memory.averageStrategy) ≤
    Extensive.summedRate (Deal I S) bound epochs / epochs
  :=
    by
    obtain ⟨state, _⟩ := Function.ne_iff.mp positive.ne'
    exact (subgame.dealt strategy positive).mean_exploit_le heads
      (subgame.leaves_dealt positive (by simp) zerosum)
      (subgame.leaves_dealt positive
        (fun player => abs_zero.trans_le ((subgame.rest state).bound_nonneg player (bounded state))) bounded)
      epochs

end Subgame
