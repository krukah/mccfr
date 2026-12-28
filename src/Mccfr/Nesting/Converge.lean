import Mccfr.Extensive.Trace.Converge
import Mccfr.Sprout.Preserves
import Mccfr.Nesting
namespace Nesting

variable
  [Info I E P]
  [DecidableEq E]
  {J     : Type*}
  {O     : Type*}
  [DecidableEq J]
  [Fintype J]
  [DecidableEq O]
  [Fintype O]
  {told  : J → I}
  {offer : J → Finset O}

/-- MCCFR with external sampling solves a nested game [Brown & Sandholm 2017b]: if the blueprint's game and the games
past the off-tree actions are zero-sum and bounded, the average strategy's expected exploitability in it shrinks as in
any other game. -/
theorem
  mean_exploit_augmented_le
    (nesting : Nesting told offer)
    (heads   : HeadsUp P)
    (zerosum : nesting.original.game.Zerosum)
    (even    : nesting.tree.Strays fun reward => ∑ player, reward player = 0)
    {bound   : ℝ}
    (bounded : nesting.original.game.Bounded bound)
    (within  : nesting.tree.Strays fun reward => ∀ player, |reward player| ≤ bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    (nesting.augmented.mccfrExternal epochs).mean
      (fun memory => nesting.augmented.exploit memory.averageStrategy) ≤
    Extensive.summedRate (Nest told offer) bound epochs / epochs
  :=
    nesting.augmented.mean_exploit_le heads
      (nesting.tree.leaves_game (by simp) zerosum even)
      (nesting.tree.leaves_game
        (fun player => abs_zero.trans_le (nesting.original.game.bound_nonneg player bounded)) bounded within)
      epochs

end Nesting
