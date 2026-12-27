import Mccfr.Extensive.Trace.Converge
import Mccfr.Game.Zerosum
import Mccfr.Horizon.Limited
namespace Horizon

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}

/-- MCCFR with external sampling solves a depth-limited game [Brown et al. 2018]: whatever the continuations, the
average strategy's expected exploitability in it shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_limited_le
    [Fintype I]
    [Fintype H]
    [DecidableEq E]
    [DecidableEq H]
    [NeZero D]
    (horizon       : Horizon I S H)
    (heads         : HeadsUp P)
    (zerosum       : horizon.whole.game.Zerosum)
    {bound         : ℝ}
    (bounded       : horizon.whole.game.Bounded bound)
    (continuations : Fin D → Strategy I)
    (epochs        : ℕ)
    [NeZero epochs]
  :
    ((horizon.limited continuations).mccfrExternal epochs).mean
      (fun memory => (horizon.limited continuations).exploit memory.averageStrategy) ≤
    Extensive.summedRate (Depth I H D) bound epochs / epochs
  :=
    (horizon.limited continuations).mean_exploit_le heads
      (horizon.trunk.leaves_limited continuations horizon.rest horizon.label (by simp)
        (fun strategy rest => rest.sum_value_eq_zero strategy) zerosum)
      (horizon.trunk.leaves_limited continuations horizon.rest horizon.label
        (fun player => abs_zero.trans_le (horizon.whole.game.bound_nonneg player bounded))
        (fun strategy rest within player => rest.abs_value_le strategy player within) bounded)
      epochs

end Horizon
