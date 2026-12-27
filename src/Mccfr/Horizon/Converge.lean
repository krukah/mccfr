import Mccfr.Cut.Limited.Preserves
import Mccfr.Extensive.Trace.Converge
import Mccfr.Horizon
namespace Horizon

variable
  [Info I E P]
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
    (horizon       : Horizon I H)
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
      (horizon.cut.zerosum_limited continuations zerosum)
      (horizon.cut.bounded_limited continuations bounded)
      epochs

end Horizon
