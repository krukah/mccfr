import Mccfr.InfosetPast
import Mccfr.Memory.Strategies
import Mccfr.Strategy.Reach
namespace Memory

variable
  [Info I E P]

/-- Add each infoset's instantaneous regret to its regret, and its policy weighted by its own reach along `past` to its
weight. -/
noncomputable def
  update
    (memory : Memory I)
    (table  : Table I)
    (past   : InfosetPast I)
  :
    Memory I
  where
    regret info := memory.regret info + Regret.instantaneousRegret (memory.currentStrategy info) (table info)
    weight info := memory.weight info + memory.currentStrategy.reach (past info) • (memory.currentStrategy info).density

end Memory
