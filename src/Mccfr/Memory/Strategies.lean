import Mccfr.Memory
import Mccfr.Regret.Matching
import Mccfr.Strategy
namespace Memory

variable
  [Info I E P]

/-- Regret matching at every infoset. -/
noncomputable def
  currentStrategy
    (memory : Memory I)
  :
    Strategy I
  :=
    fun info => Regret.matching (memory.regret info)

/-- Weight normalized at every infoset; weight is nonnegative. -/
noncomputable def
  averageStrategy
    (memory : Memory I)
  :
    Strategy I
  :=
    fun info => Regret.matching (memory.weight info)

end Memory
