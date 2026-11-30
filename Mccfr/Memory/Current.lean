import Mccfr.Memory
import Mccfr.Regret.Current
import Mccfr.Strategy
namespace Memory

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Regret matching at every infoset. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  current
    (memory : Memory Info)
  :
    Strategy Info
  :=
    fun info => Regret.current (memory.regret info)

/-- Weight normalized at every infoset; weight is nonnegative. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (memory : Memory Info)
  :
    Strategy Info
  :=
    fun info => Regret.current (memory.weight info)

end Memory
