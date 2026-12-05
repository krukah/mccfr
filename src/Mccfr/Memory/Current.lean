import Mccfr.Memory
import Mccfr.Regret.Current
import Mccfr.Strategy
namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Regret matching at every infoset. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  current
    (memory : Memory I)
  :
    Strategy I
  :=
    fun info => Regret.current (memory.regret info)

/-- Weight normalized at every infoset; weight is nonnegative. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (memory : Memory I)
  :
    Strategy I
  :=
    fun info => Regret.current (memory.weight info)

end Memory
