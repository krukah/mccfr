import Mccfr.Past
import Mccfr.Memory.Current
import Mccfr.Regret.Gain
import Mccfr.Strategy.Reach
namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Add each infoset's gain to its regret, and its policy weighted by its own reach along `past` to its weight.
Rust: `Solver::apply`. -/
noncomputable def
  update
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
  :
    Memory I
  where
    regret info := memory.regret info + Regret.gain (memory.current info) (flow info)
    weight info := memory.weight info + memory.current.reach (past info) • (memory.current info).density

end Memory
