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

/-- Linear CFR's update [Brown & Sandholm 2019a]: add each infoset's gain to its regret, and its policy weighted by
its own reach along `past` to its weight, both weighted by `scale`. -/
noncomputable def
  linear
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
  :
    Memory I
  where
    regret info := memory.regret info + Regret.gain (memory.current info) (scale • flow info)
    weight info := memory.weight info + (scale * memory.current.reach (past info)) • (memory.current info).density

end Memory
