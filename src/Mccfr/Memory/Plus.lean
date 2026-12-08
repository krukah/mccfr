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

/-- CFR+'s update [Tammelin et al. 2015]: add each infoset's gain to its regret and floor it at zero; add its policy,
weighted by `scale` and its own reach along `past`, to its weight. -/
noncomputable def
  plus
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
  :
    Memory I
  where
    regret info := (memory.regret info + Regret.gain (memory.current info) (flow info))⁺
    weight info := memory.weight info + (scale * memory.current.reach (past info)) • (memory.current info).density

end Memory
