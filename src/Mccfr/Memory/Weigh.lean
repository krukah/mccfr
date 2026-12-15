import Mccfr.Past
import Mccfr.Memory.Current
import Mccfr.Regret.Gain
import Mccfr.Strategy.Reach

namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- A weighted update: add each infoset's gain to its regret and `floor` it; add its policy, weighted by `scale` and
its own reach along `past`, to its weight. CFR+ [Tammelin et al. 2015] floors regret at zero; Linear CFR
[Brown & Sandholm 2019a] scales the flow instead. -/
noncomputable def
  weigh
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
    (floor  : ∀ info : I, Weights (Menu info) → Weights (Menu info))
  :
    Memory I
  where
    regret info := floor info (memory.regret info + Regret.gain (memory.current info) (flow info))
    weight info := memory.weight info + (scale * memory.current.reach (past info)) • (memory.current info).density

end Memory
