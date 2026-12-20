import Mccfr.InfosetPast
import Mccfr.Memory.Strategies
import Mccfr.Strategy.Reach

namespace Memory

variable
  [Info I E P]

/-- A weighted update: add each infoset's instantaneous regret to its regret and `floor` it; add its policy, weighted by
`scale` and its own reach along `past`, to its weight. CFR+ [Tammelin et al. 2015] floors regret at zero; Linear CFR
[Brown & Sandholm 2019a] scales the counterfactual table instead. -/
noncomputable def
  weigh
    (memory : Memory I)
    (table  : Table I)
    (past   : InfosetPast I)
    (scale  : ℝ)
    (floor  : ∀ info : I, Weights (Menu info) → Weights (Menu info))
  :
    Memory I
  where
    regret info :=
      floor info (memory.regret info + Regret.instantaneousRegret (memory.currentStrategy info) (table info))
    weight info :=
      memory.weight info + (scale * memory.currentStrategy.reach (past info)) • (memory.currentStrategy info).density

end Memory
