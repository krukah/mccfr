import Mccfr.Extensive.Sample
import Mccfr.Lottery.Mean
import Mccfr.Memory.Update
import Mccfr.Strategy.Reach
namespace Extensive

universe u v

variable
  {I : Type u}
  {E : Type v}
  [Fintype E]
  [Info I E]
  [DecidableEq I]
  [DecidableEq E]

/-- One MCCFR epoch: sample a flow under the current strategy, then update. Rust: `Solver::step`. -/
noncomputable def
  walk
    (extensive : Extensive I)
    (memory    : Memory I)
  :
    Lottery (Memory I)
  :=
    (extensive.sample memory.current).map fun flow =>
      memory.update flow fun info => memory.current.reach (extensive.past info)

/-- Memory after `epochs` MCCFR epochs from empty. Rust: `Solver::solve`. -/
noncomputable def
  train
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Lottery (Memory I)
  :=
    match epochs with
    | 0     => Lottery.pure { regret := 0, weight := 0 }
    | t + 1 => (extensive.train t).bind extensive.walk

end Extensive
