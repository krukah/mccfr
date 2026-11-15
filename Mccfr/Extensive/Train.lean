import Mccfr.Extensive.Sample
import Mccfr.Lottery.Mean
import Mccfr.Memory.Update
import Mccfr.Strategy.Reach
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- One MCCFR epoch: sample a flow under the current strategy, then update. Rust: `Solver::step`. -/
noncomputable def
  walk
    (extensive : Extensive Info)
    (memory    : Memory Info)
  :
    Lottery.{v} (Memory Info)
  :=
    (extensive.sample memory.current).map fun flow =>
      memory.update flow fun info => memory.current.reach (extensive.past info)

/-- Memory after `epochs` MCCFR epochs from empty. Rust: `Solver::solve`. -/
noncomputable def
  train
    (extensive : Extensive Info)
    (epochs    : ℕ)
  :
    Lottery.{v} (Memory Info)
  :=
    match epochs with
    | 0     => Lottery.pure { regret := 0, weight := 0 }
    | t + 1 => (extensive.train t).bind extensive.walk

end Extensive
