import Mccfr.Extensive.Flow
import Mccfr.Memory.Update
import Mccfr.Strategy.Reach
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- One vanilla CFR epoch: walk the tree under the current strategy, then update. Rust: `Solver::step`. -/
noncomputable def
  step
    (extensive : Extensive Info)
    (memory    : Memory Info)
  :
    Memory Info
  :=
    memory.update (extensive.flow memory.current) fun info => memory.current.reach (extensive.past info)

/-- Memory after `epochs` vanilla CFR epochs from empty. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (extensive : Extensive Info)
    (epochs    : ℕ)
  :
    Memory Info
  :=
    match epochs with
    | 0     => { regret := 0, weight := 0 }
    | t + 1 => extensive.step (extensive.solve t)

/-- The strategy each epoch plays. -/
noncomputable def
  current
    (extensive : Extensive Info)
    (epoch     : ℕ)
  :
    Strategy Info
  :=
    (extensive.solve epoch).current

end Extensive
