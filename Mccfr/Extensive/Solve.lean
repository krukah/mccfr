import Mccfr.Extensive.Flow
import Mccfr.Memory.Update
import Mccfr.Strategy.Reach
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- One vanilla CFR epoch: walk the tree under the current strategy, then update. Rust: `Solver::step`. -/
noncomputable def
  step
    (extensive : Extensive I)
    (memory    : Memory I)
  :
    Memory I
  :=
    memory.update (extensive.flow memory.current) fun info => memory.current.reach (extensive.past info)

/-- Memory after `epochs` vanilla CFR epochs from empty. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => { regret := 0, weight := 0 }
    | t + 1 => extensive.step (extensive.solve t)

/-- The strategy each epoch plays. -/
noncomputable def
  current
    (extensive : Extensive I)
    (epoch     : ℕ)
  :
    Strategy I
  :=
    (extensive.solve epoch).current

end Extensive
