import Mccfr.Extensive.Sample
import Mccfr.Simplex.Mean
import Mccfr.Memory.Update
import Mccfr.Strategy.Reach
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- One MCCFR epoch: sample a flow under the current strategy, then update. Rust: `Solver::step`. -/
noncomputable def
  walk
    (extensive : Extensive I)
    (memory    : Memory I)
  :
    Simplex (Memory I)
  :=
    (extensive.sample memory.current).map fun flow => memory.update flow extensive.past

/-- Memory after `epochs` MCCFR epochs from empty. Rust: `Solver::solve`. -/
noncomputable def
  train
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Simplex (Memory I)
  :=
    match epochs with
    | 0     => Simplex.pure 0
    | t + 1 => (extensive.train t).bind extensive.walk

end Extensive
