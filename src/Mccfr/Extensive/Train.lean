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

/-- One MCCFR epoch: sample a flow under the current strategy, then update. -/
noncomputable def
  walk
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (memory    : Memory I)
  :
    Simplex (Memory I)
  :=
    (sampler memory.current).map fun flow => memory.update flow extensive.past

/-- Memory after `epochs` MCCFR epochs under `sampler`, from empty. -/
noncomputable def
  learn
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epochs    : ℕ)
  :
    Simplex (Memory I)
  :=
    match epochs with
    | 0     => Simplex.pure 0
    | t + 1 => (extensive.learn sampler t).bind (extensive.walk sampler)

variable
  [DecidableEq I]
  [DecidableEq E]

/-- Memory after `epochs` MCCFR epochs from empty: `learn` under external sampling. -/
noncomputable def
  train
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Simplex (Memory I)
  :=
    extensive.learn extensive.sample epochs

end Extensive
