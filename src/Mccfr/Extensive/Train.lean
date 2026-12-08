import Mccfr.Extensive.Sample
import Mccfr.Memory.Update
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  (extensive : Extensive I)

/-- One MCCFR epoch: sample a flow under the current strategy, then update. -/
noncomputable def
  walk
    (sampler : Sampler I)
    (memory  : Memory I)
  :
    Simplex (Memory I)
  :=
    (sampler memory.current).map fun flow => memory.update flow extensive.past

/-- Memory after `epochs` MCCFR epochs under `sampler`, from empty. -/
noncomputable def
  learn
    (sampler : Sampler I)
    (epochs  : ℕ)
  :
    Simplex (Memory I)
  :=
    match epochs with
    | 0     => Simplex.pure 0
    | t + 1 => (learn sampler t).bind (extensive.walk sampler)

variable
  [DecidableEq I]
  [DecidableEq E]

/-- Memory after `epochs` MCCFR epochs from empty: `learn` under external sampling. -/
noncomputable def
  train
    (epochs : ℕ)
  :
    Simplex (Memory I)
  :=
    extensive.learn extensive.sample epochs

end Extensive
