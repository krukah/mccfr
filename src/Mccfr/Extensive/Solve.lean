import Mccfr.Extensive.Flow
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

/-- One vanilla CFR epoch: walk the tree under the current strategy, then update. -/
noncomputable def
  step
    (extensive : Extensive I)
    (memory    : Memory I)
  :
    Memory I
  :=
    memory.update (extensive.flow memory.current) extensive.past

theorem
  regret_step
    (extensive : Extensive I)
    (memory    : Memory I)
    (info      : I)
    (edge      : Menu info)
  :
    (extensive.step memory).regret info edge =
    memory.regret info edge +
    Regret.gain (memory.current info) (extensive.flow memory.current info) edge
  :=
    rfl

/-- Memory after `epochs` vanilla CFR epochs from empty. -/
noncomputable def
  solve
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 => extensive.step (extensive.solve t)

/-- The strategy vanilla CFR plays at each epoch, as `Trace.played` records MCCFR's. -/
noncomputable def
  played
    (extensive : Extensive I)
    (epoch     : ℕ)
  :
    Strategy I
  :=
    (extensive.solve epoch).current

end Extensive
