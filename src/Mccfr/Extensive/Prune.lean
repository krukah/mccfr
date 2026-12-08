import Mccfr.Extensive.Solve
import Mccfr.Strategy.Graft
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

/-- One CFR epoch that plays `inside` below `choice`: whatever happens there, the rest of the walk is CFR's. -/
noncomputable def
  pruneStep
    (extensive : Extensive I)
    (choice    : Choice I)
    (inside    : Strategy I)
    (memory    : Memory I)
  :
    Memory I
  :=
    memory.update (extensive.flow (inside.graft memory.current extensive.past choice)) extensive.past

/-- Vanilla CFR for `start` epochs, then `epochs` more that each play some `inside` below `choice`. -/
noncomputable def
  prune
    (extensive : Extensive I)
    (choice    : Choice I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    (epochs    : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => extensive.solve start
    | t + 1 => extensive.pruneStep choice (inside t) (extensive.prune choice inside start t)

theorem
  regret_pruneStep
    (extensive : Extensive I)
    (choice    : Choice I)
    (inside    : Strategy I)
    (memory    : Memory I)
    (info      : I)
    (edge      : Menu info)
  :
    (extensive.pruneStep choice inside memory).regret info edge =
    memory.regret info edge +
    Regret.gain (memory.current info) (extensive.flow (inside.graft memory.current extensive.past choice) info) edge
  :=
    rfl

end Extensive
