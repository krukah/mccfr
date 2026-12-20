import Mccfr.Extensive.CfrVanilla
import Mccfr.Strategy.Graft
namespace Extensive

variable
  [Info I E P]
  [DecidableEq E]
  (extensive : Extensive I)

/-- One CFR epoch that plays `inside` below `choice`: whatever happens there, the rest of the walk is CFR's. -/
noncomputable def
  cfrPruningStep
    (choice : Choice I)
    (inside : Strategy I)
    (memory : Memory I)
  :
    Memory I
  :=
    memory.update
      (extensive.counterfactualTable (inside.graft memory.currentStrategy extensive.past choice))
      extensive.past

/-- Vanilla CFR for `start` epochs, then `epochs` more that each play some `inside` below `choice`. -/
noncomputable def
  cfrPruning
    (choice : Choice I)
    (inside : ℕ → Strategy I)
    (start  : ℕ)
    (epochs : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => extensive.cfrVanilla start
    | t + 1 => extensive.cfrPruningStep choice (inside t) (cfrPruning choice inside start t)

theorem
  regret_cfrPruningStep
    (choice : Choice I)
    (inside : Strategy I)
    (memory : Memory I)
    (info   : I)
    (edge   : Menu info)
  :
    (extensive.cfrPruningStep choice inside memory).regret info edge =
    memory.regret info edge +
    Regret.instantaneousRegret
      (memory.currentStrategy info)
      (extensive.counterfactualTable (inside.graft memory.currentStrategy extensive.past choice) info)
      edge
  :=
    rfl

end Extensive
