import Mccfr.Extensive.CounterfactualTable
import Mccfr.Memory.Update
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- One vanilla CFR epoch: walk the tree under the current strategy, then update. -/
noncomputable def
  cfrVanillaStep
    (memory : Memory I)
  :
    Memory I
  :=
    memory.update (extensive.counterfactualTable memory.currentStrategy) extensive.past

theorem
  regret_cfrVanillaStep
    (memory : Memory I)
    (info   : I)
    (edge   : Menu info)
  :
    (extensive.cfrVanillaStep memory).regret info edge =
    memory.regret info edge +
    Regret.instantaneousRegret
      (memory.currentStrategy info)
      (extensive.counterfactualTable memory.currentStrategy info)
      edge
  :=
    rfl

/-- Memory after `epochs` vanilla CFR epochs from empty. -/
noncomputable def
  cfrVanilla
    (epochs : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 => extensive.cfrVanillaStep (cfrVanilla t)

/-- The strategy vanilla CFR plays at each epoch, as `Trace.played` records MCCFR's. -/
noncomputable def
  played
    (epoch : ℕ)
  :
    Strategy I
  :=
    (extensive.cfrVanilla epoch).currentStrategy

end Extensive
