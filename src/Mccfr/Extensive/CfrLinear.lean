import Mccfr.Extensive.CounterfactualTable
import Mccfr.Memory.Weigh
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- Memory after `epochs` Linear CFR epochs [Brown & Sandholm 2019a] from empty: each walks the tree under the current
strategy, then updates every infoset, epoch `t` weighted `weights t` in both regret and average. -/
noncomputable def
  cfrLinear
    (weights : ℕ → ℝ)
    (epochs  : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 =>
      let memory := cfrLinear weights t
      memory.weigh (weights t • extensive.counterfactualTable memory.currentStrategy) extensive.past (weights t)
        fun _ => id

end Extensive
