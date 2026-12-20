import Mccfr.Extensive.CounterfactualTable
import Mccfr.Memory.Weigh
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  (extensive : Extensive I)

/-- Memory after `epochs` CFR+ epochs [Tammelin et al. 2015] from empty: each walks the tree under the current
strategy, then updates every infoset, epoch `t` weighted `weights t` in the average. -/
noncomputable def
  cfrPlus
    (weights : ℕ → ℝ)
    (epochs  : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 =>
      let memory := cfrPlus weights t
      memory.weigh (extensive.counterfactualTable memory.currentStrategy) extensive.past (weights t)
        fun _ regret => regret⁺

end Extensive
