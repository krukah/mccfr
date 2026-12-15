import Mccfr.Extensive.Flow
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
  plus
    (weights : ℕ → ℝ)
    (epochs  : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 =>
      let memory := plus weights t
      memory.weigh (extensive.flow memory.current) extensive.past (weights t) fun _ regret => regret⁺

end Extensive
