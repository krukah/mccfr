import Mccfr.Extensive.Flow
import Mccfr.Memory.Weigh
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  (extensive : Extensive I)

/-- Memory after `epochs` Linear CFR epochs [Brown & Sandholm 2019a] from empty: each walks the tree under the current
strategy, then updates every infoset, epoch `t` weighted `weights t` in both regret and average. -/
noncomputable def
  linear
    (weights : ℕ → ℝ)
    (epochs  : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 =>
      let memory := linear weights t
      memory.weigh (weights t • extensive.flow memory.current) extensive.past (weights t) fun _ => id

end Extensive
