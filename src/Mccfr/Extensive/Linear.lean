import Mccfr.Extensive.Flow
import Mccfr.Memory.Linear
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

/-- Memory after `epochs` Linear CFR epochs [Brown & Sandholm 2019a] from empty: each walks the tree under the current
strategy, then updates every infoset, epoch `t` weighted `weights t` in both regret and average. -/
noncomputable def
  linear
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epochs    : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 =>
      let memory := extensive.linear weights t
      memory.linear (extensive.flow memory.current) extensive.past (weights t)

/-- The strategy Linear CFR plays at each epoch. -/
noncomputable def
  linearPlayed
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epoch     : ℕ)
  :
    Strategy I
  :=
    (extensive.linear weights epoch).current

end Extensive
