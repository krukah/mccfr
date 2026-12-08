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

/-- One Linear CFR epoch [Brown & Sandholm 2019a]: walk the tree under the current strategy, then update every
infoset, weighting this epoch by `scale` in both regret and average. -/
noncomputable def
  linearStep
    (extensive : Extensive I)
    (scale     : ℝ)
    (memory    : Memory I)
  :
    Memory I
  :=
    memory.linear (extensive.flow memory.current) extensive.past scale

/-- Memory after `epochs` Linear CFR epochs from empty, epoch `t` weighted `weights t`. -/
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
    | t + 1 => extensive.linearStep (weights t) (extensive.linear weights t)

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
