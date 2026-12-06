import Mccfr.Extensive.Flow
import Mccfr.Memory.Plus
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

/-- One CFR+ epoch [Tammelin et al. 2015]: walk the tree under the current strategy, then update every infoset,
weighting this epoch's policy by `scale` in the average. -/
noncomputable def
  plusStep
    (extensive : Extensive I)
    (scale     : ℝ)
    (memory    : Memory I)
  :
    Memory I
  :=
    memory.plus (extensive.flow memory.current) extensive.past scale

/-- Memory after `epochs` CFR+ epochs from empty, epoch `t` weighted `weights t` in the average. -/
noncomputable def
  plus
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epochs    : ℕ)
  :
    Memory I
  :=
    match epochs with
    | 0     => 0
    | t + 1 => extensive.plusStep (weights t) (extensive.plus weights t)

/-- The strategy CFR+ plays at each epoch. -/
noncomputable def
  plusPlayed
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epoch     : ℕ)
  :
    Strategy I
  :=
    (extensive.plus weights epoch).current

end Extensive
