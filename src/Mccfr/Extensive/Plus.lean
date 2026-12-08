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

/-- Memory after `epochs` CFR+ epochs [Tammelin et al. 2015] from empty: each walks the tree under the current
strategy, then updates every infoset, epoch `t` weighted `weights t` in the average. -/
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
    | t + 1 =>
      let memory := extensive.plus weights t
      memory.plus (extensive.flow memory.current) extensive.past (weights t)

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
