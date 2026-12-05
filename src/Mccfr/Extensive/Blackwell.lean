import Mccfr.Extensive.Myturn
import Mccfr.Regret.Blackwell
namespace Extensive

variable
  (I : Type*)
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- Blackwell's bound on `player`'s regret after `epochs`: summed over its infosets, gains spread within `2 bound`. -/
noncomputable def
  blackwell
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    ℝ
  :=
    ∑ info ∈ (myturn player : Finset I), Regret.blackwell (Menu info) (2 * bound) epochs

end Extensive
