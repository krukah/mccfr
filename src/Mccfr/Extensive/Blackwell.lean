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

theorem
  blackwell_nonneg
    {bound   : ℝ}
    (semipos : 0 ≤ bound)
    (epochs  : ℕ)
    (player  : P)
  :
    0 ≤ blackwell I bound epochs player
  :=
    Finset.sum_nonneg fun info _ => Regret.blackwell_nonneg (E := Menu info) (by linarith) epochs

end Extensive
