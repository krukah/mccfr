import Mccfr.Extensive.Myturn
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- Blackwell's bound on `player`'s regret after `epochs`: `2 bound √(|menu| epochs)` at each of its infosets. -/
noncomputable def
  blackwell
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    ℝ
  :=
    ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)

end Extensive
