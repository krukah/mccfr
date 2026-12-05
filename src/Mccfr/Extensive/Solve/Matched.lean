import Mccfr.Extensive.Solve
import Mccfr.Regret.Matched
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

/-- Every infoset's regret is the cumulative regret of its own policies against its own flow. -/
theorem
  regret_solve
    (extensive : Extensive I)
    (info      : I)
    (epochs    : ℕ)
  :
    (extensive.solve epochs).regret info =
    Regret.cumRegret (fun t => extensive.played t info) (fun t => extensive.flow (extensive.played t) info) epochs
  :=
    Regret.eq_cumRegret _ _ (fun t => (extensive.solve t).regret info) rfl (fun _ => rfl) epochs

/-- Vanilla CFR is regret matching at every infoset. -/
theorem
  matched_current
    (extensive : Extensive I)
    (info      : I)
  :
    Regret.Matched (fun t => extensive.played t info) (fun t => extensive.flow (extensive.played t) info)
  :=
    by
    intro epoch
    rw [← regret_solve]
    rfl

end Extensive
