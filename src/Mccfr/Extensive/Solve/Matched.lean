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

/-- Vanilla CFR is regret matching at every infoset. -/
theorem
  matched_current
    (extensive : Extensive I)
    (info      : I)
  :
    Regret.Matched (fun t => extensive.played t info) (fun t => extensive.flow (extensive.played t) info)
  :=
    Regret.matched_of_eq_current (fun t => (extensive.solve t).regret info) rfl (fun _ => rfl) fun _ => rfl

end Extensive
