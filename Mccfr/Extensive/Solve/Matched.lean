import Mccfr.Extensive.Solve
import Mccfr.Regret.Matched
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- Every infoset's regret is the cumulative regret of its own policies against its own flow. -/
theorem
  regret_solve
    (extensive : Extensive I)
    (info      : I)
    (epochs    : ℕ)
  :
    (extensive.solve epochs).regret info =
    Regret.cumRegret (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info) epochs
  :=
    by
    exact Regret.eq_cumRegret _ _ (fun t => (extensive.solve t).regret info) rfl (fun t => rfl) epochs

/-- Vanilla CFR is regret matching at every infoset. -/
theorem
  matched_current
    (extensive : Extensive I)
    (info      : I)
  :
    Regret.Matched (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info)
  :=
    by
    intro epoch
    rw [← regret_solve]
    rfl

end Extensive
