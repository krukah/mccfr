import Mccfr.Extensive.Linear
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

/-- Linear CFR is regret matching on the weighted flows at every infoset. -/
theorem
  matched_linear
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (info      : I)
  :
    Regret.Matched
      (fun t => extensive.linearPlayed weights t info)
      (fun t => weights t • extensive.flow (extensive.linearPlayed weights t) info)
  :=
    Regret.matched_of_eq_current (fun t => (extensive.linear weights t).regret info) rfl (fun _ => rfl) fun _ => rfl

end Extensive
