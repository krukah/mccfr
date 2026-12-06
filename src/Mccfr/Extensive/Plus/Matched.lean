import Mccfr.Extensive.Plus
import Mccfr.Regret.MatchedPlus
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

/-- CFR+ is regret matching+ at every infoset. -/
theorem
  matchedPlus_current
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (info      : I)
  :
    Regret.MatchedPlus
      (fun t => extensive.plusPlayed weights t info)
      (fun t => extensive.flow (extensive.plusPlayed weights t) info)
  :=
    Regret.matchedPlus_of_eq_current (fun t => (extensive.plus weights t).regret info) rfl (fun _ => rfl) fun _ => rfl

end Extensive
