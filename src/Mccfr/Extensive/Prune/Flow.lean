import Mccfr.Extensive.Flow
import Mccfr.Game.Counterfactual.Skips
import Mccfr.Regret.Gain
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
  {former : Strategy I}
  {latter : Strategy I}
  {choice : Choice I}
  {info   : I}

/-- Outside `choice`'s subtree, every edge but `choice` is worth the same whatever is played inside it. -/
theorem
  flow_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    extensive.flow former info edge = extensive.flow latter info edge
  :=
    extensive.game.skips prunes outside miss (Info.player info) (fun _ => []) 1 extensive.recalled fun _ => by simp

/-- Outside `choice`'s subtree, every edge but `choice` gains the same whatever is played inside it. -/
theorem
  gain_flow_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    Regret.gain (former info) (extensive.flow former info) edge =
    Regret.gain (former info) (extensive.flow latter info) edge
  :=
    by
    rw [
      Regret.gain_apply,
      Regret.gain_apply,
      extensive.flow_eq_of_prunes prunes outside edge miss,
      dotProduct,
      dotProduct
    ]
    refine congrArg (fun total => extensive.flow latter info edge - total) (Finset.sum_congr rfl fun a _ => ?_)
    by_cases hit : (⟨info, a⟩ : Choice I) = choice
    · have zero : (former info).density a = 0 := by
        obtain rfl := hit
        exact prunes.1
      rw [
        zero,
        zero_mul,
        zero_mul
      ]
    · rw [extensive.flow_eq_of_prunes prunes outside a hit]

end Extensive
