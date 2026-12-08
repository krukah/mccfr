import Mccfr.Choice.Below
import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `former` never takes `choice`, and `latter` differs from it only below `choice`. -/
def
  Prunes
    (former : Strategy I)
    (past   : Past I)
    (choice : Choice I)
    (latter : Strategy I)
  :
    Prop
  :=
    (former choice.1).density choice.2 = 0
    ∧
    ∀ info, ¬ choice.Below past info → former info = latter info

/-- A strategy that prunes `choice` never takes it. -/
theorem
  Prunes.density_eq_zero
    {former : Strategy I}
    {past   : Past I}
    {choice : Choice I}
    {latter : Strategy I}
    (prunes : former.Prunes past choice latter)
    {info   : I}
    {edge   : Menu info}
    (hit    : (⟨info, edge⟩ : Choice I) = choice)
  :
    (former info).density edge = 0
  :=
    by
    obtain rfl := hit
    exact prunes.1

end Strategy
