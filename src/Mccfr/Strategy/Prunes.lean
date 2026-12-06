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

end Strategy
