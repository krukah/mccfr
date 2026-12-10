import Mccfr.Chart
import Mccfr.Choice
namespace Chart

variable
  {I : Type*}
  {J : Type*}
  {E : Type*}
  {F : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype F]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Info J F P]

/-- A choice in the fine game, read as a choice in the coarse one. -/
def
  choice
    (chart  : Chart I J)
    (choice : Choice I)
  :
    Choice J
  :=
    ⟨chart.map choice.1, chart.edge choice.1 choice.2⟩

end Chart
