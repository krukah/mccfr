import Mccfr.Chart
import Mccfr.History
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
/-- A history of the fine game, read choice by choice in the coarse one. -/
abbrev
  history
    (chart : Chart I J)
  :
    History I → History J
  :=
    List.map (Sigma.map chart.map chart.edge)

/-- Read through the chart, a recorded choice is recorded as its image. -/
theorem
  history_cons
    (chart   : Chart I J)
    (choice  : Choice I)
    (history : History I)
  :
    chart.history (choice :: history) = ⟨chart.map choice.1, chart.edge choice.1 choice.2⟩ :: chart.history history
  :=
    rfl

end Chart
