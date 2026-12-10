import Mccfr.Chart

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

/-- A choice of one concrete edge for every coarse edge, which the chart reads back as that coarse edge: how a
strategy of the coarse game is played in the fine one. -/
structure
  Section
    (chart : Chart I J)
  where
    lift        : ∀ info, Menu (chart.map info) → Menu info
    leftInverse : ∀ info, Function.LeftInverse (chart.edge info) (lift info)

end Chart
