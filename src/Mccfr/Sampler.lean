import Mccfr.Strategy
import Mccfr.Table

/-- How an epoch estimates the flow under the strategy it plays: a distribution over tables. -/
abbrev
  Sampler
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  :
    Type _
  :=
    Strategy I → Simplex (Table I)
