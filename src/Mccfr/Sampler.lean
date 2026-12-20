import Mccfr.Strategy
import Mccfr.Table

/-- How an epoch estimates the counterfactual table under the strategy it plays: a distribution over tables. -/
abbrev
  Sampler
    (I : Type*)
    [Info I E P]
  :
    Type _
  :=
    Strategy I → Simplex (Table I)
