import Mccfr.Info.Each
import Mccfr.Weights

/-- Weights at every infoset, such as counterfactual values or regrets. -/
abbrev
  Table
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Info I E P]
  :
    Type _
  :=
    Each I Weights
