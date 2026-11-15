import Mccfr.State.Information.Menu
import Mccfr.Weights

/-- Weights at every infoset, such as counterfactual values or regrets. Rust: `Over<E, Utility>`, per info. -/
abbrev
  Table
    (Info : Type*)
    {Edge : Type*}
    [CfrEdge Edge]
    [CfrInfo Info Edge]
  :
    Type _
  :=
    ∀ info : Info, Weights (Menu info)
