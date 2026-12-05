import Mccfr.Info.Menu
import Mccfr.Weights

/-- Weights at every infoset, such as counterfactual values or regrets. Rust: `Over<E, Utility>`, per info. -/
abbrev
  Table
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
    ∀ info : I, Weights (Menu info)
