import Mccfr.State.Information.Menu
import Mccfr.Weights

/-- Weights at every infoset, such as counterfactual values or regrets. Rust: `Over<E, Utility>`, per info. -/
abbrev
  Table
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  :
    Type _
  :=
    ∀ info : I, Weights (Menu info)
