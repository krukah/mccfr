import Mccfr.Info.Each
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
    Each I Weights
