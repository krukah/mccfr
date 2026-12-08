import Mccfr.Table

/-- One draw of a sampled walk: counterfactual values at every infoset, and the node's value. -/
abbrev
  Draw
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
    Table I × ℝ
