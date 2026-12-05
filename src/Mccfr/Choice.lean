import Mccfr.Info.Menu

/-- An infoset and the edge taken there. Rust: `Choice`. -/
abbrev
  Choice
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
    Σ info : I, Menu info
