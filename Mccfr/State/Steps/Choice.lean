import Mccfr.State.Information.Menu

/-- An infoset and the edge taken there. Rust: `Choice`. -/
abbrev
  Choice
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  :
    Type _
  :=
    Σ info : I, Menu info
