import Mccfr.State.Information.Menu

/-- An infoset and the edge taken there. Rust: `Choice`. -/
abbrev
  Choice
    (Info : Type*)
    {Edge : Type*}
    [CfrEdge Edge]
    [CfrInfo Info Edge]
  :
    Type _
  :=
    Σ info : Info, Menu info
