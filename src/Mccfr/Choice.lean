import Mccfr.Info.Menu

/-- An infoset and the edge taken there. -/
abbrev
  Choice
    (I : Type*)
    [Info I E P]
  :
    Type _
  :=
    Σ info : I, Menu info
