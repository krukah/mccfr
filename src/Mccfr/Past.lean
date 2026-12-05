import Mccfr.Choice

/-- Each infoset's history: the choices its player made to reach it, most recent first. -/
abbrev
  Past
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
    I → List (Choice I)
