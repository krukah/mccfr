import Mccfr.History

/-- Each infoset's history: the choices its player made to reach it. -/
abbrev
  Past
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Info I E P]
  :
    Type _
  :=
    I → History I
