import Mccfr.Choice

/-- One player's choices, most recent first. -/
abbrev
  History
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Info I E P]
  :
    Type _
  :=
    List (Choice I)
