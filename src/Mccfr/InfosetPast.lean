import Mccfr.History

/-- Each infoset's history: the choices its player made to reach it. -/
abbrev
  InfosetPast
    (I : Type*)
    [Info I E P]
  :
    Type _
  :=
    I → History I
