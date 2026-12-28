import Mccfr.Info

/-- An infoset of a game before which chance deals one of the states `S`. -/
def
  Deal
    (I : Type*)
    [Info I E P]
    (_ : Type*)
  :
    Type _
  :=
    I

namespace Deal

variable
  [Info I E P]
  {S : Type*}

instance
  :
    DecidableEq (Deal I S)
  :=
    inferInstanceAs (DecidableEq I)

instance
  [Fintype I]
  :
    Fintype (Deal I S)
  :=
    inferInstanceAs (Fintype I)

/-- An infoset, after the deal. -/
abbrev
  play
    (info : I)
  :
    Deal I S
  :=
    info

end Deal
