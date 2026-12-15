import Mccfr.Simplex
import Mccfr.Info.Each

/-- A policy at every infoset: a behavioral strategy profile. -/
abbrev
  Strategy
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Info I E P]
  :
    Type _
  :=
    Each I Simplex
