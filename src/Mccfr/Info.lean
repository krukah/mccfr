import Mathlib
import Style

/-- What a player knows when it acts: its menu of edges, and which player it is. -/
class
  Info
    (I : Type*)
    (E : outParam Type*)
    (P : outParam Type*)
  where
    [edges   : Fintype E]
    [players : Fintype P]
    [decide  : DecidableEq P]
    menu     : I → Finset E
    player   : I → P
    nonempty : ∀ info, (menu info).Nonempty

attribute [instance_reducible, instance low] Info.edges Info.players Info.decide
