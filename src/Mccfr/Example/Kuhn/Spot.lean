import Style
namespace Example.Kuhn

/-- Kuhn poker's twelve infosets: a player, the card it holds (jack `0`, queen `1`, king `2`), and whether it faces
a bet. -/
structure
  Spot
  where
    player : Fin 2
    card   : Fin 3
    facing : Bool

instance
  :
    DecidableEq Spot
  :=
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ => decidable_of_iff' _ (Spot.mk.injEq _ _ _ _ _ _).to_iff

/-- Every edge of the tree: a deal of one card to each player, or an action, to pass (check or fold, `false`) or to
bet (bet or call, `true`). -/
abbrev
  Edge
  :
    Type
  :=
    Fin 3 × Fin 3 ⊕ Bool

end Example.Kuhn
