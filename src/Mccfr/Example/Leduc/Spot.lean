import Style
namespace Example.Leduc

/-- Leduc hold'em's 120 infosets: a player, whether it faces a raise, the rank of its hole card (jack `0`, queen `1`,
king `2`), and from the second round on how the first closed and the board's rank. The first round closes checked
through (`none`), or with a raise called, `some checked` where `checked` says whether player 0 checked before the
raise. A suit never changes a payoff, so no infoset holds one. -/
structure
  Spot
  where
    player : Fin 2
    facing : Bool
    rank   : Fin 3
    board  : Option (Option Bool × Fin 3)

instance
  :
    DecidableEq Spot
  :=
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => decidable_of_iff' _ (Spot.mk.injEq _ _ _ _ _ _ _ _).to_iff

/-- A card of the six: a rank and one of two suits. -/
abbrev
  Card
  :
    Type
  :=
    Fin 3 × Fin 2

/-- Every edge of the tree: a card dealt, or an action, to pass (check or fold, `false`) or to bet (raise or call,
`true`). -/
abbrev
  Edge
  :
    Type
  :=
    Card ⊕ Bool

end Example.Leduc
