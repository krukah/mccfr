import Style
namespace Example.Leduc

/-- Leduc hold'em's 288 infosets: a player, how many bets this round already holds (none, a bet, or a bet and its
raise), the rank of its hole card (jack `0`, queen `1`, king `2`), and from the second round on how the first closed
and the board's rank. Player 0 opens every round, so the player and the bets name the round's play so far. The first
round closes checked through (`none`), or with a call, `some (checked, raised)`: whether player 0 checked before the
first bet, and whether that bet was raised. A suit never changes a payoff, so no infoset holds one. -/
structure
  Spot
  where
    player : Fin 2
    bets   : Fin 3
    rank   : Fin 3
    board  : Option (Option (Bool × Bool) × Fin 3)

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

/-- Every edge of the tree: a card dealt, or an action, to fold `0`, to call `1` (or check), or to raise `2` (or
bet) [Southey et al. 2005]. -/
abbrev
  Edge
  :
    Type
  :=
    Card ⊕ Fin 3

/-- Which actions a round allows after `bets` bets: a fold only facing a bet, and a raise only while the round holds
fewer than two bets. -/
abbrev
  Legal
    (bets   : Fin 3)
    (action : Fin 3)
  :
    Prop
  :=
    (action = 0 → bets ≠ 0) ∧ (action = 2 → bets ≠ 2)

end Example.Leduc
