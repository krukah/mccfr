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

/-- Two infosets are the same when their three parts are. -/
theorem
  Spot.ext
    {former : Spot}
    {latter : Spot}
    (player : former.player = latter.player)
    (card   : former.card   = latter.card)
    (facing : former.facing = latter.facing)
  :
    former = latter
  :=
    match former, latter, player, card, facing with
    | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

instance
  :
    DecidableEq Spot
  :=
    fun former latter =>
      decidable_of_iff
        (former.player = latter.player ∧ former.card = latter.card ∧ former.facing = latter.facing)
        ⟨fun same => Spot.ext same.1 same.2.1 same.2.2, fun same => same ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Every edge of the tree: a deal of one card to each player, or an action, to pass (check or fold, `false`) or to
bet (bet or call, `true`). -/
abbrev
  Edge
  :
    Type
  :=
    Fin 3 × Fin 3 ⊕ Bool

end Example.Kuhn
