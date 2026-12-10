import Mccfr.Info.Menu

/-- A coarse-graining of one game's infosets into another's: each infoset goes to one with the same player, and each
edge on its menu to an edge on the image's menu, so a play of the first game is read as a play of the second. -/
structure
  Chart
    (I : Type*)
    (J : Type*)
    {E : Type*}
    {F : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype F]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Info J F P]
  where
    map        : I → J
    player_map : ∀ info, Info.player (map info) = Info.player info
    edge       : ∀ info, Menu info → Menu (map info)
