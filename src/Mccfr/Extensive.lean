import Mccfr.Game.Recall

/-- A game tree with perfect recall: each infoset knows its player's past choices. -/
structure
  Extensive
    (I : Type*)
    [Info I E P]
  where
    game     : Game I
    past     : InfosetPast I
    recalled : game.Recalls past (fun _ => [])
