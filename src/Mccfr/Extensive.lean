import Mccfr.Game.Recall

/-- A game tree with perfect recall: each infoset knows its player's past choices. Rust: `CfrGame`, `Encoding`. -/
structure
  Extensive
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  where
    game     : Game I
    past     : I → List (Choice I)
    recalled : game.Recalls past (fun _ => [])
