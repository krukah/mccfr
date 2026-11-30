import Mccfr.State.Spec.CfrGame.Recall

/-- A game tree with perfect recall: each infoset knows its seat's past choices. Rust: `CfrGame`, `Encoding`. -/
structure
  Extensive
    (Info : Type*)
    {Edge : Type*}
    [Fintype Edge]
    [CfrInfo Info Edge]
  where
    game     : CfrGame Info
    past     : Info → List (Choice Info)
    recalled : game.Recalls past (fun _ => [])
