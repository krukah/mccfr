import Mccfr.State.Spec.Form.Recall

/-- A game tree with perfect recall: each infoset knows its seat's past choices. Rust: `CfrGame`, `Encoding`. -/
structure
  Extensive
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  where
    game     : Form I
    past     : I → List (Choice I)
    recalled : game.Recalls past (fun _ => [])
