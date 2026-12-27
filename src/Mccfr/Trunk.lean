import Mccfr.Game

/-- The part of a finite game tree above a cut, which it comes to at one of the states `S`: what everyone holds there,
say. A leaf of the trunk is one of the game, never cut. -/
inductive
  Trunk
    (I : Type*)
    [Info I E P]
    (S : Type*)
  where
  | leaf (reward : P → ℝ)
  | roll (odds   : Simplex E) (child : E         → Trunk I S)
  | move (info   : I)         (child : Menu info → Trunk I S)
  | stop (state  : S)
