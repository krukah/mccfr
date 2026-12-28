import Mccfr.Game
import Mccfr.Nest

/-- A finite game tree whose menus may have gained off-tree actions: at each choice the blueprint's edges lead to
`child`, and every off-tree action on offer to an `extra` game, which may leave the tree again. -/
inductive
  Sprout
    {I     : Type*}
    [Info I E P]
    {J     : Type*}
    {O     : Type*}
    (told  : J → I)
    (offer : J → Finset O)
  where
  | leaf (reward : P → ℝ)
  | roll (odds   : Simplex E) (child : E → Sprout told offer)
  | move (info   : Nest told offer)
    (child : Menu (told info) → Sprout told offer)
    (extra : { o : O // o ∈ offer info } → Sprout told offer)
