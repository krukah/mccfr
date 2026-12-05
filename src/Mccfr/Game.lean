import Mccfr.Simplex
import Mccfr.Info.Menu

/-- A finite game tree; a leaf pays every player. Rust: `CfrGame`, unfolded from its root. -/
inductive
  Game
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  where
  | leaf   (reward : P → ℝ)
  | chance (odds   : Simplex E) (child : E         → Game I)
  | choice (info   : I)         (child : Menu info → Game I)
