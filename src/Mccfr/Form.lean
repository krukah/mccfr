import Mccfr.Simplex
import Mccfr.Info.Menu

/-- A finite game tree; an ending pays every player. Rust: `CfrGame`, unfolded from its root. -/
inductive
  Form
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  where
  | ending (payoff : P → ℝ)
  | chance (odds   : Simplex E) (child : E         → Form I)
  | choice (info   : I)         (child : Menu info → Form I)
