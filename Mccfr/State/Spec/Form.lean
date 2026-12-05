import Mccfr.Simplex
import Mccfr.State.Information.Menu

/-- A finite zero-sum game tree; an ending pays seat 0. Rust: `CfrGame`, unfolded from its root. -/
inductive
  Form
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  where
  | ending (payoff : ℝ)
  | chance (odds   : Simplex E) (child : E         → Form I)
  | choice (info   : I)         (child : Menu info → Form I)
