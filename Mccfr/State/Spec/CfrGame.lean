import Mccfr.Simplex
import Mccfr.State.Information.Menu

/-- A finite zero-sum game tree; an ending pays seat 0. Rust: `CfrGame`, unfolded from its root. -/
inductive
  CfrGame
    (Info : Type*)
    {Edge : Type*}
    [CfrEdge Edge]
    [CfrInfo Info Edge]
  where
  | ending (payoff : ℝ)
  | chance (odds   : Simplex Edge) (child : Edge      → CfrGame Info)
  | choice (info   : Info)         (child : Menu info → CfrGame Info)
