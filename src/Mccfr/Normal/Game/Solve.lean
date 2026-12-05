import Mccfr.Normal.Game.Form
import Mccfr.Extensive.Solve
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play: each epoch's mixed strategies, as vanilla CFR plays them on the tree.
Rust: `Solver::solve`. -/
noncomputable def
  solve
    (game  : Game Row Col)
    (epoch : ℕ)
  :
    Simplex Row × Simplex Col
  :=
    (Turn.policy Turn.rows (game.extensive.played epoch),
     Turn.policy Turn.cols (game.extensive.played epoch))

end Normal.Game
