import Mccfr.Normal.Game.Regrets
import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Play.Matched
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (game : Game Row Col)
  :
    Play Row Col
  where
    game   := game
    rows t := Regret.current (game.regrets t).1
    cols t := Regret.current (game.regrets t).2

theorem
  matched_solve
    (game : Game Row Col)
  :
    game.solve.Matched
  :=
    Regret.matched_of_eq_current (fun t => (game.regrets t).1) rfl (fun _ => rfl) fun _ => rfl

theorem
  matched_flip_solve
    (game : Game Row Col)
  :
    game.solve.flip.Matched
  :=
    Regret.matched_of_eq_current (fun t => (game.regrets t).2) rfl (fun _ => rfl) fun _ => rfl

end Normal.Game
