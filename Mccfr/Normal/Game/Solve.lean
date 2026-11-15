import Mccfr.Normal.Game.Regrets
import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Matched
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (game : Game Row Col)
  :
    Play Row Col
  where
    game    := game
    rows t := Regret.current (game.regrets t).1
    cols t := Regret.current (game.regrets t).2

theorem
  regrets_fst
    (game   : Game Row Col)
    (epochs : ℕ)
  :
    (game.regrets epochs).1 = game.solve.keep.cumRegret epochs
  :=
    by
    exact game.solve.keep.eq_cumRegret (fun t => (game.regrets t).1) rfl (fun t => rfl) epochs

theorem
  regrets_snd
    (game   : Game Row Col)
    (epochs : ℕ)
  :
    (game.regrets epochs).2 = game.solve.flip.cumRegret epochs
  :=
    by
    exact game.solve.flip.eq_cumRegret (fun t => (game.regrets t).2) rfl (fun t => rfl) epochs

theorem
  solve_keep_matched
    (game : Game Row Col)
  :
    game.solve.keep.Matched
  :=
    by
    intro epoch
    rw [← regrets_fst]
    rfl

theorem
  solve_flip_matched
    (game : Game Row Col)
  :
    game.solve.flip.Matched
  :=
    by
    intro epoch
    rw [← regrets_snd]
    rfl

end Normal.Game
