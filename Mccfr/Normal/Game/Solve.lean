import Mccfr.Normal.Game.Regrets
import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Matched
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]
  [Nonempty Vill]

/-- Simultaneous regret-matching self-play. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (game : Game Hero Vill)
  :
    Play Hero Vill
  where
    game    := game
    heros t := Regret.iteratedStrategy (game.regrets t).1
    vills t := Regret.iteratedStrategy (game.regrets t).2

theorem
  regrets_fst
    (game   : Game Hero Vill)
    (epochs : ℕ)
  :
    (game.regrets epochs).1 = game.solve.keep.cumRegret epochs
  :=
    by
    exact game.solve.keep.eq_cumRegret (fun t => (game.regrets t).1) rfl (fun t => rfl) epochs

theorem
  regrets_snd
    (game   : Game Hero Vill)
    (epochs : ℕ)
  :
    (game.regrets epochs).2 = game.solve.flip.cumRegret epochs
  :=
    by
    exact game.solve.flip.eq_cumRegret (fun t => (game.regrets t).2) rfl (fun t => rfl) epochs

theorem
  solve_keep_matched
    (game : Game Hero Vill)
  :
    game.solve.keep.Matched
  :=
    by
    intro epoch
    rw [← regrets_fst]
    rfl

theorem
  solve_flip_matched
    (game : Game Hero Vill)
  :
    game.solve.flip.Matched
  :=
    by
    intro epoch
    rw [← regrets_snd]
    rfl

end Normal.Game
