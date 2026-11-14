import Mccfr.Normal.Game.Regrets
import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Play.Matched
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
    toGame  := game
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
    induction epochs with
    | zero =>
      simp [
        regrets,
        Play.cumRegret,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
          Play.cumRegret,
          Regret.cumRegret_succ,
        ← Play.cumRegret,
        ← previous
      ]
      rfl

theorem
  regrets_snd
    (game   : Game Hero Vill)
    (epochs : ℕ)
  :
    (game.regrets epochs).2 = game.solve.flip.cumRegret epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        regrets,
        Play.cumRegret,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
          Play.cumRegret,
          Regret.cumRegret_succ,
        ← Play.cumRegret,
        ← previous
      ]
      rfl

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
