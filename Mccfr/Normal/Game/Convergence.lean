import Mccfr.Normal.Game.Solve
import Mccfr.Normal.Play.Blackwell
import Mccfr.Normal.Play.Folk
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]
  [Nonempty Vill]

/-- Self-play regret matching reaches Nash within `O(1 / √epochs)`. -/
theorem
  nash_solve
    (game    : Game Hero Vill)
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    game.Nash
      ((2 * bound * √(Fintype.card Hero * epochs) + 2 * bound * √(Fintype.card Vill * epochs)) / epochs)
      (game.solve.averagedStrategy epochs)
      (game.solve.flip.averagedStrategy epochs)
  :=
    by
    have heroRegret := game.solve.cumRegret_le game.solve_matched bounded epochs
    have villRegret := game.solve.flip.cumRegret_le game.solve_flip_matched bounded.flip epochs
    exact game.solve.nash_averagedStrategy heroRegret villRegret

end Normal.Game
