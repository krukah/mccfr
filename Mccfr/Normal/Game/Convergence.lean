import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Solve
import Mccfr.Normal.Play.Folk
import Mccfr.Normal.Seat.Blackwell
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Self-play regret matching reaches Nash within `O(1 / √epochs)`. -/
theorem
  isNash_solve
    (game    : Game Row Col)
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    game.IsNash
      ((2 * bound * √(Fintype.card Row * epochs) +
        2 * bound * √(Fintype.card Col * epochs)) / epochs)
      (game.solve.keep.average epochs)
      (game.solve.flip.average epochs)
  :=
    by
    have rowBounded := game.solve.keep.cumRegret_le game.matched_keep_solve bounded epochs
    have colBounded := game.solve.flip.cumRegret_le game.matched_flip_solve (Game.Bounded.flip bounded) epochs
    exact game.solve.isNash_average rowBounded colBounded

end Normal.Game
