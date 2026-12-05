import Mccfr.Normal.Play.CumRegret
import Mccfr.Normal.Play.Matched
import Mccfr.Regret.Blackwell
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]

/-- A regret-matching row player's regret grows like `√epochs`. -/
theorem
  cumRegret_le
    (play    : Play Row Col)
    (matched : play.Matched)
    {bound   : ℝ}
    (bounded : play.game.Bounded bound)
    (epochs  : ℕ)
    (edge    : Row)
  :
    play.cumRegret epochs edge ≤ 2 * bound * √(Fintype.card Row * epochs)
  :=
    by
    have spread := fun t => Game.diam_range_cfactual_le bounded (play.cols t)
    exact Regret.cumRegret_le play.rows _ matched spread epochs edge

end Normal.Play
