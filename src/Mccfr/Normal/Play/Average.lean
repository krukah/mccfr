import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Game.Cfactual
import Mccfr.Simplex.Average
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row player's mean policy over the first `epochs`. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (play   : Play Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Row
  :=
    Simplex.average epochs play.rows

/-- The row player's value against the column player's average is the average of its values. -/
theorem
  cfactual_average
    (play   : Play Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (edge   : Row)
  :
    play.game.cfactual (play.flip.average epochs) edge =
    (Finset.range epochs).expect fun t => play.game.cfactual (play.cols t) edge
  :=
    play.game.cfactual_average epochs play.cols edge

end Normal.Play
