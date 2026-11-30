import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Average
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row player's value against the column player's average is the average of its values. -/
theorem
  cfactual_average
    (play   : Play Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (edge   : Row)
  :
    play.keep.view.cfactual (play.flip.average epochs) edge =
    (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, play.keep.view.cfactual (play.keep.cols t) edge
  :=
    by
    exact play.game.keep.cfactual_average epochs play.cols edge

end Normal.Play
