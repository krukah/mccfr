import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Average
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The hero's value against the vill's average is the average of its values. -/
theorem
  cfactual_average
    (play   : Play Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
    (edge   : Hero)
  :
    play.keep.cfactual (play.flip.average epochs) edge =
    (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, play.keep.cfactual (play.keep.vills t) edge
  :=
    by
    exact play.game.keep.cfactual_average epochs play.vills edge

end Normal.Play
