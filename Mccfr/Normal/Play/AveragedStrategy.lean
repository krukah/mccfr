import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.AveragedStrategy
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The hero's value against the vill's average is the average of its values. -/
theorem
  cfactual_averagedStrategy
    (play   : Play Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
    (edge   : Hero)
  :
    play.keep.cfactual (play.flip.averagedStrategy epochs) edge
      = (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, play.keep.cfactual (play.keep.vills t) edge
  :=
    by
    exact play.toGame.keep.cfactual_averagedStrategy epochs play.vills edge

end Normal.Play
