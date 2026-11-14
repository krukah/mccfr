import Mccfr.Normal.Game.Cfactual
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The hero's mean policy over the first `epochs`. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  averagedStrategy
    (play   : Play Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Hero
  :=
    Simplex.averagedStrategy epochs play.heros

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
    exact play.toGame.cfactual_averagedStrategy epochs play.vills edge

end Normal.Play
