import Mccfr.Normal.Game.ExpectedValue
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- No pair of deviations gains more than `epsilon`. -/
def
  Nash
    (game    : Game Hero Vill)
    (epsilon : ℝ)
    (hero    : Simplex Hero)
    (vill    : Simplex Vill)
  :
    Prop
  :=
    ∀ h v, game.expectedValue h vill - game.expectedValue hero v ≤ epsilon

end Normal.Game
