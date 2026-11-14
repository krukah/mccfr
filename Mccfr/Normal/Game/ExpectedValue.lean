import Mccfr.Normal.Game.Cfactual
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- Hero's payoff when both seats play. Rust: `Flow::expected_value`. -/
def
  expectedValue
    (game : Game Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    ℝ
  :=
    hero.density ⬝ᵥ game.cfactual vill

-- Exercise: `simp only [expectedValue, cfactual, flip, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`; `mul_left_comm`
theorem
  expectedValue_flip
    (game : Game Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    game.flip.expectedValue vill hero = -game.keep.expectedValue hero vill
  :=
    by
    sorry

end Normal.Game
