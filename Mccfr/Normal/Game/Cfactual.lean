import Mccfr.Normal.Game.Bounded
import Mccfr.Simplex.AveragedStrategy
import Mccfr.Simplex.DotProduct
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Vill]

/-- Value of `edge` against `vill`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (game : Game Hero Vill)
    (vill : Simplex Vill)
    (edge : Hero)
  :
    ℝ
  :=
    vill.density ⬝ᵥ game.payoff edge

theorem
  cfactual_averagedStrategy
    (game   : Game Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
    (vills  : ℕ → Simplex Vill)
    (edge   : Hero)
  :
    game.cfactual (Simplex.averagedStrategy epochs vills) edge
      = (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, game.cfactual (vills t) edge
  :=
    by
    simp only [
      cfactual,
      Simplex.averagedStrategy,
      dotProduct,
      Finset.mul_sum,
      Finset.sum_mul
    ]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- Two hero edges differ in value by at most twice `bound`. -/
theorem
  cfactual_sub_abs_le
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (vill    : Simplex Vill)
    (edge    : Hero)
    (edge'   : Hero)
  :
    |game.cfactual vill edge - game.cfactual vill edge'| ≤ 2 * bound
  :=
    by
    rw [
        cfactual,
        cfactual,
      ← dotProduct_sub
    ]
    exact vill.abs_dotProduct_le (bounded.abs_sub_le edge edge')

end Normal.Game
