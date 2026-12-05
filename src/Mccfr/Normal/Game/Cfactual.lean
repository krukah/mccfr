import Mccfr.Normal.Game.Bounded
import Mccfr.Simplex.Average
import Mccfr.Simplex.DotProduct
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Col]

/-- Value of each row edge against `col`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (game : Game Row Col)
    (col  : Simplex Col)
  :
    Weights Row
  :=
    Matrix.mulVec game col.density

/-- One edge's value: the column policy averaging that edge's payoffs. -/
theorem
  cfactual_apply
    (game : Game Row Col)
    (col  : Simplex Col)
    (edge : Row)
  :
    game.cfactual col edge = col.density ⬝ᵥ game edge
  :=
    by
    exact dotProduct_comm (game edge) col.density

theorem
  cfactual_average
    (game   : Game Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (cols   : ℕ → Simplex Col)
    (edge   : Row)
  :
    game.cfactual (Simplex.average epochs cols) edge =
    (Finset.range epochs).expect fun t => game.cfactual (cols t) edge
  :=
    by
    simp only [
      cfactual_apply,
      Simplex.average,
      Simplex.density_mk,
      dotProduct,
      Finset.expect_mul,
      Finset.expect_sum_comm
    ]

/-- Row edges' values span at most twice `bound`. -/
theorem
  diam_range_cfactual_le
    [Nonempty Row]
    {game    : Game Row Col}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (col     : Simplex Col)
  :
    Metric.diam (Set.range (game.cfactual col)) ≤ 2 * bound
  :=
    by
    refine Weights.diam_range_le_of_forall_abs_le (game.cfactual col) fun e => ?_
    rw [cfactual_apply]
    exact col.abs_dotProduct_le_of_forall_abs_le (bounded e)

end Normal.Game
