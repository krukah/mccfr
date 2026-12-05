import Mccfr.Normal.View.Bounded
import Mccfr.Simplex.Average
import Mccfr.Simplex.DotProduct
namespace Normal.View

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Col]

/-- Value of each row edge against `col`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (view : View Row Col)
    (col  : Simplex Col)
  :
    Weights Row
  :=
    Matrix.mulVec view col.density

/-- One edge's value: the column policy averaging that edge's payoffs. -/
theorem
  cfactual_apply
    (view : View Row Col)
    (col  : Simplex Col)
    (edge : Row)
  :
    view.cfactual col edge = col.density ⬝ᵥ view edge
  :=
    by
    exact dotProduct_comm (view edge) col.density

theorem
  cfactual_average
    (view   : View Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (cols   : ℕ → Simplex Col)
    (edge   : Row)
  :
    view.cfactual (Simplex.average epochs cols) edge =
    (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, view.cfactual (cols t) edge
  :=
    by
    simp only [
      cfactual_apply,
      Simplex.average,
      Simplex.density_mk,
      dotProduct,
      Finset.mul_sum,
      Finset.sum_mul
    ]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- Row edges' values span at most twice `bound`. -/
theorem
  diam_range_cfactual_le
    [Nonempty Row]
    {view    : View Row Col}
    {bound   : ℝ}
    (bounded : view.Bounded bound)
    (col     : Simplex Col)
  :
    Metric.diam (Set.range (view.cfactual col)) ≤ 2 * bound
  :=
    by
    refine Weights.diam_range_le_of_forall_abs_le (view.cfactual col) fun e => ?_
    rw [cfactual_apply]
    exact col.abs_dotProduct_le_of_forall_abs_le (bounded e)

end Normal.View
