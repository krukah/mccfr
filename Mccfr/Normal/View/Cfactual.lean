import Mccfr.Normal.View.Bounded
import Mccfr.Simplex.Average
import Mccfr.Simplex.DotProduct
namespace Normal.View

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Col]

/-- Value of `edge` against `col`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (view : View Row Col)
    (col  : Simplex Col)
    (edge : Row)
  :
    ℝ
  :=
    col.density ⬝ᵥ view.payoff edge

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
      cfactual,
      Simplex.average,
      Simplex.density_mk,
      dotProduct,
      Finset.mul_sum,
      Finset.sum_mul
    ]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- Two row edges differ in value by at most twice `bound`. -/
theorem
  cfactual_sub_abs_le
    {view    : View Row Col}
    {bound   : ℝ}
    (bounded : view.Bounded bound)
    (col     : Simplex Col)
    (edge    : Row)
    (edge'   : Row)
  :
    |view.cfactual col edge - view.cfactual col edge'| ≤ 2 * bound
  :=
    by
    rw [
        cfactual,
        cfactual,
      ← dotProduct_sub
    ]
    exact col.abs_dotProduct_le (bounded.abs_sub_le edge edge')

end Normal.View
