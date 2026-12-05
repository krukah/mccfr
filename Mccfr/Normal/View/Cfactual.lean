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

/-- Two row edges differ in value by at most twice `bound`. -/
theorem
  abs_cfactual_sub_le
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
        cfactual_apply,
        cfactual_apply,
      ← dotProduct_sub
    ]
    exact col.abs_dotProduct_le_of_forall_abs_le (bounded.abs_sub_le edge edge')

end Normal.View
