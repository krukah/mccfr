import Mccfr.Normal.View.Bounded
import Mccfr.Simplex.AveragedStrategy
import Mccfr.Simplex.DotProduct
namespace Normal.View

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Vill]

/-- Value of `edge` against `vill`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (view : View Hero Vill)
    (vill : Simplex Vill)
    (edge : Hero)
  :
    ℝ
  :=
    vill.density ⬝ᵥ view.payoff edge

theorem
  cfactual_averagedStrategy
    (view   : View Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
    (vills  : ℕ → Simplex Vill)
    (edge   : Hero)
  :
    view.cfactual (Simplex.averagedStrategy epochs vills) edge
      = (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, view.cfactual (vills t) edge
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
    {view    : View Hero Vill}
    {bound   : ℝ}
    (bounded : view.Bounded bound)
    (vill    : Simplex Vill)
    (edge    : Hero)
    (edge'   : Hero)
  :
    |view.cfactual vill edge - view.cfactual vill edge'| ≤ 2 * bound
  :=
    by
    rw [
        cfactual,
        cfactual,
      ← dotProduct_sub
    ]
    exact vill.abs_dotProduct_le (bounded.abs_sub_le edge edge')

end Normal.View
