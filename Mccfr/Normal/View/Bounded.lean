import Mccfr.Normal.View
namespace Normal.View

variable
  {Row : Type*}
  {Col : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (view  : View Row Col)
    (bound : ℝ)
  :
    Prop
  :=
    ∀ h v, |view.payoff h v| ≤ bound

/-- Two row edges' payoffs differ by at most twice `bound`. -/
theorem
  Bounded.abs_sub_le
    {view    : View Row Col}
    {bound   : ℝ}
    (bounded : view.Bounded bound)
    (edge    : Row)
    (edge'   : Row)
    (col     : Col)
  :
    |view.payoff edge col - view.payoff edge' col| ≤ 2 * bound
  :=
    by
    have former := abs_le.mp (bounded edge  col)
    have latter := abs_le.mp (bounded edge' col)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Normal.View
