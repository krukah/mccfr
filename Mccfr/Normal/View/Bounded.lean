import Mccfr.Normal.View
namespace Normal.View

variable
  {Hero : Type*}
  {Vill : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (view  : View Hero Vill)
    (bound : ℝ)
  :
    Prop
  :=
    ∀ h v, |view.payoff h v| ≤ bound

/-- Two hero edges' payoffs differ by at most twice `bound`. -/
theorem
  Bounded.abs_sub_le
    {view    : View Hero Vill}
    {bound   : ℝ}
    (bounded : view.Bounded bound)
    (edge    : Hero)
    (edge'   : Hero)
    (vill    : Vill)
  :
    |view.payoff edge vill - view.payoff edge' vill| ≤ 2 * bound
  :=
    by
    have former := abs_le.mp (bounded edge vill)
    have latter := abs_le.mp (bounded edge' vill)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Normal.View
