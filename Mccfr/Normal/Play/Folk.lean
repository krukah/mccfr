import Mccfr.Normal.Game.Nash
import Mccfr.Normal.Play.AveragedStrategy
import Mccfr.Normal.Play.Swap
import Mccfr.Normal.Play.Value
namespace Normal.Play

variable
  {Hero   : Type*}
  {Vill   : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  {epochs : ℕ}
  [NeZero epochs]

/-- Against the vill's average, no hero beats its own average value by more than its regret. -/
theorem
  expectedValue_averagedStrategy_le
    (play    : Play Hero Vill)
    {bound   : ℝ}
    (bounded : ∀ e, play.keep.cumRegret epochs e ≤ bound)
    (hero    : Simplex Hero)
  :
    play.keep.expectedValue hero (play.flip.averagedStrategy epochs) ≤
    play.keep.value epochs / epochs + bound / epochs
  :=
    by
    apply hero.dotProduct_le
    intro edge
    rw [
        cfactual_averagedStrategy,
      ← add_div,
        div_eq_inv_mul
    ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [bounded edge, play.keep.cumRegret_eq epochs edge]

/-- Folk theorem: low regret for both seats makes their averages a near Nash equilibrium. -/
theorem
  nash_averagedStrategy
    (play        : Play Hero Vill)
    {heroBound   : ℝ}
    {villBound   : ℝ}
    (heroBounded : ∀ e, play.keep.cumRegret epochs e ≤ heroBound)
    (villBounded : ∀ e, play.flip.cumRegret epochs e ≤ villBound)
  :
    play.game.Nash
      ((heroBound + villBound) / epochs)
      (play.keep.averagedStrategy epochs)
      (play.flip.averagedStrategy epochs)
  :=
    by
    intro hero vill
    change play.keep.expectedValue hero _ + play.flip.expectedValue vill _ ≤ _
    have heroBest := play.expectedValue_averagedStrategy_le heroBounded hero
    have villBest := play.swap.expectedValue_averagedStrategy_le villBounded vill
    rw [
      keep_swap,
      flip_swap,
      value_flip,
      neg_div
    ] at villBest
    rw [add_div]
    linarith

end Normal.Play
