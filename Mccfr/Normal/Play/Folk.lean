import Mccfr.Normal.Game.Nash
import Mccfr.Normal.Play.Average
import Mccfr.Normal.Play.Swap
import Mccfr.Normal.Play.Value
namespace Normal.Play

variable
  {Row    : Type*}
  {Col    : Type*}
  [Fintype Row]
  [Fintype Col]
  {epochs : ℕ}
  [NeZero epochs]

/-- Against the column player's average, no row strategy beats its own average value by more than its regret. -/
theorem
  expected_average_le
    (play    : Play Row Col)
    {bound   : ℝ}
    (bounded : ∀ e, play.keep.cumRegret epochs e ≤ bound)
    (row     : Simplex Row)
  :
    play.keep.game.expected row (play.flip.average epochs) ≤
    play.keep.value epochs / epochs + bound / epochs
  :=
    by
    refine row.dotProduct_le_of_forall_le fun edge => ?_
    rw [
        cfactual_average,
        Finset.expect_eq_sum_div_card,
        Finset.card_range,
      ← add_div
    ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [bounded edge, play.keep.cumRegret_eq_sum_sub_value epochs edge]

/-- Folk theorem: low regret for both seats makes their averages a near Nash equilibrium. -/
theorem
  isNash_average
    (play       : Play Row Col)
    {rowBound   : ℝ}
    {colBound   : ℝ}
    (rowBounded : ∀ e, play.keep.cumRegret epochs e ≤ rowBound)
    (colBounded : ∀ e, play.flip.cumRegret epochs e ≤ colBound)
  :
    play.game.IsNash
      ((rowBound + colBound) / epochs)
      (play.keep.average epochs)
      (play.flip.average epochs)
  :=
    by
    intro row col
    have rowBest := play.expected_average_le rowBounded row
    have colBest := play.swap.expected_average_le colBounded col
    rw [
      keep_swap,
      flip_swap,
      value_flip,
      neg_div
    ] at colBest
    rw [add_div]
    linarith

end Normal.Play
