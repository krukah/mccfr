import Mccfr.Normal.Play.CumRegret
import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row player's total value over the first `epochs`. -/
def
  value
    (play   : Play Row Col)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, play.game.expected (play.rows t) (play.cols t)

/-- Regret is total edge value minus total policy value. -/
theorem
  cumRegret_eq_sum_sub_value
    (play   : Play Row Col)
    (epochs : ℕ)
    (edge   : Row)
  :
    play.cumRegret epochs edge =
    ∑ t ∈ Finset.range epochs, play.game.cfactual (play.cols t) edge - play.value epochs
  :=
    by
    simp only [
      cumRegret,
      Regret.cumRegret,
      Regret.gain_apply,
      value,
      Game.expected,
      Finset.sum_apply,
      Finset.sum_sub_distrib
    ]

/-- The column player's total value is the row player's, negated. -/
theorem
  value_flip
    (play   : Play Row Col)
    (epochs : ℕ)
  :
     play.flip.value epochs =
    -play.value epochs
  :=
    by
    rw [
        value,
        value,
      ← Finset.sum_neg_distrib
    ]
    exact Finset.sum_congr rfl fun t _ => play.game.expected_flip (play.rows t) (play.cols t)

end Normal.Play
