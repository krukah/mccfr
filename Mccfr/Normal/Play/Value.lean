import Mccfr.Normal.Play.CumRegret
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The hero's total value over the first `epochs`. -/
def
  value
    (play   : Play Hero Vill)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, play.expectedValue (play.heros t) (play.vills t)

theorem
  value_flip
    (play   : Play Hero Vill)
    (epochs : ℕ)
  :
    play.flip.value epochs = -play.keep.value epochs
  :=
    by
    simp only [
      value,
      expectedValue_flip,
      Finset.sum_neg_distrib
    ]
    rfl

/-- Regret is total edge value minus total policy value. -/
theorem
  cumRegret_eq
    (play   : Play Hero Vill)
    (epochs : ℕ)
    (edge   : Hero)
  :
    play.cumRegret epochs edge = ∑ t ∈ Finset.range epochs, play.cfactual (play.vills t) edge - play.value epochs
  :=
    by
    simp only [
      cumRegret,
      Regret.cumRegret,
      Regret.gain,
      value,
      Game.expectedValue,
      Finset.sum_apply,
      Finset.sum_sub_distrib
    ]

end Normal.Play
