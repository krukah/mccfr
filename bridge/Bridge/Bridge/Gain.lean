import Mccfr
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Deviating to the strategy already played gains nothing. -/
theorem
  gain_self
    (extensive : Extensive I)
    (strategy  : Strategy I)
    (player    : P)
  :
    extensive.gain strategy player strategy = 0
  :=
    by
    have same : strategy.splice strategy player = strategy := by
      funext info
      simp only [
        Strategy.splice,
        ite_self
      ]
    rw [
      Extensive.gain,
      same,
      sub_self
    ]

end Bridge
