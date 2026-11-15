import Mccfr.Lottery
namespace Lottery

variable
  {Value : Type*}
  [AddCommGroup Value]
  [Module ℝ Value]

/-- The odds-weighted average of the values. -/
noncomputable def
  expect
    (lottery : Lottery Value)
  :
    Value
  :=
    ∑ s, lottery.odds.density s • lottery.value s

end Lottery
