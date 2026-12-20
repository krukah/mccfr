import Mccfr.Extensive.DeviationGain
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- No deviation per player gains the players more than `epsilon` in total. -/
def
  IsNash
    (epsilon  : ℝ)
    (strategy : Strategy I)
  :
    Prop
  :=
    ∀ comparators, extensive.totalDeviationGain comparators strategy ≤ epsilon

end Extensive
