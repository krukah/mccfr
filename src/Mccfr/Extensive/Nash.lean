import Mccfr.Extensive.Gain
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
    ∀ comparators, extensive.gains comparators strategy ≤ epsilon

end Extensive
