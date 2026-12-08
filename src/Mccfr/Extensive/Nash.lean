import Mccfr.Extensive.Gain
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- No deviation per player gains the players more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    Prop
  :=
    ∀ comparators, extensive.gains comparators strategy ≤ epsilon

end Extensive
