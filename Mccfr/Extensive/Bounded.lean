import Mccfr.Extensive.Solve
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- Every epoch's counterfactual values at an infoset lie within `range` of each other. -/
def
  Bounded
    (extensive : Extensive Info)
    (range     : ℝ)
  :
    Prop
  :=
    ∀ t info a a',
    |extensive.flow (extensive.current t) info a - extensive.flow (extensive.current t) info a'| ≤ range

end Extensive
