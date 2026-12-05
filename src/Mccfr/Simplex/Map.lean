import Mccfr.Simplex
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- The same draw, its value transformed by `function`. -/
noncomputable def
  map
    (function : V → Other)
    (lottery  : Simplex V)
  :
    Simplex Other
  :=
    Convexity.StdSimplex.map function lottery

end Simplex
