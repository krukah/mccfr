import Mccfr.Simplex
namespace Simplex

variable
  {V : Type*}

/-- No randomness: always `value`. -/
noncomputable def
  pure
    (value : V)
  :
    Simplex V
  :=
    Convexity.StdSimplex.single value

end Simplex
