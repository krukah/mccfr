import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Equal weight on every edge: the simplex's barycenter. -/
noncomputable abbrev
  uniform
  :
    Simplex E
  :=
    Convexity.StdSimplex.barycenter

end Simplex
