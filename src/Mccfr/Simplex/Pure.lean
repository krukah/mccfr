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

/-- All the mass sits on `value`. -/
theorem
  density_pure
    [DecidableEq V]
    (value : V)
    (other : V)
  :
    (pure value).density other = if value = other then 1 else 0
  :=
    by
    simp [
      pure,
      density,
      Finsupp.single_apply
    ]

end Simplex
