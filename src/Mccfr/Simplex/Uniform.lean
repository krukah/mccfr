import Mccfr.Simplex.Bind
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

/-- Every edge carries one share in `Fintype.card E`. -/
theorem
  density_uniform
    (e : E)
  :
    (uniform : Simplex E).density e = (Fintype.card E : ℝ)⁻¹
  :=
    Convexity.StdSimplex.weights_barycenter_apply e

/-- Drawing an edge uniformly, then from its lottery, gives each value its average probability. -/
theorem
  density_uniform_bind
    {V    : Type*}
    (next : E → Simplex V)
    (v    : V)
  :
    (uniform.bind next).density v = Finset.univ.expect fun e => (next e).density v
  :=
    by
    simp [
      density,
      weights_bind,
      Finsupp.sum_fintype,
      Finset.expect_eq_sum_div_card,
      Finset.mul_sum,
      div_eq_inv_mul,
      Convexity.StdSimplex.weights_barycenter_apply
    ]

end Simplex
