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
    rw [
      density,
      weights_bind,
      Finsupp.sum_fintype _ _ fun e => zero_smul ℝ (next e).weights,
      Finsupp.finsetSum_apply,
      Finset.expect_eq_sum_div_card,
      Finset.sum_div
    ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [
      Finsupp.smul_apply,
      Convexity.StdSimplex.weights_barycenter_apply,
      smul_eq_mul,
      Finset.card_univ,
      inv_mul_eq_div
    ]
    rfl

end Simplex
