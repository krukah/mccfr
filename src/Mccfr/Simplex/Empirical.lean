import Mccfr.Simplex.Mean
import Mccfr.Simplex.Uniform
namespace Simplex

variable
  {V : Type*}

/-- One of the first `epochs` values, each equally likely: the empirical distribution of a run. -/
noncomputable def
  empirical
    (values : ℕ → V)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex V
  :=
    uniform.map fun t : Fin epochs => values t

/-- An empirical mean is the epochs' sum over `epochs`. -/
theorem
  mean_empirical
    (values  : ℕ → V)
    (epochs  : ℕ)
    [NeZero epochs]
    (measure : V → ℝ)
  :
    (empirical values epochs).mean measure = (∑ t ∈ Finset.range epochs, measure (values t)) / epochs
  :=
    by
    simp [
        empirical,
        mean_map,
        mean_eq_sum_density,
        density_uniform,
        Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range,
        div_eq_inv_mul
    ]

end Simplex
