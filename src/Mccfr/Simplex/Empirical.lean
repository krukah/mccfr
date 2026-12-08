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
    rw [
      empirical,
      mean_map,
      mean_eq_sum_density,
      Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun t => measure (values t) / epochs)
    ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [
      density_uniform,
      Fintype.card_fin,
      smul_eq_mul,
      inv_mul_eq_div
    ]

end Simplex
