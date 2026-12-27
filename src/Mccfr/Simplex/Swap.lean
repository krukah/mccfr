import Mccfr.Simplex.Mean
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- Two independent draws may be averaged in either order. -/
theorem
  mean_comm
    (lottery : Simplex V)
    (other   : Simplex Other)
    (measure : V → Other → ℝ)
  :
    (lottery.mean fun v => other.mean fun w => measure v w) =
    other.mean fun w => lottery.mean fun v => measure v w
  :=
    by
    simp only [
      mean_eq_sum,
      Finsupp.sum,
      Finset.smul_sum,
      smul_comm (lottery.weights _)
    ]
    exact Finset.sum_comm

end Simplex
