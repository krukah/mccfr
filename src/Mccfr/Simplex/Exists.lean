import Mccfr.Simplex.Support
namespace Simplex

variable
  {V : Type*}

/-- Some draw is worth at least the mean. -/
theorem
  exists_mean_le
    (lottery : Simplex V)
    (measure : V → ℝ)
  :
    ∃ value, value ∈ lottery.support ∧ lottery.mean measure ≤ measure value
  :=
    by
    have total : lottery.weights.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun empty => by simpa [empty] using Convexity.StdSimplex.total lottery
    have level :
        ∑ v ∈ lottery.weights.support, lottery.weights v * lottery.mean measure
          ≤ ∑ v ∈ lottery.weights.support, lottery.weights v * measure v := by
      refine le_of_eq ?_
      rw [← Finset.sum_mul]
      exact (congrArg (fun unit => unit * _) (Convexity.StdSimplex.total lottery)).trans
        ((one_mul _).trans (mean_eq_sum lottery measure))
    obtain ⟨value, drawn, above⟩ := Finset.exists_le_of_sum_le total level
    exact ⟨value, Finsupp.mem_support_iff.mp drawn, le_of_mul_le_mul_left above
      ((lottery.weights_nonneg value).lt_of_ne' (Finsupp.mem_support_iff.mp drawn))⟩

end Simplex
