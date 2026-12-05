import Mccfr.Trace
namespace Trace

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Recording one more epoch's strategy adds its term to a sum over the epochs. -/
theorem
  sum_range_succ_update
    {Total    : Type*}
    [AddCommMonoid Total]
    (played   : ℕ → Strategy Info)
    (epoch    : ℕ)
    (strategy : Strategy Info)
    (measure  : Strategy Info → Total)
  :
    ∑ t ∈ Finset.range (epoch + 1), measure (Function.update played epoch strategy t) =
    ∑ t ∈ Finset.range  epoch,      measure (played t) + measure strategy
  :=
    by
    rw [
      Finset.sum_range_succ,
      Function.update_self
    ]
    refine congrArg (· + measure strategy) (Finset.sum_congr rfl fun t member => ?_)
    rw [Function.update_of_ne (Finset.mem_range.mp member).ne]

end Trace
