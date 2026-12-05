import Mccfr.Trace
namespace Trace

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Recording one more epoch's strategy adds its term to a sum over the epochs. -/
theorem
  sum_range_succ_update
    {Total    : Type*}
    [AddCommMonoid Total]
    (played   : ℕ → Strategy I)
    (epoch    : ℕ)
    (strategy : Strategy I)
    (measure  : Strategy I → Total)
  :
    ∑ t ∈ Finset.range (epoch + 1), measure (Function.update played epoch strategy t) =
    ∑ t ∈ Finset.range  epoch,      measure (played t) + measure strategy
  :=
    by
    rw [
      Finset.sum_range_succ,
      Function.update_self
    ]
    refine congrArg (fun total => total + measure strategy) (Finset.sum_congr rfl fun t member => ?_)
    rw [Function.update_of_ne (Finset.mem_range.mp member).ne]

end Trace
