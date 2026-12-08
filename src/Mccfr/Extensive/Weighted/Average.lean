import Mccfr.Extensive.Solve
import Mccfr.Extensive.Weighted
import Mccfr.Extensive.Scaled.Average
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  {extensive  : Extensive I}
  {memory     : Memory I}
  {strategies : ℕ → Strategy I}
  {epochs     : ℕ}

/-- Vanilla CFR's weight is every epoch's policy, weighted by its own reach. -/
theorem
  weighted_solve
    [DecidableEq I]
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    extensive.Weighted (extensive.solve epochs) extensive.played epochs
  :=
    fun info => by
      simp only [one_mul]
      exact (Finset.sum_range_induction _ (fun t => (extensive.solve t).weight info) rfl epochs fun _ _ => rfl).symm

end Extensive
