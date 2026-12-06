import Mccfr.Extensive.Plus
import Mccfr.Extensive.Scaled
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]

/-- CFR+'s weight is every epoch's policy, weighted by its epoch's weight and its own reach. -/
theorem
  scaled_plus
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epochs    : ℕ)
  :
    extensive.Scaled (extensive.plus weights epochs) (extensive.plusPlayed weights) weights epochs
  :=
    fun info =>
      (Finset.sum_range_induction _ (fun t => (extensive.plus weights t).weight info) rfl epochs fun _ _ => rfl).symm

end Extensive
