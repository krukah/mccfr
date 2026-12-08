import Mccfr.Simplex.Support
namespace Simplex

variable
  {E : Type*}
  [Fintype E]

/-- Averaging under a policy never exceeds a bound on every edge. -/
theorem
  dotProduct_le_of_forall_le
    (policy  : Simplex E)
    {value   : Weights E}
    {bound   : ℝ}
    (bounded : ∀ e, value e ≤ bound)
  :
    policy.density ⬝ᵥ value ≤ bound
  :=
    (policy.density_dotProduct value).trans_le (policy.mean_le_of_forall_le fun e _ => bounded e)

theorem
  abs_dotProduct_le_of_forall_abs_le
    (policy  : Simplex E)
    {value   : Weights E}
    {bound   : ℝ}
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    abs_le'.mpr
      ⟨policy.dotProduct_le_of_forall_le fun e => (le_abs_self _).trans (bounded e),
        (dotProduct_neg _ _).symm.trans_le
          (policy.dotProduct_le_of_forall_le fun e => (neg_le_abs _).trans (bounded e))⟩

end Simplex
