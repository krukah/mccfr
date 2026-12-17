import Mccfr.Simplex.Support
namespace Simplex

variable
  [Fintype E]
  {value : Weights E}
  {bound : ℝ}

/-- Averaging under a policy never exceeds a bound on every edge. -/
theorem
  dotProduct_le_of_forall_le
    (policy  : Simplex E)
    (bounded : ∀ e, value e ≤ bound)
  :
    policy.density ⬝ᵥ value ≤ bound
  :=
    (policy.density_dotProduct value).trans_le (policy.mean_le_of_forall_le fun e _ => bounded e)

theorem
  abs_dotProduct_le_of_forall_abs_le
    (policy  : Simplex E)
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    by
    have upper : policy.density ⬝ᵥ value  ≤ bound :=
      policy.dotProduct_le_of_forall_le fun e => (le_abs_self _).trans (bounded e)
    have lower : policy.density ⬝ᵥ -value ≤ bound :=
      policy.dotProduct_le_of_forall_le fun e => (neg_le_abs _).trans (bounded e)
    rw [dotProduct_neg] at lower
    exact abs_le'.mpr ⟨upper, lower⟩

end Simplex
