import Mccfr.Simplex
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
    (dotProduct_le_dotProduct_of_nonneg_left (w := policy.density) (v := fun _ => bound) bounded
      policy.density_nonneg).trans_eq (policy.density_dotProduct_const bound)

/-- Averaging under a policy never falls below a bound on every edge. -/
theorem
  le_dotProduct_of_forall_le
    (policy  : Simplex E)
    {value   : Weights E}
    {bound   : ℝ}
    (bounded : ∀ e, bound ≤ value e)
  :
    bound ≤ policy.density ⬝ᵥ value
  :=
    (policy.density_dotProduct_const bound).symm.trans_le
      (dotProduct_le_dotProduct_of_nonneg_left (w := policy.density) (u := fun _ => bound) bounded
        policy.density_nonneg)

theorem
  abs_dotProduct_le_of_forall_abs_le
    (policy  : Simplex E)
    {value   : Weights E}
    {bound   : ℝ}
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    by
    have lower := policy.le_dotProduct_of_forall_le fun e => (abs_le.mp (bounded e)).1
    have upper := policy.dotProduct_le_of_forall_le fun e => (abs_le.mp (bounded e)).2
    exact abs_le.mpr ⟨lower, upper⟩

end Simplex
