import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- No edge carries more than all the mass. -/
theorem
  density_le_one
    (policy : Simplex Edge)
    (edge   : Edge)
  :
    policy.density edge ≤ 1
  :=
    by
    rw [← policy.unitary]
    exact Finset.single_le_sum (fun e _ => policy.semipos e) (Finset.mem_univ edge)

end Simplex
