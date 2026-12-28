import Mccfr.Simplex.Density
import Mccfr.Simplex.Pure
import Mccfr.Simplex.Support
namespace Simplex

variable
  {Index : Type*}
  {E     : Type*}
  [Fintype Index]
  [DecidableEq Index]
  [Fintype E]

/-- One draw from every lottery in `parts`, independently. -/
noncomputable def
  pi
    (parts : Index → Simplex E)
  :
    Simplex (Index → E)
  :=
    mk
      (fun draws => Finset.univ.prod fun i => (parts i).density (draws i))
      (fun draws => Finset.prod_nonneg fun i _ => (parts i).density_nonneg (draws i))
      (by
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
        exact Finset.prod_eq_one fun i _ => (parts i).sum_density)

variable
  (parts : Index → Simplex E)

/-- What each index draws, its own lottery can. -/
theorem
  mem_support_of_mem_support_pi
    {draws : Index → E}
    (drawn : draws ∈ (pi parts).support)
    (index : Index)
  :
    draws index ∈ (parts index).support
  :=
    Finset.prod_ne_zero_iff.mp drawn index (Finset.mem_univ index)

/-- Drawing from sure things is sure. -/
theorem
  pi_pure
    (draws : Index → E)
  :
    pi (fun index => pure (draws index)) = pure draws
  :=
    by
    classical
    refine eq_of_density_eq (funext fun other => ?_)
    simp [
      pi,
      density_pure,
      Finset.prod_ite_zero,
      funext_iff
    ]

/-- Redrawing one index moves its probability from the old draw to the new. -/
theorem
  density_mul_density_pi_update
    (index : Index)
    (draws : Index → E)
    (edge  : E)
  :
    (parts index).density (draws index) * (pi parts).density (Function.update draws index edge) =
    (parts index).density edge          * (pi parts).density draws
  :=
    by
    have others :
        ∀ i ∈ Finset.univ.erase index, Function.update draws index edge i = draws i := fun i apart =>
      Function.update_of_ne (Finset.ne_of_mem_erase apart) edge draws
    simp only [
      pi,
      density_mk,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ index),
      Function.update_self,
      Finset.prod_congr rfl fun i apart => congrArg (parts i).density (others i apart)
    ]
    ring

/-- Swap the draw at `index` for a spare one, which it hands back. -/
def
  spare
    (index : Index)
  :
    Equiv.Perm (E × (Index → E))
  :=
    Function.Involutive.toPerm (fun pair => (pair.2 index, Function.update pair.2 index pair.1)) fun pair => by simp

/-- Redrawing one index from its own lottery changes no mean: the draws are independent. -/
theorem
  mean_mean_pi_update
    (index   : Index)
    (measure : (Index → E) → ℝ)
  :
    (parts index).mean (fun edge => (pi parts).mean fun draws => measure (Function.update draws index edge)) =
    (pi parts).mean measure
  :=
    by
    calc (parts index).mean fun edge => (pi parts).mean fun draws => measure (Function.update draws index edge)
      _ = ∑ pair : E × (Index → E), (parts index).density pair.1 * (pi parts).density pair.2 *
            measure (Function.update pair.2 index pair.1) := by
        simp [mean_eq_sum_density, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      _ = ∑ pair : E × (Index → E), (parts index).density pair.1 * (pi parts).density pair.2 * measure pair.2 := by
        refine (Finset.sum_congr rfl fun pair _ => ?_).trans (Equiv.sum_comp (spare index) _)
        exact congrArg (fun chance => chance * measure (Function.update pair.2 index pair.1))
          (density_mul_density_pi_update parts index pair.2 pair.1).symm
      _ = (parts index).mean fun _ => (pi parts).mean measure := by
        simp [mean_eq_sum_density, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      _ = (pi parts).mean measure := mean_const _ _

end Simplex
