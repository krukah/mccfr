import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
import Mccfr.Simplex.Density
import Mccfr.Regret.Gain
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Regret matching: play in proportion to positive regret, or uniformly when there is none. -/
noncomputable def
  current
    (regret : Weights E)
  :
    Simplex E
  :=
    if nonzero : regret⁺ ≠ 0
    then Simplex.normalize regret⁺ ((posPart_nonneg regret).lt_of_ne (Ne.symm nonzero))
    else Simplex.uniform

/-- Scaling regret matching by total positive regret recovers the positive-regret sum. -/
theorem
  sum_posPart_mul_current_dotProduct
    (value  : Weights E)
    (regret : Weights E)
  :
    (∑ e, regret⁺ e) * ((current regret).density ⬝ᵥ value) =
    regret⁺ ⬝ᵥ value
  :=
    by
    rw [current]
    split_ifs with nonzero
    · exact Simplex.sum_mul_normalize_dotProduct value regret⁺ _
    · rw [not_not.mp nonzero]
      simp

/-- Scaling an edge's regret-matching probability by total positive regret recovers its positive regret. -/
theorem
  sum_posPart_mul_current_density
    (regret : Weights E)
    (edge   : E)
  :
    (∑ e, regret⁺ e) * (current regret).density edge = regret⁺ edge
  :=
    by
    classical
    simpa only [
      dotProduct_single,
      mul_one
    ] using sum_posPart_mul_current_dotProduct (Pi.single edge 1) regret

/-- Regret matching gains nothing along positive regret. -/
theorem
  posPart_dotProduct_gain_current
    (regret         : Weights E)
    (counterfactual : Weights E)
  :
    regret⁺ ⬝ᵥ gain (current regret) counterfactual = 0
  :=
    by
    rw [
      dotProduct_gain,
      sub_eq_zero
    ]
    exact (sum_posPart_mul_current_dotProduct counterfactual regret).symm

/-- On nonnegative weights, regret matching only normalizes. -/
theorem
  current_density_mul_sum_of_nonneg
    (weights : Weights E)
    (semipos : 0 ≤ weights)
    (edge    : E)
  :
    (current weights).density edge * ∑ e, weights e = weights edge
  :=
    by
    have scaled := sum_posPart_mul_current_density weights edge
    rw [
      posPart_eq_self.mpr semipos,
      mul_comm
    ] at scaled
    exact scaled

/-- Regret matching on a policy's own probabilities plays that policy. -/
theorem
  current_density
    (policy : Simplex E)
  :
    current policy.density = policy
  :=
    by
    refine Simplex.eq_of_density_eq (funext fun edge => ?_)
    have scaled := current_density_mul_sum_of_nonneg policy.density policy.density_nonneg edge
    rw [
      policy.sum_density,
      mul_one
    ] at scaled
    exact scaled

/-- Regret matching sees only positive regret. -/
theorem
  current_congr
    {former : Weights E}
    {latter : Weights E}
    (same   : former⁺ = latter⁺)
  :
    current former = current latter
  :=
    by
    simp only [
      current,
      same
    ]

/-- Once some edge has positive regret, regret matching never takes an edge that has none. -/
theorem
  current_density_eq_zero
    (regret : Weights E)
    (edge   : E)
    (nonpos : regret edge ≤ 0)
    (live   : ∃ e, 0 < regret e)
  :
    (current regret).density edge = 0
  :=
    by
    obtain ⟨e, positive⟩ := live
    have reached := Finset.sum_pos' (fun i _ => posPart_nonneg regret i)
      ⟨e, Finset.mem_univ e, posPart_pos_iff.mpr positive⟩
    have dead    : regret⁺ edge = 0 := posPart_eq_zero.mpr nonpos
    have scaled  := sum_posPart_mul_current_density regret edge
    rw [dead] at scaled
    exact (mul_eq_zero.mp scaled).resolve_left reached.ne'

end Regret
