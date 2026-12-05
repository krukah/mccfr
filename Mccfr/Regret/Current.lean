import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
namespace Regret

variable
  {Edge : Type*}
  [Fintype Edge]
  [Nonempty Edge]

/-- Regret matching: play in proportion to positive regret, or uniformly when there is none. Rust:
`Profile::iterated_strategy`. -/
noncomputable def
  current
    (regret : Weights Edge)
  :
    Simplex Edge
  :=
    if nonzero : regret⁺ ≠ 0
    then Simplex.normalize regret⁺ ((posPart_nonneg regret).lt_of_ne (Ne.symm nonzero))
    else Simplex.uniform

/-- Scaling regret matching by total positive regret recovers the positive-regret sum. -/
theorem
  sum_posPart_mul_current_dotProduct
    (value  : Weights Edge)
    (regret : Weights Edge)
  :
    (∑ e, regret⁺ e) * ((current regret).density ⬝ᵥ value) =
    regret⁺ ⬝ᵥ value
  :=
    by
    unfold current
    split_ifs with nonzero
    · exact Simplex.sum_mul_normalize_dotProduct value regret⁺ _
    · rw [not_not.mp nonzero]
      simp

end Regret
