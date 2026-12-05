import Mccfr.Simplex.DotProduct
namespace Regret

variable
  {Edge : Type*}
  [Fintype Edge]

/-- Value of `edge` over value of `policy`. Rust: `Flow::gain`. -/
def
  gain
    (policy   : Simplex Edge)
    (cfactual : Weights Edge)
    (edge     : Edge)
  :
    ℝ
  :=
    cfactual edge - policy.density ⬝ᵥ cfactual

theorem
  gain_eq_dotProduct
    (policy   : Simplex Edge)
    (cfactual : Weights Edge)
    (edge     : Edge)
  :
    gain policy cfactual edge =
    policy.density ⬝ᵥ (fun e => cfactual edge - cfactual e)
  :=
    by
    simp only [
        gain,
        dotProduct,
        mul_sub,
        Finset.sum_sub_distrib,
      ← Finset.sum_mul,
        policy.sum_density,
        one_mul
    ]

/-- Weighted gains are weighted values minus total weight times the policy's value. -/
theorem
  dotProduct_gain
    (weights  : Weights Edge)
    (policy   : Simplex Edge)
    (cfactual : Weights Edge)
  :
    weights ⬝ᵥ gain policy cfactual =
    weights ⬝ᵥ cfactual - (∑ e, weights e) * (policy.density ⬝ᵥ cfactual)
  :=
    by
    simp only [
      gain,
      dotProduct,
      mul_sub,
      Finset.sum_sub_distrib,
      Finset.sum_mul
    ]

/-- A comparator's gain over `policy` is its value minus the policy's. -/
theorem
  density_dotProduct_gain
    (comparator : Simplex Edge)
    (policy     : Simplex Edge)
    (cfactual   : Weights Edge)
  :
    comparator.density ⬝ᵥ gain policy cfactual =
    (comparator.density - policy.density) ⬝ᵥ cfactual
  :=
    by
    rw [
      dotProduct_gain,
      comparator.sum_density,
      one_mul,
      sub_dotProduct
    ]

/-- A gain never exceeds the value `range`. -/
theorem
  abs_gain_le
    (policy   : Simplex Edge)
    {cfactual : Weights Edge}
    {range    : ℝ}
    (bounded  : ∀ e e', |cfactual e - cfactual e'| ≤ range)
    (edge     : Edge)
  :
    |gain policy cfactual edge| ≤ range
  :=
    by
    rw [gain_eq_dotProduct]
    exact policy.abs_dotProduct_le_of_forall_abs_le (bounded edge)

/-- One epoch's squared gains sum to at most `|Edge| range²`. -/
theorem
  gain_dotProduct_gain_le
    {range    : ℝ}
    {cfactual : Weights Edge}
    (policy   : Simplex Edge)
    (bounded  : ∀ e e', |cfactual e - cfactual e'| ≤ range)
  :
    gain policy cfactual ⬝ᵥ gain policy cfactual ≤ Fintype.card Edge * range ^ 2
  :=
    by
    calc gain policy cfactual ⬝ᵥ gain policy cfactual
      _ ≤ ∑ _ : Edge, range ^ 2 := by
        apply Finset.sum_le_sum
        intro edge _
        rw [
          ← abs_mul_abs_self,
            sq
        ]
        exact mul_self_le_mul_self (abs_nonneg _) (abs_gain_le policy bounded edge)
      _ = Fintype.card Edge * range ^ 2 := by simp

end Regret
