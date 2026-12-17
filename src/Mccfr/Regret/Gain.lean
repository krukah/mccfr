import Mccfr.Simplex.DotProduct
namespace Regret

variable
  [Fintype E]

/-- Value of each edge over value of `policy`: linear in the values. -/
def
  gain
    (policy : Simplex E)
  :
    Weights E →ₗ[ℝ] Weights E
  :=
    LinearMap.id - LinearMap.pi fun _ => dotProductBilin ℝ ℝ policy.density

theorem
  gain_apply
    (policy         : Simplex E)
    (counterfactual : Weights E)
    (edge           : E)
  :
    gain policy counterfactual edge = counterfactual edge - policy.density ⬝ᵥ counterfactual
  :=
    rfl

/-- Weighted gains are weighted values minus total weight times the policy's value. -/
theorem
  dotProduct_gain
    (weights        : Weights E)
    (policy         : Simplex E)
    (counterfactual : Weights E)
  :
    weights ⬝ᵥ gain policy counterfactual =
    weights ⬝ᵥ counterfactual - (∑ e, weights e) * (policy.density ⬝ᵥ counterfactual)
  :=
    by
    simp only [
      gain_apply,
      dotProduct,
      mul_sub,
      Finset.sum_sub_distrib,
      Finset.sum_mul
    ]

/-- A comparator's gain over `policy` is its value minus the policy's. -/
theorem
  density_dotProduct_gain
    (comparator     : Simplex E)
    (policy         : Simplex E)
    (counterfactual : Weights E)
  :
    comparator.density ⬝ᵥ gain policy counterfactual =
    (comparator.density - policy.density) ⬝ᵥ counterfactual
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
    (policy         : Simplex E)
    {counterfactual : Weights E}
    {range          : ℝ}
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
    (edge           : E)
  :
    |gain policy counterfactual edge| ≤ range
  :=
    by
    rw [
        gain_apply,
        Simplex.density_dotProduct,
      ← policy.mean_const (counterfactual edge),
      ← map_sub,
      ← Simplex.density_dotProduct
    ]
    refine policy.abs_dotProduct_le_of_forall_abs_le fun e => ?_
    calc |counterfactual edge - counterfactual e|
      _ = dist (counterfactual edge) (counterfactual e) := (Real.dist_eq _ _).symm
      _ ≤ Metric.diam (Set.range counterfactual)        :=
        Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded ⟨edge, rfl⟩ ⟨e, rfl⟩
      _ ≤ range                                         := bounded

/-- One epoch's squared gains sum to at most `|E| range²`. -/
theorem
  gain_dotProduct_gain_le
    {range          : ℝ}
    {counterfactual : Weights E}
    (policy         : Simplex E)
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
  :
    gain policy counterfactual ⬝ᵥ gain policy counterfactual ≤ Fintype.card E * range ^ 2
  :=
    by
    have square := fun edge => sq_le_sq.mpr ((abs_gain_le policy bounded edge).trans (le_abs_self range))
    simpa [
      dotProduct,
      sq
    ] using Finset.sum_le_card_nsmul Finset.univ _ _ fun edge (_ : edge ∈ Finset.univ) => square edge

end Regret
