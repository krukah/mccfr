import Mccfr.Simplex.DotProduct
namespace Regret

variable
  [Fintype E]

/-- Instantaneous regret: the value of each edge over the value of `policy`, linear in the values. -/
def
  instantaneousRegret
    (policy : Simplex E)
  :
    Weights E →ₗ[ℝ] Weights E
  :=
    LinearMap.id - LinearMap.pi fun _ => dotProductBilin ℝ ℝ policy.density

theorem
  instantaneousRegret_apply
    (policy         : Simplex E)
    (counterfactual : Weights E)
    (edge           : E)
  :
    instantaneousRegret policy counterfactual edge = counterfactual edge - policy.density ⬝ᵥ counterfactual
  :=
    rfl

/-- Weighted instantaneous regrets are weighted values minus total weight times the policy's value. -/
theorem
  dotProduct_instantaneousRegret
    (weights        : Weights E)
    (policy         : Simplex E)
    (counterfactual : Weights E)
  :
    weights ⬝ᵥ instantaneousRegret policy counterfactual =
    weights ⬝ᵥ counterfactual - (∑ e, weights e) * (policy.density ⬝ᵥ counterfactual)
  :=
    by
    simp only [
      instantaneousRegret_apply,
      dotProduct,
      mul_sub,
      Finset.sum_sub_distrib,
      Finset.sum_mul
    ]

/-- A comparator's instantaneous regret against `policy` is its value minus the policy's. -/
theorem
  density_dotProduct_instantaneousRegret
    (comparator     : Simplex E)
    (policy         : Simplex E)
    (counterfactual : Weights E)
  :
    comparator.density ⬝ᵥ instantaneousRegret policy counterfactual =
    (comparator.density - policy.density) ⬝ᵥ counterfactual
  :=
    by
    rw [
      dotProduct_instantaneousRegret,
      comparator.sum_density,
      one_mul,
      sub_dotProduct
    ]

/-- An instantaneous regret never exceeds the value `range`. -/
theorem
  abs_instantaneousRegret_le
    (policy         : Simplex E)
    {counterfactual : Weights E}
    {range          : ℝ}
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
    (edge           : E)
  :
    |instantaneousRegret policy counterfactual edge| ≤ range
  :=
    by
    rw [
        instantaneousRegret_apply,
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

/-- One epoch's squared instantaneous regrets sum to at most `|E| range²`. -/
theorem
  instantaneousRegret_dotProduct_instantaneousRegret_le
    {range          : ℝ}
    {counterfactual : Weights E}
    (policy         : Simplex E)
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
  :
    instantaneousRegret policy counterfactual ⬝ᵥ instantaneousRegret policy counterfactual ≤ Fintype.card E * range ^ 2
  :=
    by
    have square := fun edge => sq_le_sq.mpr ((abs_instantaneousRegret_le policy bounded edge).trans (le_abs_self range))
    simpa [
      dotProduct,
      sq
    ] using Finset.sum_le_card_nsmul Finset.univ _ _ fun edge (_ : edge ∈ Finset.univ) => square edge

end Regret
