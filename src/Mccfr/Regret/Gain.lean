import Mccfr.Simplex.DotProduct
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Value of each edge over value of `policy`: linear in the values. -/
def
  gain
    (policy : Simplex E)
  :
    Weights E →ₗ[ℝ] Weights E
  where
    toFun counterfactual edge := counterfactual edge - policy.density ⬝ᵥ counterfactual
    map_add' former latter := by
      funext edge
      simp only [
        Pi.add_apply,
        dotProduct_add
      ]
      ring
    map_smul' scale counterfactual := by
      funext edge
      simp only [
        Pi.smul_apply,
        dotProduct_smul,
        smul_eq_mul,
        RingHom.id_apply
      ]
      ring

theorem
  gain_apply
    (policy         : Simplex E)
    (counterfactual : Weights E)
    (edge           : E)
  :
    gain policy counterfactual edge = counterfactual edge - policy.density ⬝ᵥ counterfactual
  :=
    rfl

theorem
  gain_eq_dotProduct
    (policy         : Simplex E)
    (counterfactual : Weights E)
    (edge           : E)
  :
    gain policy counterfactual edge =
    policy.density ⬝ᵥ (fun edge' => counterfactual edge - counterfactual edge')
  :=
    by
    simp only [
        gain_apply,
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
    rw [gain_eq_dotProduct]
    exact policy.abs_dotProduct_le_of_forall_abs_le fun e => (counterfactual.abs_sub_le_diam_range edge e).trans bounded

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
    calc gain policy counterfactual ⬝ᵥ gain policy counterfactual
      _ ≤ ∑ _ : E, range ^ 2 := by
        refine Finset.sum_le_sum fun edge _ => ?_
        rw [
          ← abs_mul_abs_self,
            sq
        ]
        exact mul_self_le_mul_self (abs_nonneg _) (abs_gain_le policy bounded edge)
      _ = Fintype.card E * range ^ 2 := by simp

end Regret
