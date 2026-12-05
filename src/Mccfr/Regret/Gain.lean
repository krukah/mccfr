import Mccfr.Simplex.DotProduct
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Value of each edge over value of `policy`: linear in the values. Rust: `Flow::gain`. -/
def
  gain
    (policy : Simplex E)
  :
    Weights E →ₗ[ℝ] Weights E
  where
    toFun cfactual edge := cfactual edge - policy.density ⬝ᵥ cfactual
    map_add' former latter := by
      funext edge
      simp only [
        Pi.add_apply,
        dotProduct_add
      ]
      ring
    map_smul' scale cfactual := by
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
    (policy   : Simplex E)
    (cfactual : Weights E)
    (edge     : E)
  :
    gain policy cfactual edge = cfactual edge - policy.density ⬝ᵥ cfactual
  :=
    rfl

theorem
  gain_eq_dotProduct
    (policy   : Simplex E)
    (cfactual : Weights E)
    (edge     : E)
  :
    gain policy cfactual edge =
    policy.density ⬝ᵥ (fun e => cfactual edge - cfactual e)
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
    (weights  : Weights E)
    (policy   : Simplex E)
    (cfactual : Weights E)
  :
    weights ⬝ᵥ gain policy cfactual =
    weights ⬝ᵥ cfactual - (∑ e, weights e) * (policy.density ⬝ᵥ cfactual)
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
    (comparator : Simplex E)
    (policy     : Simplex E)
    (cfactual   : Weights E)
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
    (policy   : Simplex E)
    {cfactual : Weights E}
    {range    : ℝ}
    (bounded  : Metric.diam (Set.range cfactual) ≤ range)
    (edge     : E)
  :
    |gain policy cfactual edge| ≤ range
  :=
    by
    rw [gain_eq_dotProduct]
    exact policy.abs_dotProduct_le_of_forall_abs_le fun e => (cfactual.abs_sub_le_diam_range edge e).trans bounded

/-- One epoch's squared gains sum to at most `|E| range²`. -/
theorem
  gain_dotProduct_gain_le
    {range    : ℝ}
    {cfactual : Weights E}
    (policy   : Simplex E)
    (bounded  : Metric.diam (Set.range cfactual) ≤ range)
  :
    gain policy cfactual ⬝ᵥ gain policy cfactual ≤ Fintype.card E * range ^ 2
  :=
    by
    calc gain policy cfactual ⬝ᵥ gain policy cfactual
      _ ≤ ∑ _ : E, range ^ 2 := by
        refine Finset.sum_le_sum fun edge _ => ?_
        rw [
          ← abs_mul_abs_self,
            sq
        ]
        exact mul_self_le_mul_self (abs_nonneg _) (abs_gain_le policy bounded edge)
      _ = Fintype.card E * range ^ 2 := by simp

end Regret
