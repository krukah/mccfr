import Mccfr.Extensive.Estimates
import Mccfr.Regret.InstantaneousRegret
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)
  {sampler : Sampler I}
  {bound : ℝ}

/-- What a sampled table misses of the exact instantaneous regrets at every infoset. -/
noncomputable def
  error
    (strategy : Strategy I)
    (table    : Table I)
  :
    Table I
  :=
    fun info =>
    Regret.instantaneousRegret (strategy info) (extensive.counterfactualTable strategy info) -
    Regret.instantaneousRegret (strategy info) (table                                  info)

/-- Unbiased sampling: the sampling error is zero on average. -/
theorem
  mean_error_eq_zero
    (estimates : extensive.Estimates bound sampler)
    (strategy  : Strategy I)
    (info      : I)
    (edge      : Menu info)
  :
    (sampler strategy).mean (fun table => extensive.error strategy table info edge) = 0
  :=
    by
    have linear :
        IsLinearMap ℝ fun table : Table I => Regret.instantaneousRegret (strategy info) (table info) edge :=
      ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    simp only [
      error,
      Pi.sub_apply
    ]
    rw [
      ← Pi.sub_def,
      map_sub,
      Simplex.mean_const,
      Simplex.mean_of_isLinearMap linear,
      estimates.mean_eq_counterfactualTable,
      sub_self
    ]

/-- Every sampled table misses each exact instantaneous regret by at most four times the reward bound. -/
theorem
  abs_error_le
    (strategy  : Strategy I)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    {table     : Table I}
    (drawn     : table ∈ (sampler strategy).support)
    (info      : I)
    (edge      : Menu info)
  :
    |extensive.error strategy table info edge| ≤ 4 * bound
  :=
    by
    calc |extensive.error strategy table info edge|
      _ ≤ |Regret.instantaneousRegret (strategy info) (extensive.counterfactualTable strategy info) edge| +
          |Regret.instantaneousRegret (strategy info) (table                                  info) edge| := abs_sub _ _
      _ ≤ 2 * bound + 2 * bound                                                             :=
        add_le_add
          (Regret.abs_instantaneousRegret_le (strategy info)
            (extensive.diam_range_counterfactualTable_le strategy bounded info) edge)
          (Regret.abs_instantaneousRegret_le (strategy info)
            (diam_range_le_of_estimates estimates strategy drawn info) edge)
      _ = 4 * bound                                                                         := by ring

end Extensive
