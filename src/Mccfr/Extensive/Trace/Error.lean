import Mccfr.Extensive.Samples
import Mccfr.Regret.Gain
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)
  {sampler : Sampler I}
  {bound : ℝ}

/-- What a sampled flow misses of the exact gains at every infoset. -/
noncomputable def
  error
    (strategy : Strategy I)
    (flow     : Table I)
  :
    Table I
  :=
    fun info =>
    Regret.gain (strategy info) (extensive.flow strategy info) -
    Regret.gain (strategy info) (flow                    info)

/-- Unbiased sampling: the sampling error is zero on average. -/
theorem
  mean_error_eq_zero
    (samples  : extensive.Samples bound sampler)
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
  :
    (sampler strategy).mean (fun flow => extensive.error strategy flow info edge) = 0
  :=
    by
    have linear :
        IsLinearMap ℝ fun flow : Table I => Regret.gain (strategy info) (flow info) edge :=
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
      samples.mean_eq_flow,
      sub_self
    ]

/-- Every sampled flow misses each exact gain by at most four times the reward bound. -/
theorem
  abs_error_le
    (strategy : Strategy I)
    (bounded  : extensive.game.Bounded bound)
    (samples  : extensive.Samples bound sampler)
    {flow     : Table I}
    (drawn    : flow ∈ (sampler strategy).support)
    (info     : I)
    (edge     : Menu info)
  :
    |extensive.error strategy flow info edge| ≤ 4 * bound
  :=
    by
    calc |extensive.error strategy flow info edge|
      _ ≤ |Regret.gain (strategy info) (extensive.flow strategy info) edge| +
          |Regret.gain (strategy info) (flow                    info) edge| := abs_sub _ _
      _ ≤ 2 * bound + 2 * bound                                              :=
        add_le_add
          (Regret.abs_gain_le (strategy info) (extensive.diam_range_flow_le strategy bounded info) edge)
          (Regret.abs_gain_le (strategy info) (diam_range_le_of_samples samples strategy drawn info) edge)
      _ = 4 * bound                                                          := by ring

end Extensive
