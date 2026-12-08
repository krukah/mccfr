import Mccfr.Extensive.Trace
import Mccfr.Extensive.Weighted
import Mccfr.Trace.Played
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Recording one epoch adds the strategy it played, weighted by its own reach. -/
theorem
  weighted_record
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {epoch     : ℕ}
    {prior     : Trace I}
    {run       : Trace I}
    (earlier   : extensive.Weighted prior.memory prior.played epoch)
    (stepped   : run ∈ (extensive.record sampler epoch prior).support)
  :
    extensive.Weighted run.memory run.played (epoch + 1)
  :=
    by
    obtain ⟨memory, walked, recorded⟩ := Simplex.exists_of_mem_support_map stepped
    obtain ⟨flow, _, updated⟩         := Simplex.exists_of_mem_support_map walked
    rw [
      ← recorded,
      ← updated
    ]
    intro info
    rw [
        Trace.sum_range_succ_update
          (measure := fun strategy => (1 * strategy.reach (extensive.past info)) • (strategy info).density),
      ← earlier info,
        one_mul
    ]
    rfl

/-- Every recorded run's weight is the strategies it played, each weighted by its own reach. -/
theorem
  weighted_trace
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (epochs    : ℕ)
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
  :
    extensive.Weighted run.memory run.played epochs
  :=
    by
    induction epochs generalizing run with
    | zero =>
      rw [Simplex.eq_of_mem_support_pure drawn]
      intro info
      simp
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩ := Simplex.exists_of_mem_support_bind drawn
      exact extensive.weighted_record (previous before) stepped

end Extensive
