import Mccfr.Extensive.Trace
import Mccfr.Extensive.Weighted
import Mccfr.Trace.Played
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Recording one epoch adds the strategy it played, weighted by its own reach. -/
theorem
  weighted_record
    (extensive : Extensive Info)
    {epoch     : ℕ}
    {prior     : Trace Info}
    {run       : Trace Info}
    (earlier   : extensive.Weighted prior.memory prior.played epoch)
    (stepped   : run ∈ (extensive.record epoch prior).support)
  :
    extensive.Weighted run.memory run.played (epoch + 1)
  :=
    by
    obtain ⟨memory, walked, recorded⟩ := Lottery.exists_of_mem_support_map stepped
    obtain ⟨flow, _, updated⟩         := Lottery.exists_of_mem_support_map walked
    rw [
      recorded,
      updated
    ]
    intro info
    dsimp only
    rw [
        Trace.sum_range_succ_update
          (measure := fun strategy => strategy.reach (extensive.past info) • (strategy info).density),
      ← earlier info
    ]
    rfl

/-- Every recorded run's weight is the strategies it played, each weighted by its own reach. -/
theorem
  weighted_trace
    (extensive : Extensive Info)
    (epochs    : ℕ)
    {run       : Trace Info}
    (drawn     : run ∈ (extensive.trace epochs).support)
  :
    extensive.Weighted run.memory run.played epochs
  :=
    by
    induction epochs generalizing run with
    | zero =>
      rw [Lottery.eq_of_mem_support_pure drawn]
      intro info
      simp
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩ := Lottery.exists_of_mem_support_bind drawn
      exact extensive.weighted_record (previous before) stepped

end Extensive
