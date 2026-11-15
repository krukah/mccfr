import Mccfr.Extensive.Trace
import Mccfr.Extensive.Weighted
import Mccfr.Trace.Played
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Every recorded run's weight is the strategies it played, each weighted by its own reach. -/
theorem
  weighted_trace
    (extensive : Extensive Info)
    (epochs    : ℕ)
    {run       : Trace Info}
    (drawn     : (extensive.trace epochs).Support run)
  :
    extensive.Weighted run.memory run.played epochs
  :=
    by
    induction epochs generalizing run with
    | zero =>
      rw [Lottery.support_pure drawn]
      intro info
      simp
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩   := Lottery.support_bind drawn
      obtain ⟨memory, walked, recorded⟩ := Lottery.support_map stepped
      obtain ⟨flow, _, updated⟩         := Lottery.support_map walked
      rw [recorded, updated]
      intro info
      dsimp only
      rw [
        Trace.sum_update (measure := fun strategy => strategy.reach (extensive.past info) • (strategy info).density),
      ← previous before info
      ]
      rfl

end Extensive
