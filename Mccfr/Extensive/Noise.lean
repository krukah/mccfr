import Mccfr.Extensive.Trace
import Mccfr.Regret.CumRegret
import Mccfr.Trace.Played
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- What a sampled flow misses of the exact gains at every infoset. -/
noncomputable def
  error
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
    (flow      : Table Info)
  :
    Table Info
  :=
    fun info =>
    Regret.gain (strategy info) (extensive.flow strategy info) -
    Regret.gain (strategy info) (flow                    info)

/-- What a run's stored regret misses: the exact cumulative regret of what it played, minus the stored. -/
noncomputable def
  noise
    (extensive : Extensive Info)
    (epochs    : ℕ)
    (run       : Trace Info)
  :
    Table Info
  :=
    fun info =>
    Regret.cumRegret (fun t => run.played t info) (fun t => extensive.flow (run.played t) info) epochs -
    run.memory.regret info

/-- One recorded epoch adds its sampling error to the noise. -/
theorem
  noise_record
    (extensive : Extensive Info)
    (epoch     : ℕ)
    (run       : Trace Info)
    (flow      : Table Info)
    (reach     : Info → ℝ)
  :
    extensive.noise (epoch + 1)
      { memory := run.memory.update flow reach
        played := Function.update run.played epoch run.memory.current } =
    extensive.noise epoch run +
    extensive.error run.memory.current flow
  :=
    by
    funext info
    simp only [
      noise,
      error,
      Regret.cumRegret,
      Memory.update,
      Pi.add_apply
    ]
    rw [
      Trace.sum_range_succ_update
        (measure := fun strategy => Regret.gain (strategy info) (extensive.flow strategy info))
    ]
    abel

end Extensive
