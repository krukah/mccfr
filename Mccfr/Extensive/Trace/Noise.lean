import Mccfr.Extensive.Trace
import Mccfr.Regret.CumRegret
import Mccfr.Trace.Played
namespace Extensive

universe u v

variable
  {I : Type u}
  {E : Type v}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- What a sampled flow misses of the exact gains at every infoset. -/
noncomputable def
  error
    (extensive : Extensive I)
    (strategy  : Strategy I)
    (flow      : Table I)
  :
    Table I
  :=
    fun info =>
    Regret.gain (strategy info) (extensive.flow strategy info) -
    Regret.gain (strategy info) (flow                    info)

/-- What a run's stored regret misses: the exact cumulative regret of what it played, minus the stored. -/
noncomputable def
  noise
    (extensive : Extensive I)
    (epochs    : ℕ)
    (run       : Trace I)
  :
    Table I
  :=
    fun info =>
    Regret.cumRegret (fun t => run.played t info) (fun t => extensive.flow (run.played t) info) epochs -
    run.memory.regret info

/-- One recorded epoch adds its sampling error to the noise. -/
theorem
  noise_record
    (extensive : Extensive I)
    (epoch     : ℕ)
    (run       : Trace I)
    (flow      : Table I)
    (reach     : I → ℝ)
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
