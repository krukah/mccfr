import Mccfr.Extensive.Trace
import Mccfr.Extensive.Trace.Error
import Mccfr.Regret.CumRegret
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
  [DecidableEq I]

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
    (past      : Past I)
  :
    extensive.noise (epoch + 1)
      { memory := run.memory.update flow past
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

/-- One recorded epoch moves an edge's noise by its sampling error, under any measure. -/
theorem
  mean_record_noise
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epoch     : ℕ)
    (run       : Trace I)
    (info      : I)
    (edge      : Menu info)
    (measure   : ℝ → ℝ)
  :
    (extensive.record sampler epoch run).mean (fun after => measure (extensive.noise (epoch + 1) after info edge)) =
    (sampler run.memory.current).mean
      (fun flow => measure (extensive.noise epoch run info edge + extensive.error run.memory.current flow info edge))
  :=
    by
    simp only [
      record,
      walk,
      Simplex.mean_map,
      noise_record,
      Pi.add_apply
    ]

end Extensive
