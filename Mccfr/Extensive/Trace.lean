import Mccfr.Extensive.Train
import Mccfr.Strategy.Uniform
import Mccfr.Trace
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- One MCCFR epoch, recording the strategy it played as epoch `epoch`. -/
noncomputable def
  record
    (extensive : Extensive Info)
    (epoch     : ℕ)
    (run       : Trace Info)
  :
    Lottery (Trace Info)
  :=
    (extensive.walk run.memory).map fun memory =>
      { memory, played := Function.update run.played epoch run.memory.current }

/-- MCCFR's runs after `epochs` epochs from empty: `train`, with the history it played. -/
noncomputable def
  trace
    (extensive : Extensive Info)
    (epochs    : ℕ)
  :
    Lottery (Trace Info)
  :=
    match epochs with
    | 0     => Lottery.pure { memory := { regret := 0, weight := 0 }, played := fun _ => Strategy.uniform }
    | t + 1 => (extensive.trace t).bind (extensive.record t)

/-- Any measure of the memory has the same mean whether or not the history is recorded. -/
theorem
  mean_trace
    (extensive : Extensive Info)
    (epochs    : ℕ)
    (measure   : Memory Info → ℝ)
  :
    (extensive.trace epochs).mean (fun run => measure run.memory) =
    (extensive.train epochs).mean measure
  :=
    by
    induction epochs generalizing measure with
    | zero =>
      simp [
        trace,
        train,
        Lottery.mean_pure
      ]
    | succ epoch previous =>
      calc (extensive.trace (epoch + 1)).mean (fun run => measure run.memory)
        _ = (extensive.trace epoch).mean (fun run => (extensive.walk run.memory).mean measure) := by
          rw [
            trace,
            Lottery.mean_bind
          ]
          simp only [
            record,
            Lottery.mean_map
          ]
        _ = (extensive.train epoch).mean (fun memory => (extensive.walk memory).mean measure) :=
          previous fun memory => (extensive.walk memory).mean measure
        _ = (extensive.train (epoch + 1)).mean measure := by
          rw [
            train,
            Lottery.mean_bind
          ]

/-- Every recorded run's memory is one `train` can reach. -/
theorem
  memory_mem_support_train
    (extensive : Extensive Info)
    (epochs    : ℕ)
    {run       : Trace Info}
    (drawn     : run ∈ (extensive.trace epochs).support)
  :
    run.memory ∈ (extensive.train epochs).support
  :=
    by
    induction epochs generalizing run with
    | zero =>
      rw [Lottery.eq_of_mem_support_pure drawn]
      exact Lottery.mem_support_pure_self _
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩   := Lottery.exists_of_mem_support_bind drawn
      obtain ⟨memory, walked, recorded⟩ := Lottery.exists_of_mem_support_map stepped
      rw [recorded]
      exact Lottery.mem_support_bind_of_mem (previous before) walked

end Extensive
