import Mccfr.Extensive.Train
import Mccfr.Simplex.Prob
import Mccfr.Strategy.Uniform
import Mccfr.Trace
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
  [DecidableEq E]

/-- One MCCFR epoch, recording the strategy it played as epoch `epoch`. -/
noncomputable def
  record
    (extensive : Extensive I)
    (epoch     : ℕ)
    (run       : Trace I)
  :
    Simplex (Trace I)
  :=
    (extensive.walk run.memory).map fun memory =>
      { memory, played := Function.update run.played epoch run.memory.current }

/-- MCCFR's runs after `epochs` epochs from empty: `train`, with the history it played. -/
noncomputable def
  trace
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    Simplex (Trace I)
  :=
    match epochs with
    | 0     => Simplex.pure { memory := 0, played := fun _ => Strategy.uniform }
    | t + 1 => (extensive.trace t).bind (extensive.record t)

/-- Any measure of the memory has the same mean whether or not the history is recorded. -/
theorem
  mean_trace
    (extensive : Extensive I)
    (epochs    : ℕ)
    (measure   : Memory I → ℝ)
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
        Simplex.mean_pure
      ]
    | succ epoch previous =>
      calc (extensive.trace (epoch + 1)).mean (fun run => measure run.memory)
        _ = (extensive.trace epoch).mean (fun run => (extensive.walk run.memory).mean measure) := by
          rw [
            trace,
            Simplex.mean_bind
          ]
          simp only [
            record,
            Simplex.mean_map
          ]
        _ = (extensive.train epoch).mean (fun memory => (extensive.walk memory).mean measure) :=
          previous fun memory => (extensive.walk memory).mean measure
        _ = (extensive.train (epoch + 1)).mean measure := by
          rw [
            train,
            Simplex.mean_bind
          ]

/-- Any event of the memory is as probable whether or not the history is recorded. -/
theorem
  prob_trace
    (extensive : Extensive I)
    (epochs    : ℕ)
    (event     : Memory I → Prop)
  :
    (extensive.trace epochs).prob (fun run => event run.memory) =
    (extensive.train epochs).prob event
  :=
    extensive.mean_trace epochs ((Set.ofPred event).indicator 1)

/-- Every recorded run's memory is one `train` can reach. -/
theorem
  memory_mem_support_train
    (extensive : Extensive I)
    (epochs    : ℕ)
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace epochs).support)
  :
    run.memory ∈ (extensive.train epochs).support
  :=
    by
    induction epochs generalizing run with
    | zero =>
      rw [Simplex.eq_of_mem_support_pure drawn]
      exact Simplex.mem_support_pure_self _
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩   := Simplex.exists_of_mem_support_bind drawn
      obtain ⟨memory, walked, recorded⟩ := Simplex.exists_of_mem_support_map stepped
      rw [← recorded]
      exact Simplex.mem_support_bind_of_mem (previous before) walked

end Extensive
