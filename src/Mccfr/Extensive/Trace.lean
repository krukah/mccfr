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

/-- One MCCFR epoch, recording the strategy it played as epoch `epoch`. -/
noncomputable def
  record
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epoch     : ℕ)
    (run       : Trace I)
  :
    Simplex (Trace I)
  :=
    (extensive.walk sampler run.memory).map fun memory =>
      { memory, played := Function.update run.played epoch run.memory.current }

/-- MCCFR's runs after `epochs` epochs from empty: `learn`, with the history it played. -/
noncomputable def
  trace
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epochs    : ℕ)
  :
    Simplex (Trace I)
  :=
    match epochs with
    | 0     => Simplex.pure { memory := 0, played := fun _ => Strategy.uniform }
    | t + 1 => (extensive.trace sampler t).bind (extensive.record sampler t)

/-- A mean after one more epoch is the mean, over the runs so far, of that epoch's mean. -/
theorem
  mean_trace_succ
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epoch     : ℕ)
    (measure   : Trace I → ℝ)
  :
    (extensive.trace sampler (epoch + 1)).mean measure =
    (extensive.trace sampler epoch).mean (fun run => (extensive.record sampler epoch run).mean measure)
  :=
    by
    rw [
      trace,
      Simplex.mean_bind
    ]

/-- A bound on one more epoch's mean from every run bounds the mean after it. -/
theorem
  mean_trace_succ_le
    (extensive : Extensive I)
    (sampler   : Sampler I)
    {epoch     : ℕ}
    {measure   : Trace I → ℝ}
    {limit     : Trace I → ℝ}
    (step      : ∀ run, (extensive.record sampler epoch run).mean measure ≤ limit run)
  :
    (extensive.trace sampler (epoch + 1)).mean measure ≤ (extensive.trace sampler epoch).mean limit
  :=
    (extensive.mean_trace_succ sampler epoch measure).trans_le (Simplex.mean_mono _ fun run _ => step run)

/-- Any measure of the memory has the same mean whether or not the history is recorded. -/
theorem
  mean_trace
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epochs    : ℕ)
    (measure   : Memory I → ℝ)
  :
    (extensive.trace sampler epochs).mean (fun run => measure run.memory) =
    (extensive.learn sampler epochs).mean measure
  :=
    by
    induction epochs generalizing measure with
    | zero =>
      simp [
        trace,
        learn,
        Simplex.mean_pure
      ]
    | succ epoch previous =>
      calc (extensive.trace sampler (epoch + 1)).mean (fun run => measure run.memory)
        _ = (extensive.trace sampler epoch).mean (fun run => (extensive.walk sampler run.memory).mean measure) := by
          rw [mean_trace_succ]
          simp only [
            record,
            Simplex.mean_map
          ]
        _ = (extensive.learn sampler epoch).mean (fun memory => (extensive.walk sampler memory).mean measure) :=
          previous fun memory => (extensive.walk sampler memory).mean measure
        _ = (extensive.learn sampler (epoch + 1)).mean measure := by
          rw [
            learn,
            Simplex.mean_bind
          ]

/-- Any event of the memory is as probable whether or not the history is recorded. -/
theorem
  prob_trace
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epochs    : ℕ)
    (event     : Memory I → Prop)
  :
    (extensive.trace sampler epochs).prob (fun run => event run.memory) =
    (extensive.learn sampler epochs).prob event
  :=
    extensive.mean_trace sampler epochs ((Set.ofPred event).indicator 1)

/-- Every recorded run's memory is one `learn` can reach. -/
theorem
  memory_mem_support_learn
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epochs    : ℕ)
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
  :
    run.memory ∈ (extensive.learn sampler epochs).support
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
