import Mccfr.Extensive.Train
import Mccfr.Simplex.Prob
import Mccfr.Trace.Played
import Mccfr.Extensive.Weighted
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  (extensive : Extensive I)
  (sampler : Sampler I)

/-- One MCCFR epoch, recording the strategy it played as epoch `epoch`. -/
noncomputable def
  record
    (epoch : ℕ)
    (run   : Trace I)
  :
    Simplex (Trace I)
  :=
    do
    let memory ← extensive.walk sampler run.memory
    pure { memory, played := Function.update run.played epoch run.memory.current }

/-- An epoch relabels the walked memory by the history it records. -/
theorem
  record_eq_map
    (epoch : ℕ)
    (run   : Trace I)
  :
    extensive.record sampler epoch run =
    (extensive.walk sampler run.memory).map fun memory =>
      { memory, played := Function.update run.played epoch run.memory.current }
  :=
    Simplex.bind_pure_comp _ _

/-- MCCFR's runs after `epochs` epochs from empty: `learn`, with the history it played. -/
noncomputable def
  trace
    (epochs : ℕ)
  :
    Simplex (Trace I)
  :=
    match epochs with
    | 0     => pure { memory := 0, played := fun _ => Strategy.uniform }
    | t + 1 => do
      let run ← trace t
      extensive.record sampler t run

/-- A bound on one more epoch's mean from every run bounds the mean after it. -/
theorem
  mean_trace_succ_le
    {epoch   : ℕ}
    {measure : Trace I → ℝ}
    {limit   : Trace I → ℝ}
    (step    : ∀ run, (extensive.record sampler epoch run).mean measure ≤ limit run)
  :
    (extensive.trace sampler (epoch + 1)).mean measure ≤ (extensive.trace sampler epoch).mean limit
  :=
    (Simplex.mean_bind _ _ _).trans_le (Simplex.mean_mono _ fun run _ => step run)

/-- Any measure of the memory has the same mean whether or not the history is recorded. -/
theorem
  mean_trace
    (epochs  : ℕ)
    (measure : Memory I → ℝ)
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
      simp only [
        trace,
        learn,
        record_eq_map,
        Simplex.monad_bind_eq_bind,
        Simplex.mean_bind,
        Simplex.mean_map
      ]
      exact previous fun memory => (extensive.walk sampler memory).mean measure

/-- Any event of the memory is as probable whether or not the history is recorded. -/
theorem
  prob_trace
    (epochs : ℕ)
    (event  : Memory I → Prop)
  :
    (extensive.trace sampler epochs).prob (fun run => event run.memory) =
    (extensive.learn sampler epochs).prob event
  :=
    extensive.mean_trace sampler epochs ((Set.ofPred event).indicator 1)

/-- Every recorded run's memory is one `learn` can reach. -/
theorem
  memory_mem_support_learn
    (epochs : ℕ)
    {run    : Trace I}
    (drawn  : run ∈ (extensive.trace sampler epochs).support)
  :
    run.memory ∈ (extensive.learn sampler epochs).support
  :=
    by
    induction epochs generalizing run with
    | zero =>
      exact Simplex.eq_of_mem_support_pure drawn ▸ Simplex.mem_support_pure_self _
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩   := Simplex.exists_of_mem_support_bind drawn
      rw [record_eq_map] at stepped
      obtain ⟨memory, walked, recorded⟩ := Simplex.exists_of_mem_support_map stepped
      rw [← recorded]
      exact Simplex.mem_support_bind_of_mem (previous before) walked

/-- Every recorded run's weight is the strategies it played, each weighted by its own reach. -/
theorem
  weighted_trace
    (epochs : ℕ)
    {run    : Trace I}
    (drawn  : run ∈ (extensive.trace sampler epochs).support)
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
      obtain ⟨prior, before, stepped⟩   := Simplex.exists_of_mem_support_bind drawn
      rw [record_eq_map] at stepped
      obtain ⟨memory, walked, recorded⟩ := Simplex.exists_of_mem_support_map stepped
      rw [walk_eq_map] at walked
      obtain ⟨flow, _, updated⟩         := Simplex.exists_of_mem_support_map walked
      rw [
        ← recorded,
        ← updated
      ]
      intro info
      rw [
          Trace.sum_range_succ_update
            (measure := fun strategy => (1 * strategy.reach (extensive.past info)) • (strategy info).density),
        ← previous before info,
          one_mul
      ]
      rfl

end Extensive
