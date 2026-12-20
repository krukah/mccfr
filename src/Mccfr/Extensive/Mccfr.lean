import Mccfr.Extensive.ExternalSampling
import Mccfr.Simplex.Monad
import Mccfr.Memory.Update
import Mccfr.Regret.Blackwell
import Mccfr.Memory.Contained
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)
  (sampler : Sampler I)

/-- One MCCFR epoch: sample a counterfactual table under the current strategy, then update. -/
noncomputable def
  mccfrStep
    (memory : Memory I)
  :
    Simplex (Memory I)
  :=
    do
    let table ← sampler memory.currentStrategy
    pure (memory.update table extensive.past)

/-- An epoch relabels the sampled table by the update it makes. -/
theorem
  mccfrStep_eq_map
    (memory : Memory I)
  :
    extensive.mccfrStep sampler memory =
    (sampler memory.currentStrategy).map fun table => memory.update table extensive.past
  :=
    Simplex.bind_pure_comp _ _

/-- Memory after `epochs` MCCFR epochs under `sampler`, from empty. -/
noncomputable def
  mccfr
    (epochs : ℕ)
  :
    Simplex (Memory I)
  :=
    match epochs with
    | 0     => pure 0
    | t + 1 => do
      let memory ← mccfr t
      extensive.mccfrStep sampler memory

/-- Every learned memory keeps each infoset's potential below Blackwell's bound: each walk adds at most its per-epoch
bound. -/
theorem
  contained_mccfr
    {sampler   : Sampler I}
    {bound     : ℝ}
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
  :
    ∀ memory ∈ (extensive.mccfr sampler epochs).support, memory.Contained bound epochs
  :=
    by
    induction epochs with
    | zero =>
      intro memory drawn info
      rw [Simplex.mem_support_pure.mp drawn]
      simp [Regret.potential]
    | succ epoch previous =>
      intro memory drawn info
      simp only [
        mccfr,
        mccfrStep_eq_map,
        Simplex.monad_bind_eq_bind,
        Simplex.mem_support_bind,
        Simplex.mem_support_map
      ] at drawn
      obtain ⟨prior, before, table, sampled, rfl⟩ := drawn
      have spread := diam_range_le_of_estimates estimates prior.currentStrategy sampled info
      have step   := Regret.potential_add_instantaneousRegret_le (prior.regret info) spread
      push_cast
      refine step.trans ?_
      linarith [previous prior before info]

variable
  [DecidableEq E]

/-- Memory after `epochs` MCCFR epochs from empty: `mccfr` under external sampling. -/
noncomputable def
  mccfrExternal
    (epochs : ℕ)
  :
    Simplex (Memory I)
  :=
    extensive.mccfr extensive.externalSampling epochs

end Extensive
