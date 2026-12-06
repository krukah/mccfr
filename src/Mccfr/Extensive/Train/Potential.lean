import Mccfr.Extensive.Train
import Mccfr.Regret.Blackwell
import Mccfr.Memory.Contained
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

/-- One walk adds at most Blackwell's per-epoch bound to each infoset's potential. -/
theorem
  contained_walk
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (samples   : extensive.Samples bound sampler)
    {epoch     : ℕ}
    {prior     : Memory I}
    {after     : Memory I}
    (earlier   : prior.Contained bound epoch)
    (walked    : after ∈ (extensive.walk sampler prior).support)
  :
    after.Contained bound (epoch + 1)
  :=
    by
    intro info
    obtain ⟨flow, sampled, updated⟩ := Simplex.exists_of_mem_support_map walked
    have spread := diam_range_le_of_samples samples prior.current sampled info
    have step   := Regret.potential_add_gain_le (prior.regret info) spread
    rw [← updated]
    push_cast
    refine step.trans ?_
    linarith [earlier info]

/-- Every learned memory keeps each infoset's potential below Blackwell's bound. -/
theorem
  contained_learn
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
  :
    ∀ memory ∈ (extensive.learn sampler epochs).support, memory.Contained bound epochs
  :=
    by
    induction epochs with
    | zero =>
      intro memory drawn info
      rw [Simplex.eq_of_mem_support_pure drawn]
      simp [Regret.potential]
    | succ epoch previous =>
      intro memory drawn
      obtain ⟨prior, before, walked⟩ := Simplex.exists_of_mem_support_bind drawn
      exact extensive.contained_walk samples (previous prior before) walked

end Extensive
