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
  [DecidableEq E]

/-- One walk adds at most Blackwell's per-epoch bound to each infoset's potential. -/
theorem
  contained_walk
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {epoch     : ℕ}
    {prior     : Memory I}
    {after     : Memory I}
    (earlier   : prior.Contained bound epoch)
    (walked    : after ∈ (extensive.walk prior).support)
  :
    after.Contained bound (epoch + 1)
  :=
    by
    intro info
    obtain ⟨flow, sampled, updated⟩ := Simplex.exists_of_mem_support_map walked
    have spread := extensive.diam_range_sample_le prior.current bounded sampled info
    have step   := Regret.potential_add_gain_le (prior.regret info) spread
    rw [← updated]
    push_cast
    refine step.trans ?_
    linarith [earlier info]

/-- Every trained memory keeps each infoset's potential below Blackwell's bound. -/
theorem
  contained_train
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
  :
    ∀ memory ∈ (extensive.train epochs).support, memory.Contained bound epochs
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
      exact extensive.contained_walk bounded (previous prior before) walked

end Extensive
