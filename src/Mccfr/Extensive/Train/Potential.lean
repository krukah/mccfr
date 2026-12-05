import Mccfr.Extensive.Train
import Mccfr.Regret.Blackwell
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
  potential_walk_le
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {epoch     : ℕ}
    {prior     : Memory I}
    {after     : Memory I}
    (earlier   : ∀ info,
      Regret.potential (prior.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epoch))
    (walked    : after ∈ (extensive.walk prior).support)
    (info      : I)
  :
    Regret.potential (after.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * (epoch + 1))
  :=
    by
    obtain ⟨flow, sampled, updated⟩ := Simplex.exists_of_mem_support_map walked
    have spread := extensive.diam_range_sample_le prior.current bounded sampled info
    have step   := Regret.potential_add_gain_le (prior.regret info) spread
    rw [← updated]
    refine step.trans ?_
    linarith [earlier info]

/-- Every trained memory keeps each infoset's potential below Blackwell's bound. -/
theorem
  potential_train_le
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
  :
    ∀ memory,
    memory ∈ (extensive.train epochs).support →
    ∀ info,
    Regret.potential (memory.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs)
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
      push_cast
      exact extensive.potential_walk_le bounded (previous prior before) walked

end Extensive
