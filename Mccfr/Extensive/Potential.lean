import Mccfr.Extensive.Train
import Mccfr.Regret.Blackwell
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Every trained memory keeps each infoset's potential below Blackwell's bound. -/
theorem
  potential_train_le
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
  :
    ∀ memory,
    (extensive.train epochs).Support memory →
    ∀ info,
    Regret.potential (memory.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs)
  :=
    by
    induction epochs with
    | zero =>
      intro memory drawn info
      rw [Lottery.support_pure drawn]
      simp [Regret.potential]
    | succ epoch previous =>
      intro memory drawn info
      obtain ⟨prior, before, stepped⟩ := Lottery.support_bind drawn
      obtain ⟨flow, sampled, updated⟩ := Lottery.support_map stepped
      have spread  := extensive.sample_sub_abs_le prior.current bounded sampled info
      have step    := Regret.potential_add_gain_le (prior.regret info) spread
      have earlier := previous prior before info
      rw [updated]
      push_cast
      calc Regret.potential (prior.regret info + Regret.gain (prior.current info) (flow info))
        _ ≤ Regret.potential (prior.regret info) + Fintype.card (Menu info) * (2 * bound) ^ 2 := step
        _ ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epoch) + Fintype.card (Menu info) * (2 * bound) ^ 2 := by
          linarith
        _ = (2 * bound) ^ 2 * (Fintype.card (Menu info) * (epoch + 1)) := by ring

end Extensive
