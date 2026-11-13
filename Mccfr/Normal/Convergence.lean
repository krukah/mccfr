import Mccfr.Normal.Folk
import Mccfr.Normal.Solve
import Mccfr.Regret.Blackwell

namespace Normal

open Fintype
open Regret

variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill] [Nonempty Hero] [Nonempty Vill]

/-- Self-play regret matching converges: the averaged policies are a Nash equilibrium up to `O(1 / √epochs)`. -/
theorem
  nash_solve
    (payoff : Hero → Vill → ℝ)
    {bound : ℝ}
    (bounded : ∀ h v, |payoff h v| ≤ bound)
    {epochs : ℕ}
    (positive : 0 < epochs)
  :
    Nash payoff
      ((2 * bound * √(card Hero * epochs) + 2 * bound * √(card Vill * epochs)) / epochs)
      (Policy.averagedStrategy (heroes payoff) epochs positive)
      (Policy.averagedStrategy (vills payoff) epochs positive)
  :=
    by
    have flipped : ∀ v h, |flip payoff v h| ≤ bound := by
      intro vill hero
      rw [
        flip,
        abs_neg]
      exact bounded hero vill
    have heroMatched : ∀ t, heroes payoff t
        = iteratedStrategy (cumRegret (heroes payoff) (fun s => cfactual payoff (vills payoff s)) t) := by
      intro epoch
      rw [← solve_fst]
      rfl
    have villMatched : ∀ t, vills payoff t
        = iteratedStrategy (cumRegret (vills payoff) (fun s => cfactual (flip payoff) (heroes payoff s)) t) := by
      intro epoch
      rw [← solve_snd]
      rfl
    apply nash_averagedStrategy
    · intro edge
      apply cumRegret_le _ _ heroMatched _ epochs edge
      intro epoch
      exact cfactual_sub_abs_le payoff bounded (vills payoff epoch)
    · intro edge
      apply cumRegret_le _ _ villMatched _ epochs edge
      intro epoch
      exact cfactual_sub_abs_le (flip payoff) flipped (heroes payoff epoch)

end Normal
