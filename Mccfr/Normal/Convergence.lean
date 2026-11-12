import Mccfr.Normal.Folk
import Mccfr.Normal.Solve
import Mccfr.Regret.Blackwell

namespace Normal

open Fintype
open Regret

variable {Hero Villain : Type*} [CfrEdge Hero] [CfrEdge Villain] [Nonempty Hero] [Nonempty Villain]

/-- Self-play regret matching converges: the averaged policies are a Nash equilibrium up to `O(1 / √epochs)`. -/
theorem
  nash_solve
    (payoff : Hero → Villain → ℝ)
    {bound : ℝ}
    (bounded : ∀ h v, |payoff h v| ≤ bound)
    {epochs : ℕ}
    (positive : 0 < epochs)
  :
    Nash payoff
      ((2 * bound * √(card Hero * epochs) + 2 * bound * √(card Villain * epochs)) / epochs)
      (Policy.averagedStrategy (heroes payoff) epochs positive)
      (Policy.averagedStrategy (villains payoff) epochs positive)
  :=
    by
    have flipped : ∀ v h, |flip payoff v h| ≤ bound := by
      intro villain hero
      rw [
        flip,
        abs_neg]
      exact bounded hero villain
    have heroMatched : ∀ t, heroes payoff t
        = iteratedStrategy (cumRegret (heroes payoff) (fun s => cfactual payoff (villains payoff s)) t) := by
      intro epoch
      rw [← solve_fst]
      rfl
    have villainMatched : ∀ t, villains payoff t
        = iteratedStrategy (cumRegret (villains payoff) (fun s => cfactual (flip payoff) (heroes payoff s)) t) := by
      intro epoch
      rw [← solve_snd]
      rfl
    apply nash_averagedStrategy
    · intro edge
      apply cumRegret_le _ _ heroMatched _ epochs edge
      intro epoch
      exact cfactual_sub_abs_le payoff bounded (villains payoff epoch)
    · intro edge
      apply cumRegret_le _ _ villainMatched _ epochs edge
      intro epoch
      exact cfactual_sub_abs_le (flip payoff) flipped (heroes payoff epoch)

end Normal
