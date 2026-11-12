import Mccfr.Normal.Cfactual
import Mccfr.Normal.Flip
import Mccfr.Regret.CumRegret
import Mccfr.Regret.IteratedStrategy

namespace Normal

open Regret

variable {Hero Villain : Type*} [CfrEdge Hero] [CfrEdge Villain] [Nonempty Hero] [Nonempty Villain]

/-- Both seats' cumulative regrets after `epochs` rounds of simultaneous regret matching. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (payoff : Hero → Villain → ℝ)
  :
    ℕ → (Hero → ℝ) × (Villain → ℝ)
  | 0 =>
    (0, 0)
  | t + 1 =>
    let regret := solve payoff t
    let hero := iteratedStrategy regret.1
    let villain := iteratedStrategy regret.2
    (regret.1 + gain hero (cfactual payoff villain), regret.2 + gain villain (cfactual (flip payoff) hero))

/-- The hero's policy at each epoch. -/
noncomputable def
  heroes
    (payoff : Hero → Villain → ℝ)
    (epoch : ℕ)
  :
    Policy Hero
  :=
    iteratedStrategy (solve payoff epoch).1

/-- The villain's policy at each epoch. -/
noncomputable def
  villains
    (payoff : Hero → Villain → ℝ)
    (epoch : ℕ)
  :
    Policy Villain
  :=
    iteratedStrategy (solve payoff epoch).2

theorem
  solve_fst
    (payoff : Hero → Villain → ℝ)
    (epochs : ℕ)
  :
    (solve payoff epochs).1 = cumRegret (heroes payoff) (fun t => cfactual payoff (villains payoff t)) epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        solve,
        cumRegret_zero]
    | succ epoch previous =>
      rw [
        cumRegret_succ,
        ← previous]
      rfl

theorem
  solve_snd
    (payoff : Hero → Villain → ℝ)
    (epochs : ℕ)
  :
    (solve payoff epochs).2 = cumRegret (villains payoff) (fun t => cfactual (flip payoff) (heroes payoff t)) epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        solve,
        cumRegret_zero]
    | succ epoch previous =>
      rw [
        cumRegret_succ,
        ← previous]
      rfl

end Normal
