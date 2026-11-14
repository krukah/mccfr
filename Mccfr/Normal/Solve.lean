import Mccfr.Normal.Cfactual
import Mccfr.Normal.Flip
import Mccfr.Regret.CumRegret
import Mccfr.Regret.IteratedStrategy
namespace Normal
open Regret
variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill] [Nonempty Hero] [Nonempty Vill]

/-- Both seats' regrets after `epochs` rounds of simultaneous regret matching. Rust: `Solver::solve`. -/
noncomputable def
  solve
    (payoff : Hero → Vill → ℝ)
  :
    ℕ → (Hero → ℝ) × (Vill → ℝ)
  | 0 =>
    (0, 0)
  | t + 1 =>
    let regret := solve payoff t
    let hero := iteratedStrategy regret.1
    let vill := iteratedStrategy regret.2
    (regret.1 + gain hero (cfactual payoff vill), regret.2 + gain vill (cfactual (flip payoff) hero))

/-- The hero's policy at each epoch. -/
noncomputable def
  heros
    (payoff : Hero → Vill → ℝ)
    (epoch : ℕ)
  :
    Simplex Hero
  :=
    iteratedStrategy (solve payoff epoch).1

/-- The vill's policy at each epoch. -/
noncomputable def
  vills
    (payoff : Hero → Vill → ℝ)
    (epoch : ℕ)
  :
    Simplex Vill
  :=
    iteratedStrategy (solve payoff epoch).2

theorem
  solve_fst
    (payoff : Hero → Vill → ℝ)
    (epochs : ℕ)
  :
    (solve payoff epochs).1 = cumRegret (heros payoff) (fun t => cfactual payoff (vills payoff t)) epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        solve,
        cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
          cumRegret_succ,
        ← previous
      ]
      rfl

theorem
  solve_snd
    (payoff : Hero → Vill → ℝ)
    (epochs : ℕ)
  :
    (solve payoff epochs).2 = cumRegret (vills payoff) (fun t => cfactual (flip payoff) (heros payoff t)) epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        solve,
        cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
          cumRegret_succ,
        ← previous
      ]
      rfl

end Normal
