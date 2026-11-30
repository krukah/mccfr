import Mccfr.Simplex.Density
import Mccfr.State.Steps.Choice
import Mccfr.Strategy
namespace Strategy

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Probability that `strategy` makes every choice in `choices`. Rust: `Flow::reach`. -/
noncomputable def
  reach
    (strategy : Strategy Info)
    (choices  : List (Choice Info))
  :
    ℝ
  :=
    (choices.map fun c => (strategy c.1).density c.2).prod

theorem
  reach_nil
    (strategy : Strategy Info)
  :
    strategy.reach [] = 1
  :=
    by
    simp [reach]

theorem
  reach_cons
    (strategy : Strategy Info)
    (choice   : Choice Info)
    (choices  : List (Choice Info))
  :
    strategy.reach (choice :: choices) =
    (strategy choice.1).density choice.2 * strategy.reach choices
  :=
    by
    simp [reach]

theorem
  reach_nonneg
    (strategy : Strategy Info)
    (choices  : List (Choice Info))
  :
    0 ≤ strategy.reach choices
  :=
    by
    induction choices with
    | nil =>
      rw [reach_nil]
      exact zero_le_one
    | cons choice choices previous =>
      rw [reach_cons]
      exact mul_nonneg ((strategy choice.1).density_nonneg choice.2) previous

theorem
  reach_le_one
    (strategy : Strategy Info)
    (choices  : List (Choice Info))
  :
    strategy.reach choices ≤ 1
  :=
    by
    induction choices with
    | nil =>
      rw [reach_nil]
    | cons choice choices previous =>
      rw [reach_cons]
      have below := mul_le_of_le_one_left (strategy.reach_nonneg choices) ((strategy choice.1).density_le_one choice.2)
      exact below.trans previous

end Strategy
