import Mccfr.Simplex.Density
import Mccfr.State.Steps.Choice
import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Probability that `strategy` makes every choice in `choices`. Rust: `Flow::reach`. -/
noncomputable def
  reach
    (strategy : Strategy I)
    (choices  : List (Choice I))
  :
    ℝ
  :=
    (choices.map fun c => (strategy c.1).density c.2).prod

theorem
  reach_nil
    (strategy : Strategy I)
  :
    strategy.reach [] = 1
  :=
    by
    simp [reach]

theorem
  reach_cons
    (strategy : Strategy I)
    (choice   : Choice I)
    (choices  : List (Choice I))
  :
    strategy.reach (choice :: choices) =
    (strategy choice.1).density choice.2 * strategy.reach choices
  :=
    by
    simp [reach]

theorem
  reach_nonneg
    (strategy : Strategy I)
    (choices  : List (Choice I))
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
    (strategy : Strategy I)
    (choices  : List (Choice I))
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
