import Mccfr.Form
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every ending of `game` pays as `pays` asks. -/
def
  Endings
    (pays : (P → ℝ) → Prop)
    (game : Form I)
  :
    Prop
  :=
    match game with
    | ending payoff  => pays payoff
    | chance _ child => ∀ e, (child e).Endings pays
    | choice _ child => ∀ a, (child a).Endings pays

end Form
