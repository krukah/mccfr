import Mccfr.Game
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every leaf of `game` pays as `pays` asks. -/
def
  Leaves
    (pays : (P → ℝ) → Prop)
    (game : Game I)
  :
    Prop
  :=
    match game with
    | leaf reward    => pays reward
    | chance _ child => ∀ e, (child e).Leaves pays
    | choice _ child => ∀ a, (child a).Leaves pays

end Game
